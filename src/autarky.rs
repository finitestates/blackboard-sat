use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula};
use crate::reduce::{UndoOp, UndoStack};

/// Reusable LIFO-safe scratch workspace for `polarity_autarky_elim`.
/// Strictly O(n + m) space (occurrence lists are borrowed from `ReduceScratch`).
pub struct AutarkyScratch {
    pol: Vec<u8>,
    in_dom: Vec<bool>,
    sat_cnt: Vec<u32>,
    fal_cnt: Vec<u32>,
    in_bad: Vec<bool>,
    bad_queue: Vec<usize>,
}

impl AutarkyScratch {
    pub fn new(max_vars: usize) -> Self {
        Self {
            pol: vec![0u8; max_vars + 1],
            in_dom: vec![false; max_vars + 1],
            sat_cnt: Vec::new(),
            fal_cnt: Vec::new(),
            in_bad: Vec::new(),
            bad_queue: Vec::new(),
        }
    }

    pub fn ensure_vars(&mut self, n: usize) {
        if self.pol.len() <= n {
            self.pol.resize(n + 1, 0);
            self.in_dom.resize(n + 1, false);
        }
    }
}

/// Computes the unique maximal autarky consistent with `scratch.pol[1..=n]` in strict O(n + m + L) time.
///
/// Invariant at fixpoint: for every clause `cid`, either `sat_cnt[cid] > 0` (satisfied by the
/// surviving partial assignment) or `fal_cnt[cid] == 0` (untouched by `in_dom`).
/// Grounded in `BlackboardSpec.v` Section 10 (`autarky_lift_sound`, `autarky_elim_equisat`).
fn peel_maximal_autarky(
    f: &Formula,
    pos_occ: &[Vec<usize>],
    neg_occ: &[Vec<usize>],
    scratch: &mut AutarkyScratch,
    work: &mut crate::work::Work,
) -> usize {
    let n = f.num_vars;
    let m = f.num_clauses();

    let mut active_cnt = 0usize;
    for v in 1..=n {
        work.word_ops += 1;
        let active = !pos_occ[v].is_empty() || !neg_occ[v].is_empty();
        scratch.in_dom[v] = active;
        if active {
            active_cnt += 1;
        }
    }
    work.bytes_copied += (n + 1) as u64;
    if active_cnt == 0 {
        return 0;
    }

    if scratch.sat_cnt.len() < m {
        scratch.sat_cnt.resize(m, 0);
        scratch.fal_cnt.resize(m, 0);
        scratch.in_bad.resize(m, false);
    }
    scratch.bad_queue.clear();
    work.bytes_copied += 9 * m as u64;

    for cid in 0..m {
        work.clause_visits += 1;
        let mut sc = 0u32;
        let mut fc = 0u32;
        let cl = f.clause(cid);
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            work.word_ops += 2;
            let v = lit_var(l);
            if !scratch.in_dom[v] {
                continue;
            }
            if (scratch.pol[v] != 0) != lit_is_neg(l) {
                sc += 1;
            } else {
                fc += 1;
            }
        }
        scratch.sat_cnt[cid] = sc;
        scratch.fal_cnt[cid] = fc;
        if sc == 0 && fc > 0 {
            scratch.in_bad[cid] = true;
            scratch.bad_queue.push(cid);
            work.bytes_copied += 8;
        } else {
            scratch.in_bad[cid] = false;
        }
    }

    let mut rem_dom = active_cnt;
    while let Some(cid) = scratch.bad_queue.pop() {
        work.word_ops += 2;
        if scratch.sat_cnt[cid] > 0 || scratch.fal_cnt[cid] == 0 {
            continue;
        }
        work.clause_visits += 1;
        let cl = f.clause(cid);
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            work.word_ops += 2;
            let v = lit_var(l);
            if !scratch.in_dom[v] {
                continue;
            }
            scratch.in_dom[v] = false;
            rem_dom -= 1;

            let (sat_list, fal_list) = if scratch.pol[v] != 0 {
                (&pos_occ[v], &neg_occ[v])
            } else {
                (&neg_occ[v], &pos_occ[v])
            };

            work.word_ops += (fal_list.len() + sat_list.len()) as u64 * 2;
            for &c_fal in fal_list {
                scratch.fal_cnt[c_fal] = scratch.fal_cnt[c_fal].saturating_sub(1);
            }
            for &c_sat in sat_list {
                scratch.sat_cnt[c_sat] = scratch.sat_cnt[c_sat].saturating_sub(1);
                if scratch.sat_cnt[c_sat] == 0
                    && scratch.fal_cnt[c_sat] > 0
                    && !scratch.in_bad[c_sat]
                {
                    scratch.in_bad[c_sat] = true;
                    scratch.bad_queue.push(c_sat);
                    work.bytes_copied += 8;
                }
            }
        }
        if rem_dom == 0 {
            return 0;
        }
    }

    rem_dom
}

/// Tier 3: Confluent O(n + m + L) Polarity-Guided Maximal Autarky Elimination.
///
/// Runs exact linear-time fixed-point peeling for three deterministic polarity vectors:
/// 1. All-Negative (`pol[v] = 0`): unique maximal negative (Horn) autarky.
/// 2. All-Positive (`pol[v] = 1`): unique maximal positive (Dual-Horn) autarky.
/// 3. Majority-Polarity (`pos_deg[v] >= neg_deg[v]`): unique maximal majority-aligned autarky
///    (captures mixed-sign self-supporting autarky blocks).
///
/// Every variable in the discovered autarky is pushed onto `undo` via `UndoOp::SetLit` and all
/// clauses touched by the autarky are deleted outright. Strictly generalizes `PLE`.
pub fn polarity_autarky_elim(
    f: &Formula,
    undo: &mut UndoStack,
    eliminated_var: &mut [bool],
    pos_occ: &mut [Vec<usize>],
    neg_occ: &mut [Vec<usize>],
    scratch: &mut AutarkyScratch,
    work: &mut crate::work::Work,
) -> Option<(Formula, usize)> {
    let n = f.num_vars;
    let m = f.num_clauses();
    work.word_ops += 1;
    if n == 0 || m == 0 {
        return None;
    }

    scratch.ensure_vars(n);
    for v in 1..=n {
        pos_occ[v].clear();
        neg_occ[v].clear();
    }
    for cid in 0..m {
        work.clause_visits += 1;
        let cl = f.clause(cid);
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            work.word_ops += 1;
            let v = lit_var(l);
            if lit_is_neg(l) {
                neg_occ[v].push(cid);
            } else {
                pos_occ[v].push(cid);
            }
            work.bytes_copied += 8;
        }
    }

    // Try 3 deterministic O(L) polarity seeds: All-Negative, All-Positive, Majority-Polarity.
    let mut found = 0usize;
    for mode in 0..3u8 {
        work.bytes_copied += n as u64;
        match mode {
            0 => scratch.pol[1..=n].fill(0),
            1 => scratch.pol[1..=n].fill(1),
            _ => {
                work.word_ops += n as u64;
                for v in 1..=n {
                    scratch.pol[v] = if pos_occ[v].len() >= neg_occ[v].len() {
                        1
                    } else {
                        0
                    };
                }
            }
        }
        found = peel_maximal_autarky(f, pos_occ, neg_occ, scratch, work);
        if found > 0 {
            break;
        }
    }

    if found == 0 {
        return None;
    }

    for v in 1..=n {
        work.word_ops += 1;
        if scratch.in_dom[v] {
            eliminated_var[v] = true;
            let lit = if scratch.pol[v] != 0 {
                lit_pos(v)
            } else {
                lit_neg(lit_pos(v))
            };
            undo.push(UndoOp::SetLit(lit));
        }
    }

    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(m + 1);
    clause_offs.push(0);
    for cid in 0..m {
        work.clause_visits += 1;
        let cl = f.clause(cid);
        let mut touched = false;
        for &l in cl {
            work.literal_reads += 1;
            if scratch.in_dom[lit_var(l)] {
                touched = true;
                break;
            }
        }
        if !touched {
            lit_slab.extend_from_slice(cl);
            clause_offs.push(lit_slab.len() as u32);
            work.literal_writes += cl.len() as u64;
            work.bytes_copied += 4 * cl.len() as u64 + 4;
        }
    }

    Some((
        Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits: Vec::new(),
            unsat_on_load: false,
        },
        found,
    ))
}

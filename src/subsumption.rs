use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::lit::{lit_is_neg, lit_var, Formula, Lit};
use crate::work::Work;

/// Maximum length of a subsumer / SSR-pivot clause `C1` (targets `C2` may have any length >= `|C1|`).
const MAX_SUBSUMER_LEN: usize = 8;
/// Maximum candidate clause-pair checks per pass to guarantee sub-millisecond in-tree latency.
const MAX_SUB_WORK: usize = 250_000;
/// Skip scanning an occurrence list of a single polarity when its degree exceeds this cap.
const MAX_PIVOT_DEG: usize = 512;

/// Reusable LIFO-safe scratch workspace for `forward_subsumption_and_ssr`.
/// Strictly O(n + m + L) linear space (occurrence lists are borrowed from `ReduceScratch`).
pub struct SubsumptionScratch {
    sigs: Vec<u64>,
    order: Vec<usize>,
    deleted: Vec<bool>,
    mod_idx: Vec<u32>,
    mod_clauses: Vec<Vec<Lit>>,
    pub work: Work,
}

impl SubsumptionScratch {
    pub fn new() -> Self {
        Self {
            sigs: Vec::new(),
            order: Vec::new(),
            deleted: Vec::new(),
            mod_idx: Vec::new(),
            mod_clauses: Vec::new(),
            work: Work::default(),
        }
    }
}

pub struct SubsumptionResult {
    pub subsumed: usize,
    pub ssr_lits: usize,
    pub units: usize,
    pub unsat: bool,
    pub next_formula: Option<Formula>,
}

#[inline]
fn clause_var_sig(cl: &[Lit]) -> u64 {
    let mut sig = 0u64;
    for &l in cl {
        sig |= 1u64 << (lit_var(l) & 63);
    }
    sig
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SubMatch {
    None,
    /// Every literal of `c1` occurs with identical polarity in `c2` (`c1 \subseteq c2`).
    Subsumes,
    /// `c1` matches `c2` on every variable of `c1` with identical polarity EXCEPT one literal
    /// whose negation `drop_l` occurs in `c2` (`c2` shrinks to `c2 \ {drop_l}`).
    SelfSubsumes(Lit),
}

/// Exact O(|c1| + |c2|) two-pointer subsumption & asymmetric SSR classifier on sorted clauses.
/// Precondition: `c1` and `c2` are sorted by `Lit` (hence strictly ascending by `lit_var`),
/// tautology-free, deduplicated, and `c1.len() <= c2.len()`.
#[inline]
fn classify_subsumption(c1: &[Lit], c2: &[Lit]) -> SubMatch {
    let mut i = 0usize;
    let mut j = 0usize;
    let mut flipped: Option<Lit> = None;

    while i < c1.len() && j < c2.len() {
        let l1 = c1[i];
        let l2 = c2[j];
        let v1 = lit_var(l1);
        let v2 = lit_var(l2);
        if v1 < v2 {
            return SubMatch::None;
        } else if v1 > v2 {
            j += 1;
        } else {
            if l1 != l2 {
                if flipped.is_some() {
                    return SubMatch::None;
                }
                flipped = Some(l2);
            }
            i += 1;
            j += 1;
        }
    }

    if i < c1.len() {
        return SubMatch::None;
    }

    match flipped {
        None => SubMatch::Subsumes,
        Some(drop_l) => SubMatch::SelfSubsumes(drop_l),
    }
}

/// Tier 3: Forward Subsumption & Asymmetric Self-Subsuming Resolution (SSR)
/// (`BlackboardSpec.v` Section 11: `forward_subsumption_sound`, `asymmetric_ssr_sound`).
///
/// Uses 64-bit variable-abstraction signatures (`(sig1 & !sig2) == 0`), smallest-degree pivot
/// occurrence lookup, and two-pointer sorted-clause matching:
/// - **Forward Subsumption**: `C1 \subseteq C2` deletes `C2`.
/// - **Asymmetric SSR**: `C1 = {l} U R1`, `C2 = {~l} U R2` with `R1 \subseteq R2` drops `~l`
///   from `C2` in-place (if `|C1| == |C2|`, `C1` is also subsumed by the shrunk `C2` and deleted).
///
/// Strictly mass-decreasing pure entailment (no `UndoStack` entries needed beyond `bb` units).
pub fn forward_subsumption_and_ssr(
    f: &Formula,
    bb: &GlobalBlackboard,
    pos_occ: &mut [Vec<usize>],
    neg_occ: &mut [Vec<usize>],
    scratch: &mut SubsumptionScratch,
) -> SubsumptionResult {
    let n = f.num_vars;
    let m = f.num_clauses();
    scratch.work.tick(1);
    if m < 2 {
        return SubsumptionResult {
            subsumed: 0,
            ssr_lits: 0,
            units: 0,
            unsat: false,
            next_formula: None,
        };
    }

    for v in 1..=n {
        pos_occ[v].clear();
        neg_occ[v].clear();
    }
    if scratch.sigs.len() < m {
        scratch.sigs.resize(m, 0);
        scratch.deleted.resize(m, false);
        scratch.mod_idx.resize(m, u32::MAX);
    }
    scratch.deleted[..m].fill(false);
    scratch.mod_idx[..m].fill(u32::MAX);
    scratch.mod_clauses.clear();
    scratch.order.clear();

    scratch.work.tick(m as u64 + f.input_lits() as u64);
    for cid in 0..m {
        let cl = f.clause(cid);
        scratch.sigs[cid] = clause_var_sig(cl);
        for &l in cl {
            let v = lit_var(l);
            if lit_is_neg(l) {
                neg_occ[v].push(cid);
            } else {
                pos_occ[v].push(cid);
            }
        }
        if cl.len() >= 2 && cl.len() <= MAX_SUBSUMER_LEN {
            scratch.order.push(cid);
        }
    }

    if scratch.order.is_empty() {
        return SubsumptionResult {
            subsumed: 0,
            ssr_lits: 0,
            units: 0,
            unsat: false,
            next_formula: None,
        };
    }

    // Process shorter clauses first (2-clauses, then 3-clauses, ..., up to `MAX_SUBSUMER_LEN`).
    scratch
        .order
        .sort_unstable_by_key(|&cid| f.clause(cid).len());

    let mut subsumed = 0usize;
    let mut ssr_lits = 0usize;
    let mut units = 0usize;
    let mut work = 0usize;

    let order_len = scratch.order.len();
    for oi in 0..order_len {
        if work >= MAX_SUB_WORK {
            break;
        }
        let c1_id = scratch.order[oi];
        if scratch.deleted[c1_id] {
            continue;
        }

        // Choose pivot literal in `C1` with minimum total variable degree `pos_deg + neg_deg`.
        let (pivot_var, c1_len, sig1) = {
            let c1: &[Lit] = if scratch.mod_idx[c1_id] != u32::MAX {
                &scratch.mod_clauses[scratch.mod_idx[c1_id] as usize]
            } else {
                f.clause(c1_id)
            };
            if c1.len() < 2 {
                continue;
            }
            let mut best_v = lit_var(c1[0]);
            let mut best_deg = pos_occ[best_v].len() + neg_occ[best_v].len();
            for &l in &c1[1..] {
                let v = lit_var(l);
                let d = pos_occ[v].len() + neg_occ[v].len();
                if d < best_deg {
                    best_deg = d;
                    best_v = v;
                }
            }
            (best_v, c1.len(), scratch.sigs[c1_id])
        };

        // Scan both `pos_occ[pivot_var]` and `neg_occ[pivot_var]`: any clause subsumed or
        // self-subsumed by `C1` MUST contain `pivot_var` in one of the two polarities.
        for side in 0..2u8 {
            if scratch.deleted[c1_id] || work >= MAX_SUB_WORK {
                break;
            }
            let occ_list = if side == 0 {
                &pos_occ[pivot_var]
            } else {
                &neg_occ[pivot_var]
            };
            if occ_list.len() > MAX_PIVOT_DEG {
                continue;
            }

            let mut scanned = 0u64;
            for &c2_id in occ_list {
                if c2_id == c1_id || scratch.deleted[c2_id] {
                    continue;
                }
                work += 1;
                if work >= MAX_SUB_WORK {
                    break;
                }
                scanned += 1;
                if (sig1 & !scratch.sigs[c2_id]) != 0 {
                    continue;
                }

                let (c2_len, mres) = {
                    let c1: &[Lit] = if scratch.mod_idx[c1_id] != u32::MAX {
                        &scratch.mod_clauses[scratch.mod_idx[c1_id] as usize]
                    } else {
                        f.clause(c1_id)
                    };
                    let c2: &[Lit] = if scratch.mod_idx[c2_id] != u32::MAX {
                        &scratch.mod_clauses[scratch.mod_idx[c2_id] as usize]
                    } else {
                        f.clause(c2_id)
                    };
                    if c1.len() > c2.len() {
                        continue;
                    }
                    scratch.work.tick((c1.len() + c2.len()) as u64);
                    (c2.len(), classify_subsumption(c1, c2))
                };

                match mres {
                    SubMatch::None => {}
                    SubMatch::Subsumes => {
                        scratch.deleted[c2_id] = true;
                        subsumed += 1;
                    }
                    SubMatch::SelfSubsumes(drop_l) => {
                        let mi = if scratch.mod_idx[c2_id] != u32::MAX {
                            scratch.mod_idx[c2_id] as usize
                        } else {
                            let new_i = scratch.mod_clauses.len();
                            scratch.mod_clauses.push(f.clause(c2_id).to_vec());
                            scratch.mod_idx[c2_id] = new_i as u32;
                            new_i
                        };
                        scratch.mod_clauses[mi].retain(|&x| x != drop_l);
                        scratch.work.tick(scratch.mod_clauses[mi].len() as u64);
                        scratch.sigs[c2_id] = clause_var_sig(&scratch.mod_clauses[mi]);
                        ssr_lits += 1;

                        let new_len = scratch.mod_clauses[mi].len();
                        match new_len {
                            0 => {
                                scratch.work.tick(scanned);
                                return SubsumptionResult {
                                    subsumed,
                                    ssr_lits,
                                    units,
                                    unsat: true,
                                    next_formula: None,
                                };
                            }
                            1 => {
                                let u = scratch.mod_clauses[mi][0];
                                match bb.publish_unit(u) {
                                    PublishRes::GlobalUnsat => {
                                        scratch.work.tick(scanned);
                                        return SubsumptionResult {
                                            subsumed,
                                            ssr_lits,
                                            units,
                                            unsat: true,
                                            next_formula: None,
                                        };
                                    }
                                    PublishRes::Published => units += 1,
                                    PublishRes::AlreadyKnown => {}
                                }
                                scratch.deleted[c2_id] = true;
                            }
                            _ => {}
                        }

                        // Symmetric SSR (`|C1| == |C2|`): the shrunk `C2` (`R`) strictly subsumes `C1`!
                        if c1_len == c2_len {
                            scratch.deleted[c1_id] = true;
                            subsumed += 1;
                            break;
                        }
                    }
                }
            }
            scratch.work.tick(scanned);
        }
    }

    if subsumed == 0 && ssr_lits == 0 {
        return SubsumptionResult {
            subsumed: 0,
            ssr_lits: 0,
            units,
            unsat: false,
            next_formula: None,
        };
    }

    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(m + 1);
    clause_offs.push(0);
    for cid in 0..m {
        if scratch.deleted[cid] {
            continue;
        }
        let cl: &[Lit] = if scratch.mod_idx[cid] != u32::MAX {
            &scratch.mod_clauses[scratch.mod_idx[cid] as usize]
        } else {
            f.clause(cid)
        };
        lit_slab.extend_from_slice(cl);
        clause_offs.push(lit_slab.len() as u32);
    }
    scratch.work.tick(lit_slab.len() as u64);

    SubsumptionResult {
        subsumed,
        ssr_lits,
        units,
        unsat: false,
        next_formula: Some(Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits: Vec::new(),
            unsat_on_load: false,
        }),
    }
}

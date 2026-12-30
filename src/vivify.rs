use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::lit::{lit_is_neg, lit_neg, lit_var, Formula, Lit};
use crate::work::Work;

/// Maximum propagations per vivification pass (keeps in-tree latency sub-millisecond).
const MAX_VIVIFY_PROPS: usize = 50_000;
/// Maximum clause length targeted for vivification (3-clauses and 4-clauses).
const MAX_VIVIFY_LEN: usize = 4;

/// Reusable LIFO-safe scratch workspace for `vivify_clauses`.
/// Strictly O(n + m + L) linear space with zero per-node heap churn inside `rfs.rs`.
pub struct VivifyScratch {
    bin_adj: Vec<Vec<(Lit, usize)>>,
    watches: Vec<Vec<(usize, Lit)>>,
    w0: Vec<Lit>,
    w1: Vec<Lit>,
    vals: Vec<i8>,
    trail: Vec<Lit>,
    deleted: Vec<bool>,
    mod_idx: Vec<u32>,
    mod_clauses: Vec<Vec<Lit>>,
    kept: Vec<Lit>,
    has_bin: Vec<bool>,
    pub work: Work,
}

impl VivifyScratch {
    pub fn new(max_vars: usize) -> Self {
        let num_lits = (max_vars + 1) * 2;
        Self {
            bin_adj: (0..num_lits).map(|_| Vec::new()).collect(),
            watches: (0..num_lits).map(|_| Vec::new()).collect(),
            w0: Vec::new(),
            w1: Vec::new(),
            vals: vec![0i8; max_vars + 1],
            trail: Vec::with_capacity(64),
            deleted: Vec::new(),
            mod_idx: Vec::new(),
            mod_clauses: Vec::new(),
            kept: Vec::with_capacity(8),
            has_bin: vec![false; max_vars + 1],
            work: Work::default(),
        }
    }

    pub fn ensure_vars(&mut self, n: usize) {
        let num_lits = (n + 1) * 2;
        if self.vals.len() <= n {
            self.bin_adj.resize_with(num_lits, Vec::new);
            self.watches.resize_with(num_lits, Vec::new);
            self.vals.resize(n + 1, 0);
            self.has_bin.resize(n + 1, false);
        }
    }

    #[inline]
    fn eval(&self, l: Lit) -> i8 {
        let v = self.vals[lit_var(l)];
        if lit_is_neg(l) {
            -v
        } else {
            v
        }
    }

    #[inline]
    fn assign(&mut self, l: Lit) -> bool {
        let ev = self.eval(l);
        if ev > 0 {
            return true;
        }
        if ev < 0 {
            return false;
        }
        self.vals[lit_var(l)] = if lit_is_neg(l) { -1 } else { 1 };
        self.trail.push(l);
        self.work.trail_pushes += 1;
        true
    }

    #[inline]
    fn backtrack(&mut self) {
        self.work.trail_pops += self.trail.len() as u64;
        for &l in &self.trail {
            self.vals[lit_var(l)] = 0;
        }
        self.trail.clear();
    }

    fn propagate(&mut self, f: &Formula, skip_cid: usize, props: &mut usize) -> bool {
        let mut qhead = 0usize;
        while qhead < self.trail.len() {
            let p = self.trail[qhead];
            qhead += 1;
            *props += 1;

            // 1. Direct binary implications `p -> q` (skipping `skip_cid` and deleted clauses).
            let b_len = self.bin_adj[p as usize].len();
            for i in 0..b_len {
                self.work.binary_edges += 1;
                let (q, bcid) = self.bin_adj[p as usize][i];
                if bcid == skip_cid || self.deleted[bcid] {
                    continue;
                }
                if !self.assign(q) {
                    return false;
                }
            }

            // 2. 2-Watched-Literals propagation on clauses watching `~p`.
            let falsified = lit_neg(p);
            let fi = falsified as usize;
            let mut i = 0usize;
            while i < self.watches[fi].len() {
                self.work.watch_visits += 1;
                let (cid, blocker) = self.watches[fi][i];
                if cid == skip_cid || self.deleted[cid] {
                    i += 1;
                    continue;
                }
                if self.w0[cid] != falsified && self.w1[cid] != falsified {
                    self.watches[fi].swap_remove(i);
                    continue;
                }
                if self.eval(blocker) > 0 {
                    i += 1;
                    continue;
                }

                self.work.clause_jumps += 1;
                let cl: &[Lit] = if self.mod_idx[cid] != u32::MAX {
                    &self.mod_clauses[self.mod_idx[cid] as usize]
                } else {
                    f.clause(cid)
                };
                if cl.len() < 3 {
                    self.watches[fi].swap_remove(i);
                    continue;
                }

                let other_w = if self.w0[cid] == falsified {
                    self.w1[cid]
                } else {
                    self.w0[cid]
                };
                if self.eval(other_w) > 0 {
                    self.watches[fi][i].1 = other_w;
                    i += 1;
                    continue;
                }

                let mut replacement = 0u32;
                for &r in cl {
                    self.work.literal_reads += 1;
                    if r != other_w && r != falsified && self.eval(r) >= 0 {
                        replacement = r;
                        break;
                    }
                }
                if replacement != 0 {
                    if self.w0[cid] == falsified {
                        self.w0[cid] = replacement;
                    } else {
                        self.w1[cid] = replacement;
                    }
                    self.watches[fi].swap_remove(i);
                    self.watches[replacement as usize].push((cid, other_w));
                } else {
                    i += 1;
                    if !self.assign(other_w) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

pub struct VivifyResult {
    pub at_deleted: usize,
    pub lits_dropped: usize,
    pub units: usize,
    pub unsat: bool,
    pub next_formula: Option<Formula>,
}

enum ProbeOutcome {
    NoChange,
    DeleteAt,
    Shrunk,
}

fn try_vivify_order(
    f: &Formula,
    cid: usize,
    lits: &[Lit],
    scratch: &mut VivifyScratch,
    props: &mut usize,
) -> ProbeOutcome {
    scratch.kept.clear();
    let mut dropped_any = false;

    for &l in lits {
        let ev = scratch.eval(l);
        if ev > 0 {
            // `~kept` entails `l` in `F \ {cid}` => `cid` is an Asymmetric Tautology!
            scratch.backtrack();
            return ProbeOutcome::DeleteAt;
        }
        if ev < 0 {
            // `~kept` entails `~l` in `F \ {cid}` => `l` is redundant and dropped!
            dropped_any = true;
            continue;
        }
        scratch.kept.push(l);
        let nl = lit_neg(l);
        let ok = scratch.assign(nl) && scratch.propagate(f, cid, props);
        if !ok {
            scratch.backtrack();
            if scratch.kept.len() < lits.len() {
                return ProbeOutcome::Shrunk;
            } else {
                return ProbeOutcome::DeleteAt;
            }
        }
    }

    scratch.backtrack();
    if dropped_any {
        ProbeOutcome::Shrunk
    } else {
        ProbeOutcome::NoChange
    }
}

/// Tier 3: Clause Vivification (UP-based Asymmetric Tautology Deletion & Minimization)
/// (`BlackboardSpec.v` Section 12: `vivify_delete_at_sound`, `vivify_strengthen_sound`,
/// `vivify_drop_falsified_lit_sound`).
///
/// Targets clauses of length 3..=4 by assuming negated literals under full 2WL+binary UP
/// over `F \ {C}` (ignoring `C` itself and any previously deleted clauses):
/// - Deletes `C` if `F \ {C}` RUP-entails `C` (Asymmetric Tautology).
/// - Shrinks `C` to a strictly shorter entailed clause (e.g. a new 2-clause or unit) if a
///   prefix conflicts or entails a later literal false.
///
/// Strictly mass-decreasing pure entailment (no `UndoStack` entries needed beyond `bb` units).
pub fn vivify_clauses(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut VivifyScratch,
) -> VivifyResult {
    let n = f.num_vars;
    let m = f.num_clauses();
    scratch.work.word_ops += 1;
    if m < 2 {
        return VivifyResult {
            at_deleted: 0,
            lits_dropped: 0,
            units: 0,
            unsat: false,
            next_formula: None,
        };
    }

    let mut target_cnt = 0usize;
    scratch.work.word_ops += m as u64;
    for cid in 0..m {
        let len = f.clause(cid).len();
        if (3..=MAX_VIVIFY_LEN).contains(&len) {
            target_cnt += 1;
        }
    }
    if target_cnt == 0 {
        return VivifyResult {
            at_deleted: 0,
            lits_dropped: 0,
            units: 0,
            unsat: false,
            next_formula: None,
        };
    }

    let num_lits = (n + 1) * 2;
    scratch.ensure_vars(n);
    for l in 2..num_lits {
        scratch.bin_adj[l].clear();
        scratch.watches[l].clear();
    }
    scratch.vals[..=n].fill(0);
    scratch.has_bin[..=n].fill(false);
    scratch.trail.clear();
    if scratch.deleted.len() < m {
        scratch.deleted.resize(m, false);
        scratch.mod_idx.resize(m, u32::MAX);
        scratch.w0.resize(m, 0);
        scratch.w1.resize(m, 0);
    }
    scratch.deleted[..m].fill(false);
    scratch.mod_idx[..m].fill(u32::MAX);
    scratch.mod_clauses.clear();

    for cid in 0..m {
        scratch.work.clause_scans += 1;
        scratch.work.literal_reads += 2;
        let cl = f.clause(cid);
        if cl.len() == 2 {
            let (a, b) = (cl[0], cl[1]);
            scratch.bin_adj[lit_neg(a) as usize].push((b, cid));
            scratch.bin_adj[lit_neg(b) as usize].push((a, cid));
            scratch.has_bin[lit_var(a)] = true;
            scratch.has_bin[lit_var(b)] = true;
        } else if cl.len() >= 3 {
            let (l0, l1) = (cl[0], cl[1]);
            scratch.w0[cid] = l0;
            scratch.w1[cid] = l1;
            scratch.watches[l0 as usize].push((cid, l1));
            scratch.watches[l1 as usize].push((cid, l0));
        }
    }

    let mut at_deleted = 0usize;
    let mut lits_dropped = 0usize;
    let mut units = 0usize;
    let mut props = 0usize;
    let mut rev_buf = [0u32; MAX_VIVIFY_LEN];

    for cid in 0..m {
        if props >= MAX_VIVIFY_PROPS {
            break;
        }
        if scratch.deleted[cid] {
            continue;
        }
        scratch.work.word_ops += 1;
        let orig_len = f.clause(cid).len();
        if !(3..=MAX_VIVIFY_LEN).contains(&orig_len) {
            continue;
        }

        scratch.work.clause_scans += 1;
        let cl = f.clause(cid);
        let bin_touch = if orig_len == 3 {
            (scratch.has_bin[lit_var(cl[0])] as u8)
                + (scratch.has_bin[lit_var(cl[1])] as u8)
                + (scratch.has_bin[lit_var(cl[2])] as u8)
        } else {
            2
        };

        let mut outcome = if orig_len == 3 && bin_touch == 1 {
            // Put the single binary-touching literal LAST (`[a, b, l_bin]`): `oneway_bin` already
            // handles direct `~l_bin ->* {a,b,~a,~b}` implications, whereas assuming `~a, ~b` first
            // lets binary-mediated conflicts `(~a /\ ~b) => ~l_bin` drop `l_bin` into new binary `(a \/ b)`.
            if scratch.has_bin[lit_var(cl[0])] {
                rev_buf[0] = cl[1];
                rev_buf[1] = cl[2];
                rev_buf[2] = cl[0];
                try_vivify_order(f, cid, &rev_buf[..3], scratch, &mut props)
            } else if scratch.has_bin[lit_var(cl[1])] {
                rev_buf[0] = cl[0];
                rev_buf[1] = cl[2];
                rev_buf[2] = cl[1];
                try_vivify_order(f, cid, &rev_buf[..3], scratch, &mut props)
            } else {
                try_vivify_order(f, cid, cl, scratch, &mut props)
            }
        } else {
            try_vivify_order(f, cid, cl, scratch, &mut props)
        };

        // Run all 3 orders only on 3-clauses with >= 2 binary-touching variables (high-yield hubs).
        if matches!(outcome, ProbeOutcome::NoChange)
            && orig_len == 3
            && bin_touch >= 2
            && props < MAX_VIVIFY_PROPS
        {
            rev_buf[0] = cl[2];
            rev_buf[1] = cl[1];
            rev_buf[2] = cl[0];
            outcome = try_vivify_order(f, cid, &rev_buf[..3], scratch, &mut props);
            if matches!(outcome, ProbeOutcome::NoChange) && props < MAX_VIVIFY_PROPS {
                rev_buf[0] = cl[0];
                rev_buf[1] = cl[2];
                rev_buf[2] = cl[1];
                outcome = try_vivify_order(f, cid, &rev_buf[..3], scratch, &mut props);
            }
        }

        match outcome {
            ProbeOutcome::NoChange => {}
            ProbeOutcome::DeleteAt => {
                scratch.deleted[cid] = true;
                at_deleted += 1;
            }
            ProbeOutcome::Shrunk => {
                scratch.kept.sort_unstable();
                let new_len = scratch.kept.len();
                lits_dropped += orig_len - new_len;
                match new_len {
                    0 => {
                        return VivifyResult {
                            at_deleted,
                            lits_dropped,
                            units,
                            unsat: true,
                            next_formula: None,
                        };
                    }
                    1 => {
                        let u = scratch.kept[0];
                        match bb.publish_unit(u) {
                            PublishRes::GlobalUnsat => {
                                return VivifyResult {
                                    at_deleted,
                                    lits_dropped,
                                    units,
                                    unsat: true,
                                    next_formula: None,
                                };
                            }
                            PublishRes::Published => units += 1,
                            PublishRes::AlreadyKnown => {}
                        }
                        scratch.deleted[cid] = true;
                    }
                    2 => {
                        let (a, b) = (scratch.kept[0], scratch.kept[1]);
                        let new_i = scratch.mod_clauses.len();
                        scratch.mod_clauses.push(vec![a, b]);
                        scratch.mod_idx[cid] = new_i as u32;
                        scratch.w0[cid] = 0;
                        scratch.w1[cid] = 0;
                        scratch.bin_adj[lit_neg(a) as usize].push((b, cid));
                        scratch.bin_adj[lit_neg(b) as usize].push((a, cid));
                        scratch.has_bin[lit_var(a)] = true;
                        scratch.has_bin[lit_var(b)] = true;
                    }
                    _ => {
                        let (l0, l1) = (scratch.kept[0], scratch.kept[1]);
                        let new_i = scratch.mod_clauses.len();
                        scratch.mod_clauses.push(scratch.kept.clone());
                        scratch.mod_idx[cid] = new_i as u32;
                        scratch.w0[cid] = l0;
                        scratch.w1[cid] = l1;
                        scratch.watches[l0 as usize].push((cid, l1));
                        scratch.watches[l1 as usize].push((cid, l0));
                    }
                }
            }
        }
    }

    if at_deleted == 0 && lits_dropped == 0 {
        return VivifyResult {
            at_deleted: 0,
            lits_dropped: 0,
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

    VivifyResult {
        at_deleted,
        lits_dropped,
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

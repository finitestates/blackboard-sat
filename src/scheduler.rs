use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::branch::{BackdoorBrancher, TargetIsland};
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit, XorCut};
use crate::prop::amo::WatchedAmo;
use crate::prop::binary::BinaryGraph;
use crate::prop::cnf_2wl::Cnf2WL;
use crate::prop::horn::HornExit;
use crate::prop::xor::WatchedXor;
use crate::prop::PropResult;
use crate::trail::{
    all_levels_mask, mask_highest_level, ConflictInfo, Reason, Trail, DEP_OVERFLOW,
};

#[derive(Clone, Debug, Default)]
pub struct SolverStats {
    pub splits: u64,
    pub conflicts: u64,
    pub backjumps: u64,
    pub learned_bins: u64,
    pub cnf_props: u64,
    pub xor_props: u64,
    pub amo_props: u64,
    pub gauss_calls: u64,
    pub packing_conflicts: u64,
    pub horn_exits: u64,
    pub failed_lits: u64,
}

#[derive(Clone, Debug)]
pub enum SolveOutcome {
    Sat(Vec<u8>),
    Unsat,
    Interrupted,
}

enum ProbeResult {
    Branch(Lit),
    ForcedUnits,
    Conflict,
    SatModel(Vec<u8>),
}

/// Exact Cost-Tiered Constraint-Blackboard Solver (Expander Fall-Through Engine):
/// - Strictly O(n + L) memory: zero learned-clause database, zero floating-point decay state.
/// - Every assigned literal on `Trail` carries an exact `u128` level-dependency certificate
///   (`F /\_{k in deps[v]} dec_k |= val(v)`).
/// - Ephemeral 1-UIP conflict analysis extracts exact `u128` dependency masks for non-chronological
///   backjumping, publishes width-<=2 global entailments to `GlobalBlackboard`, and discards long clauses.
pub struct Solver {
    pub trail: Trail,
    pub cnf: Cnf2WL,
    pub bin: BinaryGraph,
    pub xor: WatchedXor,
    pub amo: WatchedAmo,
    pub horn: HornExit,
    pub brancher: BackdoorBrancher,
    pub bb: Arc<GlobalBlackboard>,

    // Cursors for monotonic level-0 pulls from `GlobalBlackboard`.
    bb_epoch: usize,
    bb_unit_cur: usize,
    bb_bin_cur: usize,
    bb_equiv_cur: usize,
    bb_xor_cur: usize,
    scratch_units: Vec<Lit>,
    scratch_pairs: Vec<(Lit, Lit)>,
    scratch_xors: Vec<XorCut>,

    // Pre-allocated O(n) 1-step probe scratch (zero per-node heap allocations).
    probe_cands: Vec<Lit>,
    probe_pos_mark: Vec<u32>,
    probe_pos_dep: Vec<u128>,
    probe_epoch: u32,
    probe_backbone: Vec<(Lit, u128)>,

    // Pre-allocated O(n) exact 1-UIP CBJ scratch (zero clause DB, zero floats).
    seen: Vec<u32>,
    seen_epoch: u32,
    learnt_buf: Vec<Lit>,
    nonlinear_core: bool,
    tier3_calls: u64,

    pub splits: u64,
    pub conflicts: u64,
    pub backjumps: u64,
    pub learned_bins: u64,
    pub failed_lits: u64,
    unsat_init: bool,
}

impl Solver {
    pub fn new(formula: &Formula, bb: Arc<GlobalBlackboard>) -> Self {
        let mut trail = Trail::new(formula.num_vars);
        let mut unsat_init = formula.unsat_on_load;

        if !unsat_init {
            for &u in &formula.unit_lits {
                let _ = bb.publish_unit(u);
                if trail.enqueue_with_dep(u, Reason::Decision, 0).is_err() {
                    bb.mark_unsat();
                    unsat_init = true;
                    break;
                }
            }
        }

        let num_lits = (formula.num_vars + 1) * 2;
        Self {
            trail,
            cnf: Cnf2WL::from_formula(formula),
            bin: BinaryGraph::from_formula(formula),
            xor: WatchedXor::from_formula(formula),
            amo: WatchedAmo::from_formula(formula),
            horn: HornExit::from_formula(formula),
            brancher: BackdoorBrancher::new(formula.num_vars),
            bb,
            bb_epoch: 0,
            bb_unit_cur: 0,
            bb_bin_cur: 0,
            bb_equiv_cur: 0,
            bb_xor_cur: 0,
            scratch_units: Vec::new(),
            scratch_pairs: Vec::new(),
            scratch_xors: Vec::new(),
            probe_cands: Vec::with_capacity(16),
            probe_pos_mark: vec![0; num_lits],
            probe_pos_dep: vec![0; num_lits],
            probe_epoch: 0,
            probe_backbone: Vec::with_capacity(32),
            seen: vec![0; formula.num_vars + 1],
            seen_epoch: 0,
            learnt_buf: Vec::with_capacity(formula.num_vars.min(256) + 1),
            nonlinear_core: false,
            tier3_calls: 0,
            splits: 0,
            conflicts: 0,
            backjumps: 0,
            learned_bins: 0,
            failed_lits: 0,
            unsat_init,
        }
    }

    pub fn stats(&self) -> SolverStats {
        SolverStats {
            splits: self.splits,
            conflicts: self.conflicts,
            backjumps: self.backjumps,
            learned_bins: self.learned_bins,
            cnf_props: self.cnf.propagations,
            xor_props: self.xor.propagations,
            amo_props: self.amo.propagations,
            gauss_calls: self.xor.gauss_calls,
            packing_conflicts: self.amo.packing_conflicts,
            horn_exits: self.horn.sat_exits,
            failed_lits: self.failed_lits,
        }
    }

    #[inline]
    pub fn backtrack_to(&mut self, level: usize) {
        let new_len = self.trail.backtrack_to(level);
        self.cnf.on_backtrack(new_len);
        self.bin.on_backtrack(new_len);
        self.xor.on_backtrack(new_len);
        self.amo.on_backtrack(new_len);
    }

    /// Computes the exact `u128` dependency mask of the current `trail.last_conflict`.
    #[inline]
    fn current_conflict_dep_mask(&self) -> u128 {
        match self.trail.last_conflict {
            ConflictInfo::Clause(cid) => {
                let s = self.cnf.clause_offs[cid as usize] as usize;
                let e = self.cnf.clause_offs[cid as usize + 1] as usize;
                let mut m = 0u128;
                for &l in &self.cnf.lit_slab[s..e] {
                    m |= self.trail.deps[lit_var(l)];
                }
                m
            }
            ConflictInfo::Binary(a, b) => self.trail.deps[lit_var(a)] | self.trail.deps[lit_var(b)],
            ConflictInfo::XorRow(rid) => {
                let mut m = 0u128;
                for &v in self.xor.row_vars(rid) {
                    m |= self.trail.deps[v as usize];
                }
                m
            }
            ConflictInfo::AllDecisions | ConflictInfo::None => {
                all_levels_mask(self.trail.decision_level())
            }
        }
    }

    /// Pulls any newly published global (level-0) facts from `GlobalBlackboard`.
    pub fn sync_blackboard(&mut self) -> Result<bool, ()> {
        if self.bb.is_unsat() {
            self.trail.last_conflict = ConflictInfo::AllDecisions;
            return Err(());
        }
        let ep = self.bb.epoch();
        if ep == self.bb_epoch {
            return Ok(false);
        }
        self.bb_epoch = ep;
        let mut changed = false;

        self.scratch_units.clear();
        self.bb
            .read_units_since(&mut self.bb_unit_cur, &mut self.scratch_units);
        for &u in &self.scratch_units {
            // Globally entailed level-0 unit has exact dependency mask `0`.
            if self.trail.enqueue_with_dep(u, Reason::DepMask, 0)? {
                changed = true;
            }
        }

        self.scratch_pairs.clear();
        self.bb
            .read_bins_since(&mut self.bb_bin_cur, &mut self.scratch_pairs);
        for &(a, b) in &self.scratch_pairs {
            self.bin.add_binary(a, b);
            if self.trail.eval(a) < 0 {
                let dep = self.trail.deps[lit_var(a)];
                if self
                    .trail
                    .enqueue_with_dep(b, Reason::Binary(lit_neg(a)), dep)?
                {
                    changed = true;
                }
            } else if self.trail.eval(b) < 0 {
                let dep = self.trail.deps[lit_var(b)];
                if self
                    .trail
                    .enqueue_with_dep(a, Reason::Binary(lit_neg(b)), dep)?
                {
                    changed = true;
                }
            }
        }

        self.scratch_pairs.clear();
        self.bb
            .read_equivs_since(&mut self.bb_equiv_cur, &mut self.scratch_pairs);
        for &(a, b) in &self.scratch_pairs {
            self.bin.add_equiv(a, b);
            let ea = self.trail.eval(a);
            let eb = self.trail.eval(b);
            if ea != 0 {
                let target = if ea > 0 { b } else { lit_neg(b) };
                let src = if ea > 0 { a } else { lit_neg(a) };
                let dep = self.trail.deps[lit_var(a)];
                if self
                    .trail
                    .enqueue_with_dep(target, Reason::Binary(src), dep)?
                {
                    changed = true;
                }
            } else if eb != 0 {
                let target = if eb > 0 { a } else { lit_neg(a) };
                let src = if eb > 0 { b } else { lit_neg(b) };
                let dep = self.trail.deps[lit_var(b)];
                if self
                    .trail
                    .enqueue_with_dep(target, Reason::Binary(src), dep)?
                {
                    changed = true;
                }
            }
        }

        self.scratch_xors.clear();
        self.bb
            .read_xors_since(&mut self.bb_xor_cur, &mut self.scratch_xors);
        for &xc in &self.scratch_xors {
            self.xor.add_xor_cut(xc);
            changed = true;
        }

        Ok(changed)
    }

    /// Cheap Tiers 0–2 fixpoint loop (zero backtrack work).
    pub fn propagate_cheap(&mut self) -> PropResult {
        loop {
            match self.cnf.propagate(&mut self.trail) {
                PropResult::Conflict => return PropResult::Conflict,
                PropResult::Enqueued | PropResult::NoChange => {}
                PropResult::SatModel(m) => return PropResult::SatModel(m),
            }
            match self.bin.propagate(&mut self.trail) {
                PropResult::Conflict => return PropResult::Conflict,
                PropResult::Enqueued => continue,
                PropResult::NoChange => {}
                PropResult::SatModel(m) => return PropResult::SatModel(m),
            }
            match self.xor.propagate(&mut self.trail) {
                PropResult::Conflict => return PropResult::Conflict,
                PropResult::Enqueued => continue,
                PropResult::NoChange => {}
                PropResult::SatModel(m) => return PropResult::SatModel(m),
            }
            match self.amo.propagate(&mut self.trail) {
                PropResult::Conflict => return PropResult::Conflict,
                PropResult::Enqueued => continue,
                PropResult::NoChange => break,
                PropResult::SatModel(m) => return PropResult::SatModel(m),
            }
        }
        if self.trail.is_complete() {
            return PropResult::SatModel(self.trail.extract_model());
        }
        PropResult::NoChange
    }

    /// Cost-tiered scheduler loop:
    ///   Blackboard Sync -> Tier 0 (2WL) -> Tier 1 (Binary) -> Tier 2 (Watched XOR/AMO)
    ///   -> Quiescence Tier 3 (2-SAT SCC always on; Horn/AMO/Gauss).
    pub fn deduce_to_quiescence(&mut self) -> PropResult {
        if self.unsat_init {
            self.trail.last_conflict = ConflictInfo::AllDecisions;
            return PropResult::Conflict;
        }
        loop {
            if self.sync_blackboard().is_err() {
                return PropResult::Conflict;
            }
            match self.propagate_cheap() {
                PropResult::Conflict => return PropResult::Conflict,
                PropResult::SatModel(m) => return PropResult::SatModel(m),
                PropResult::Enqueued | PropResult::NoChange => {}
            }

            self.tier3_calls += 1;
            let run_heavy_t3 = !self.nonlinear_core
                || self.trail.decision_level() == 0
                || !self.xor.is_empty()
                || !self.amo.is_empty()
                || self.trail.len() * 3 >= self.trail.num_vars * 2
                || (self.tier3_calls & 31) == 0;

            if run_heavy_t3 {
                match self
                    .horn
                    .run_exit(&self.trail, &self.cnf.lit_slab, &self.cnf.clause_offs)
                {
                    PropResult::Conflict => {
                        self.trail.last_conflict = ConflictInfo::AllDecisions;
                        return PropResult::Conflict;
                    }
                    PropResult::SatModel(m) => return PropResult::SatModel(m),
                    PropResult::Enqueued => continue,
                    PropResult::NoChange => {}
                }
            }
            match self.bin.run_scc_exit(
                &mut self.trail,
                &self.cnf.lit_slab,
                &self.cnf.clause_offs,
                &self.bb,
            ) {
                PropResult::Conflict => {
                    self.trail.last_conflict = ConflictInfo::AllDecisions;
                    return PropResult::Conflict;
                }
                PropResult::SatModel(m) => return PropResult::SatModel(m),
                PropResult::Enqueued => continue,
                PropResult::NoChange => {}
            }
            if run_heavy_t3 {
                match self.amo.run_packing_exit(
                    &mut self.trail,
                    &self.cnf.lit_slab,
                    &self.cnf.clause_offs,
                ) {
                    PropResult::Conflict => {
                        self.trail.last_conflict = ConflictInfo::AllDecisions;
                        return PropResult::Conflict;
                    }
                    PropResult::SatModel(m) => return PropResult::SatModel(m),
                    PropResult::Enqueued => continue,
                    PropResult::NoChange => {}
                }
            }
            match self.xor.run_gauss_exit(
                &mut self.trail,
                &self.cnf.lit_slab,
                &self.cnf.clause_offs,
                &self.bb,
            ) {
                PropResult::Conflict => {
                    self.trail.last_conflict = ConflictInfo::AllDecisions;
                    return PropResult::Conflict;
                }
                PropResult::SatModel(m) => return PropResult::SatModel(m),
                PropResult::Enqueued => continue,
                PropResult::NoChange => {}
            }

            if self.trail.decision_level() == 0 && self.bb.epoch() != self.bb_epoch {
                continue;
            }
            return PropResult::NoChange;
        }
    }

    /// Exact `u128`-Dependency Ephemeral 1-UIP Conflict Analysis & CBJ:
    /// - Zero clause DB, zero activity floats.
    /// - Resolves through exact `Reason`s (and exact set bits of `Trail::deps[pv]` for `Reason::DepMask`).
    /// - Extracts exact `uip_deps: u128` for `uip_lit` so chained backjumps never taint irrelevant levels!
    /// - Publishes width-1 (empty mask) units and width-2 / single-bit binaries to `GlobalBlackboard`.
    fn resolve_conflict_loop(&mut self, base_level: usize) -> Result<Option<Vec<u8>>, ()> {
        loop {
            let d = self.trail.decision_level();
            if d <= base_level {
                if d == 0 {
                    self.bb.mark_unsat();
                }
                self.backtrack_to(0);
                return Err(());
            }
            self.conflicts += 1;

            self.seen_epoch = self.seen_epoch.wrapping_add(1);
            if self.seen_epoch == 0 {
                self.seen.fill(0);
                self.seen_epoch = 1;
            }
            let ep = self.seen_epoch;

            self.learnt_buf.clear();
            self.learnt_buf.push(0); // slot 0 reserved for `uip_lit`

            let mut path_c = 0usize;
            let mut max_back_level = 0usize;

            #[inline]
            fn mark_var(
                v: usize,
                d: usize,
                ep: u32,
                trail: &Trail,
                seen: &mut [u32],
                learnt_buf: &mut Vec<Lit>,
                path_c: &mut usize,
                max_back_level: &mut usize,
            ) {
                if v == 0 || v >= seen.len() || seen[v] == ep {
                    return;
                }
                seen[v] = ep;
                let lv = trail.levels[v] as usize;
                if lv == 0 || lv == u32::MAX as usize {
                    return;
                }
                if lv == d {
                    *path_c += 1;
                } else if lv < d {
                    let false_lit = if trail.vals[v] > 0 {
                        lit_neg(lit_pos(v))
                    } else {
                        lit_pos(v)
                    };
                    learnt_buf.push(false_lit);
                    if lv > *max_back_level {
                        *max_back_level = lv;
                    }
                }
            }

            #[inline]
            fn mark_dep_mask(
                mask: u128,
                fallback_lvl: usize,
                d: usize,
                ep: u32,
                trail: &Trail,
                seen: &mut [u32],
                learnt_buf: &mut Vec<Lit>,
                path_c: &mut usize,
                max_back_level: &mut usize,
            ) {
                if (mask & DEP_OVERFLOW) != 0 {
                    for lv in 1..=fallback_lvl {
                        let dl = trail.decision_lit(lv);
                        mark_var(
                            lit_var(dl),
                            d,
                            ep,
                            trail,
                            seen,
                            learnt_buf,
                            path_c,
                            max_back_level,
                        );
                    }
                } else {
                    let mut m = mask;
                    while m != 0 {
                        let lv = m.trailing_zeros() as usize;
                        m &= m - 1;
                        if lv >= 1 && lv <= fallback_lvl {
                            let dl = trail.decision_lit(lv);
                            mark_var(
                                lit_var(dl),
                                d,
                                ep,
                                trail,
                                seen,
                                learnt_buf,
                                path_c,
                                max_back_level,
                            );
                        }
                    }
                }
            }

            // Seed conflict clause from `trail.last_conflict`.
            match self.trail.last_conflict {
                ConflictInfo::Clause(cid) => {
                    let s = self.cnf.clause_offs[cid as usize] as usize;
                    let e = self.cnf.clause_offs[cid as usize + 1] as usize;
                    for &l in &self.cnf.lit_slab[s..e] {
                        mark_var(
                            lit_var(l),
                            d,
                            ep,
                            &self.trail,
                            &mut self.seen,
                            &mut self.learnt_buf,
                            &mut path_c,
                            &mut max_back_level,
                        );
                    }
                }
                ConflictInfo::Binary(a, b) => {
                    mark_var(
                        lit_var(a),
                        d,
                        ep,
                        &self.trail,
                        &mut self.seen,
                        &mut self.learnt_buf,
                        &mut path_c,
                        &mut max_back_level,
                    );
                    mark_var(
                        lit_var(b),
                        d,
                        ep,
                        &self.trail,
                        &mut self.seen,
                        &mut self.learnt_buf,
                        &mut path_c,
                        &mut max_back_level,
                    );
                }
                ConflictInfo::XorRow(rid) => {
                    for &v_u32 in self.xor.row_vars(rid) {
                        mark_var(
                            v_u32 as usize,
                            d,
                            ep,
                            &self.trail,
                            &mut self.seen,
                            &mut self.learnt_buf,
                            &mut path_c,
                            &mut max_back_level,
                        );
                    }
                }
                ConflictInfo::AllDecisions | ConflictInfo::None => {
                    mark_dep_mask(
                        all_levels_mask(d),
                        d,
                        d,
                        ep,
                        &self.trail,
                        &mut self.seen,
                        &mut self.learnt_buf,
                        &mut path_c,
                        &mut max_back_level,
                    );
                }
            }

            // Guard if conflict depended solely on levels < d (e.g., async BB unit/binary).
            if path_c == 0 {
                let mut early_dep = 0u128;
                for &a in &self.learnt_buf[1..] {
                    early_dep |= self.trail.deps[lit_var(a)];
                }
                if early_dep == 0 {
                    if base_level == 0 {
                        self.bb.mark_unsat();
                    }
                    self.backtrack_to(0);
                    return Err(());
                }
                if (early_dep & DEP_OVERFLOW) == 0 && mask_highest_level(early_dep) <= base_level {
                    self.backtrack_to(0);
                    return Err(());
                }
                mark_dep_mask(
                    all_levels_mask(d),
                    d,
                    d,
                    ep,
                    &self.trail,
                    &mut self.seen,
                    &mut self.learnt_buf,
                    &mut path_c,
                    &mut max_back_level,
                );
            }

            // Walk backward along `trail.lits` until First UIP (`path_c == 1`).
            let mut idx = self.trail.len();
            let uip_lit;
            loop {
                debug_assert!(idx > 0);
                idx -= 1;
                let p = self.trail.lits[idx];
                let pv = lit_var(p);
                if self.seen[pv] != ep {
                    continue;
                }
                if path_c == 1 {
                    uip_lit = lit_neg(p);
                    break;
                }
                path_c -= 1;
                match self.trail.reasons[pv] {
                    Reason::Clause(cid) => {
                        let s = self.cnf.clause_offs[cid as usize] as usize;
                        let e = self.cnf.clause_offs[cid as usize + 1] as usize;
                        for &l in &self.cnf.lit_slab[s..e] {
                            let lv_var = lit_var(l);
                            if lv_var != pv {
                                mark_var(
                                    lv_var,
                                    d,
                                    ep,
                                    &self.trail,
                                    &mut self.seen,
                                    &mut self.learnt_buf,
                                    &mut path_c,
                                    &mut max_back_level,
                                );
                            }
                        }
                    }
                    Reason::Binary(u) => {
                        mark_var(
                            lit_var(u),
                            d,
                            ep,
                            &self.trail,
                            &mut self.seen,
                            &mut self.learnt_buf,
                            &mut path_c,
                            &mut max_back_level,
                        );
                    }
                    Reason::XorRow(rid) => {
                        for &w_u32 in self.xor.row_vars(rid) {
                            let w = w_u32 as usize;
                            if w != pv {
                                mark_var(
                                    w,
                                    d,
                                    ep,
                                    &self.trail,
                                    &mut self.seen,
                                    &mut self.learnt_buf,
                                    &mut path_c,
                                    &mut max_back_level,
                                );
                            }
                        }
                    }
                    Reason::DepMask => {
                        // Exact bitmask expansion: ONLY touches the exact levels in `deps[pv]`!
                        let plvl = self.trail.levels[pv] as usize;
                        let pmask = self.trail.deps[pv];
                        mark_dep_mask(
                            pmask,
                            plvl,
                            d,
                            ep,
                            &self.trail,
                            &mut self.seen,
                            &mut self.learnt_buf,
                            &mut path_c,
                            &mut max_back_level,
                        );
                    }
                    Reason::Decision => {
                        uip_lit = lit_neg(p);
                        break;
                    }
                }
            }

            // Compute exact `uip_deps` from the union of dependencies of all `learnt_buf[1..]` literals!
            let mut uip_deps = 0u128;
            for &a in &self.learnt_buf[1..] {
                uip_deps |= self.trail.deps[lit_var(a)];
            }

            let clause_len = self.learnt_buf.len();
            if clause_len == 1 || uip_deps == 0 {
                // Globally entailed level-0 unit!
                if self.bb.publish_unit(uip_lit) == PublishRes::GlobalUnsat {
                    self.backtrack_to(0);
                    return Err(());
                }
                if d > base_level + 1 {
                    self.backjumps += 1;
                }
                if base_level == 0 {
                    self.backtrack_to(0);
                    if self
                        .trail
                        .enqueue_with_dep(uip_lit, Reason::Decision, 0)
                        .is_err()
                    {
                        self.bb.mark_unsat();
                        return Err(());
                    }
                } else {
                    self.backtrack_to(base_level);
                    if self
                        .trail
                        .enqueue_with_dep(uip_lit, Reason::DepMask, 0)
                        .is_err()
                    {
                        self.backtrack_to(0);
                        return Err(());
                    }
                }
            } else if clause_len == 2 {
                // Globally entailed binary `(uip_lit \/ a1)`!
                let a1 = self.learnt_buf[1];
                if self.bb.publish_bin(uip_lit, a1) == PublishRes::GlobalUnsat {
                    self.backtrack_to(0);
                    return Err(());
                }
                if self.bin.try_add_learned_binary(uip_lit, a1) {
                    self.learned_bins += 1;
                }
                let exact_back = if (uip_deps & DEP_OVERFLOW) != 0 {
                    max_back_level
                } else {
                    mask_highest_level(uip_deps)
                };
                let target = exact_back.max(base_level);
                if d > target + 1 {
                    self.backjumps += 1;
                }
                self.backtrack_to(target);
                // If `exact_back` jumped even lower than `level(a1)`, `a1` is unassigned; use `DepMask`!
                let reason = if self.trail.eval(lit_neg(a1)) > 0 {
                    Reason::Binary(lit_neg(a1))
                } else {
                    Reason::DepMask
                };
                if self
                    .trail
                    .enqueue_with_dep(uip_lit, reason, uip_deps)
                    .is_err()
                {
                    continue;
                }
            } else if (uip_deps & DEP_OVERFLOW) == 0 && uip_deps.count_ones() == 1 {
                // Single-bit exact dependency collapse: `F /\ dec_k |= uip_lit` => global binary `(~dec_k \/ uip_lit)`!
                let k = uip_deps.trailing_zeros() as usize;
                let dk = self.trail.decision_lit(k);
                let neg_dk = lit_neg(dk);
                if self.bb.publish_bin(uip_lit, neg_dk) == PublishRes::GlobalUnsat {
                    self.backtrack_to(0);
                    return Err(());
                }
                if self.bin.try_add_learned_binary(uip_lit, neg_dk) {
                    self.learned_bins += 1;
                }
                let target = k.max(base_level);
                if d > target + 1 {
                    self.backjumps += 1;
                }
                self.backtrack_to(target);
                if self
                    .trail
                    .enqueue_with_dep(uip_lit, Reason::Binary(dk), uip_deps)
                    .is_err()
                {
                    continue;
                }
            } else {
                // Ephemeral 1-UIP (len >= 3): discard clause, preserve EXACT `u128` dependency mask!
                let exact_back = if (uip_deps & DEP_OVERFLOW) != 0 {
                    max_back_level
                } else {
                    mask_highest_level(uip_deps)
                };
                let target = exact_back.max(base_level);
                if d > target + 1 {
                    self.backjumps += 1;
                }
                self.backtrack_to(target);
                if self
                    .trail
                    .enqueue_with_dep(uip_lit, Reason::DepMask, uip_deps)
                    .is_err()
                {
                    continue;
                }
            }

            match self.deduce_to_quiescence() {
                PropResult::Conflict => continue,
                PropResult::SatModel(m) => return Ok(Some(m)),
                PropResult::NoChange | PropResult::Enqueued => return Ok(None),
            }
        }
    }

    /// 1-step failed-literal + backbone lookahead over the top-K Backdoor-to-Schaefer candidates.
    /// Computes exact `u128` dependency masks for every probe-forced failed literal and backbone unit!
    fn probe_and_pick_branch(&mut self, k: usize) -> ProbeResult {
        let (target, residual_vars) = self.brancher.top_k_with_island(
            &self.trail,
            &self.cnf.lit_slab,
            &self.cnf.clause_offs,
            &self.xor,
            self.horn.best_flip(),
            k,
            &mut self.probe_cands,
        );
        self.nonlinear_core = target == TargetIsland::TwoSat
            && residual_vars > 24
            && self.xor.is_empty()
            && self.amo.is_empty();

        if self.probe_cands.is_empty() {
            return ProbeResult::SatModel(self.trail.extract_model());
        }

        let base_level = self.trail.decision_level();
        let probe_lvl = base_level + 1;
        let probe_bit = if probe_lvl < 128 {
            1u128 << probe_lvl
        } else {
            0u128
        };
        let base_len = self.trail.len();

        let mut best_lit = self.probe_cands[0];
        let mut best_score: u64 = 0;

        let num_cands = self.probe_cands.len();
        for idx in 0..num_cands {
            let cand = self.probe_cands[idx];
            if self.trail.vals[lit_var(cand)] != 0 {
                continue;
            }

            // Probe `+cand`
            self.probe_epoch = self.probe_epoch.wrapping_add(1);
            if self.probe_epoch == 0 {
                self.probe_pos_mark.fill(0);
                self.probe_epoch = 1;
            }
            let ep = self.probe_epoch;

            let mut pos_conflict = false;
            let mut pos_fail_dep = 0u128;
            let mut pos_delta = 0u64;
            if self.trail.new_decision(cand).is_err() {
                pos_conflict = true;
                pos_fail_dep = all_levels_mask(base_level);
            } else {
                match self.propagate_cheap() {
                    PropResult::Conflict => {
                        pos_conflict = true;
                        let raw = self.current_conflict_dep_mask();
                        pos_fail_dep = if probe_lvl < 128 {
                            raw & !probe_bit
                        } else {
                            DEP_OVERFLOW
                        };
                    }
                    PropResult::SatModel(m) => return ProbeResult::SatModel(m),
                    PropResult::NoChange | PropResult::Enqueued => {
                        pos_delta = (self.trail.len() - base_len) as u64;
                        for &l in &self.trail.lits[base_len..] {
                            self.probe_pos_mark[l as usize] = ep;
                            let d = self.trail.deps[lit_var(l)];
                            self.probe_pos_dep[l as usize] = if probe_lvl < 128 {
                                d & !probe_bit
                            } else {
                                DEP_OVERFLOW
                            };
                        }
                    }
                }
            }
            self.backtrack_to(base_level);

            if pos_conflict {
                let forced = lit_neg(cand);
                self.failed_lits += 1;
                if pos_fail_dep == 0 {
                    let _ = self.bb.publish_unit(forced);
                } else if (pos_fail_dep & DEP_OVERFLOW) == 0 && pos_fail_dep.count_ones() == 1 {
                    let dl = self
                        .trail
                        .decision_lit(pos_fail_dep.trailing_zeros() as usize);
                    let _ = self.bb.publish_bin(lit_neg(dl), forced);
                }
                if self
                    .trail
                    .enqueue_with_dep(forced, Reason::DepMask, pos_fail_dep)
                    .is_err()
                {
                    self.trail.last_conflict = ConflictInfo::AllDecisions;
                    return ProbeResult::Conflict;
                }
                return ProbeResult::ForcedUnits;
            }

            // Probe `-cand`
            let neg_cand = lit_neg(cand);
            let mut neg_conflict = false;
            let mut neg_fail_dep = 0u128;
            let mut neg_delta = 0u64;
            self.probe_backbone.clear();

            if self.trail.new_decision(neg_cand).is_err() {
                neg_conflict = true;
                neg_fail_dep = all_levels_mask(base_level);
            } else {
                match self.propagate_cheap() {
                    PropResult::Conflict => {
                        neg_conflict = true;
                        let raw = self.current_conflict_dep_mask();
                        neg_fail_dep = if probe_lvl < 128 {
                            raw & !probe_bit
                        } else {
                            DEP_OVERFLOW
                        };
                    }
                    PropResult::SatModel(m) => return ProbeResult::SatModel(m),
                    PropResult::NoChange | PropResult::Enqueued => {
                        neg_delta = (self.trail.len() - base_len) as u64;
                        for &l in &self.trail.lits[base_len..] {
                            if self.probe_pos_mark[l as usize] == ep {
                                let nd = if probe_lvl < 128 {
                                    self.trail.deps[lit_var(l)] & !probe_bit
                                } else {
                                    DEP_OVERFLOW
                                };
                                self.probe_backbone
                                    .push((l, self.probe_pos_dep[l as usize] | nd));
                            }
                        }
                    }
                }
            }
            self.backtrack_to(base_level);

            if neg_conflict {
                self.failed_lits += 1;
                if neg_fail_dep == 0 {
                    let _ = self.bb.publish_unit(cand);
                } else if (neg_fail_dep & DEP_OVERFLOW) == 0 && neg_fail_dep.count_ones() == 1 {
                    let dl = self
                        .trail
                        .decision_lit(neg_fail_dep.trailing_zeros() as usize);
                    let _ = self.bb.publish_bin(lit_neg(dl), cand);
                }
                if self
                    .trail
                    .enqueue_with_dep(cand, Reason::DepMask, neg_fail_dep)
                    .is_err()
                {
                    self.trail.last_conflict = ConflictInfo::AllDecisions;
                    return ProbeResult::Conflict;
                }
                return ProbeResult::ForcedUnits;
            }

            if !self.probe_backbone.is_empty() {
                self.failed_lits += self.probe_backbone.len() as u64;
                for i in 0..self.probe_backbone.len() {
                    let (u, udep) = self.probe_backbone[i];
                    if udep == 0 {
                        let _ = self.bb.publish_unit(u);
                    } else if (udep & DEP_OVERFLOW) == 0 && udep.count_ones() == 1 {
                        let dl = self.trail.decision_lit(udep.trailing_zeros() as usize);
                        let _ = self.bb.publish_bin(lit_neg(dl), u);
                    }
                    if self
                        .trail
                        .enqueue_with_dep(u, Reason::DepMask, udep)
                        .is_err()
                    {
                        self.trail.last_conflict = ConflictInfo::AllDecisions;
                        return ProbeResult::Conflict;
                    }
                }
                return ProbeResult::ForcedUnits;
            }

            let score = pos_delta * neg_delta * 4 + pos_delta + neg_delta + 1;
            if score > best_score {
                best_score = score;
                best_lit = if pos_delta >= neg_delta {
                    cand
                } else {
                    neg_cand
                };
            }
        }

        if best_score == 1 {
            let v = lit_var(best_lit);
            let sp = self.trail.saved_phase[v];
            if sp != 0 {
                let want_neg = sp < 0;
                if lit_is_neg(best_lit) != want_neg {
                    best_lit = lit_neg(best_lit);
                }
            }
        }

        ProbeResult::Branch(best_lit)
    }

    /// Iterative search under an optional initial cube of assumptions.
    /// Every decision level `1..=decision_level()` has exactly one decision literal on `Trail`.
    pub fn solve_under_cube(&mut self, cube: &[Lit], stop: &AtomicBool) -> SolveOutcome {
        if self.unsat_init || self.bb.is_unsat() {
            return SolveOutcome::Unsat;
        }
        self.backtrack_to(0);

        match self.deduce_to_quiescence() {
            PropResult::Conflict => {
                self.bb.mark_unsat();
                return SolveOutcome::Unsat;
            }
            PropResult::SatModel(m) => return SolveOutcome::Sat(m),
            PropResult::NoChange | PropResult::Enqueued => {}
        }

        for &lit in cube {
            let ev = self.trail.eval(lit);
            if ev < 0 {
                self.backtrack_to(0);
                return SolveOutcome::Unsat;
            }
            if ev > 0 {
                continue;
            }
            if self.trail.new_decision(lit).is_err() {
                self.backtrack_to(0);
                return SolveOutcome::Unsat;
            }
            match self.deduce_to_quiescence() {
                PropResult::Conflict => {
                    self.backtrack_to(0);
                    return SolveOutcome::Unsat;
                }
                PropResult::SatModel(m) => return SolveOutcome::Sat(m),
                PropResult::NoChange | PropResult::Enqueued => {}
            }
        }
        let base_level = self.trail.decision_level();

        loop {
            if stop.load(Ordering::Relaxed) {
                return SolveOutcome::Interrupted;
            }
            if self.bb.is_unsat() {
                return SolveOutcome::Unsat;
            }

            let cur_level = self.trail.decision_level();
            let rel_depth = cur_level - base_level;
            let probe_k = if rel_depth <= 2 { 16 } else { 8 };

            let lit = match self.probe_and_pick_branch(probe_k) {
                ProbeResult::SatModel(m) => return SolveOutcome::Sat(m),
                ProbeResult::ForcedUnits => match self.deduce_to_quiescence() {
                    PropResult::SatModel(m) => return SolveOutcome::Sat(m),
                    PropResult::NoChange | PropResult::Enqueued => continue,
                    PropResult::Conflict => match self.resolve_conflict_loop(base_level) {
                        Ok(Some(m)) => return SolveOutcome::Sat(m),
                        Ok(None) => continue,
                        Err(()) => return SolveOutcome::Unsat,
                    },
                },
                ProbeResult::Conflict => match self.resolve_conflict_loop(base_level) {
                    Ok(Some(m)) => return SolveOutcome::Sat(m),
                    Ok(None) => continue,
                    Err(()) => return SolveOutcome::Unsat,
                },
                ProbeResult::Branch(l) => l,
            };

            self.splits += 1;
            let conflict = if self.trail.new_decision(lit).is_err() {
                true
            } else {
                match self.deduce_to_quiescence() {
                    PropResult::SatModel(m) => return SolveOutcome::Sat(m),
                    PropResult::NoChange | PropResult::Enqueued => false,
                    PropResult::Conflict => true,
                }
            };

            if conflict {
                match self.resolve_conflict_loop(base_level) {
                    Ok(Some(m)) => return SolveOutcome::Sat(m),
                    Ok(None) => continue,
                    Err(()) => return SolveOutcome::Unsat,
                }
            }
        }
    }
}

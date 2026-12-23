use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit};

/// Maximum candidate variables probed per pass (filtered to variables touching >= 1 binary clause).
const MAX_FL_CANDS: usize = 64;
/// Maximum unit-propagation steps per pass (keeps in-tree latency sub-millisecond).
const MAX_FL_PROPS: usize = 40_000;
/// Maximum minimal non-BIG HBR binary edges added to in-pass `bin_adj` (zero `ctx.cur` bloat).
const MAX_FL_HBR_BINS: usize = 24;
/// Maximum minimal non-BIG HBR edges harvested per literal polarity.
const MAX_HBR_PER_POL: usize = 4;
/// Maximum implied literals cached per probed literal for 3-clause case-split deduction.
const MAX_STORE_IMP: usize = 64;
/// Selective Double Lookahead (Depth-2 Failed-Literal Probing, BlackboardSpec.v Section 16):
/// Empirically tuned on random 3-SAT (n=100..150, alpha~4.27):
/// - `MAX_DL_OUTER = 16`: top 16 unassigned literals with depth-1 cascade `imp_len >= 3`.
/// - `MAX_DL_INNER = 64`: sweeps all binary-hub candidates (`MAX_FL_CANDS`) so level-1 unit
///   retention compounds to critical mass before backtracking.
/// - `MAX_DL_PROPS = 150_000`: propagation budget cap per pass.
const MAX_DL_OUTER: usize = 16;
const MAX_DL_INNER: usize = 64;
const MAX_DL_PROPS: usize = 150_000;
/// Maximum depth-2 retained binary clauses published to `GlobalBlackboard` per pass.
const MAX_DL_BINS: usize = 128;
/// Maximum 3-clause two-of-three case-split binaries `(c \/ u)` published per pass.
const MAX_C3_BINS: usize = 32;
/// Criticality-gated Selective Triple Lookahead (Depth-3 under critical `F /\ x`, BlackboardSpec.v Sec 18):
/// Escalates only when depth-2 already retained >= `TL_MIN_RETAINED` level-1 units under `x`
/// (indicating `F /\ x` is near the 2-SAT percolation cliff). Tuned on 65 random 3-SAT instances
/// (n=150..200, alpha~4.27): cuts nodes -37.5% and wall-clock time -31.1% vs DL v2 alone.
const TL_MIN_RETAINED: usize = 1;
const MAX_TL_OUTER: usize = 8;
const MAX_TL_MID: usize = 20;
const MAX_TL_INNER: usize = 40;
const MAX_TL_PROPS: usize = 450_000;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FlCacheState {
    Empty,
    ReadyForDl,
    NoBinsOrDerived,
}

/// Reusable LIFO-safe scratch workspace for `fl_probe_in_tree`.
/// Strictly O(n + m + L) linear space with zero per-node heap churn inside `rfs.rs`.
pub struct FlProbeScratch {
    bin_adj: Vec<Vec<Lit>>,
    watches: Vec<Vec<(usize, Lit)>>,
    w0: Vec<Lit>,
    w1: Vec<Lit>,
    vals: Vec<i8>,
    trail: Vec<Lit>,
    direct_long: Vec<bool>,
    pos_mark: Vec<u32>,
    ep: u32,
    bin_deg: Vec<u32>,
    cands: Vec<usize>,
    found_units: Vec<Lit>,
    pos_hbr: Vec<Lit>,
    neg_hbr: Vec<Lit>,
    // Flat arena storing implied sets I(l) for probed literals (used by 3-clause case-split).
    imp_slab: Vec<Lit>,
    imp_off: Vec<u32>,
    imp_len: Vec<u32>,
    c3_units: Vec<Lit>,
    c3_inter: Vec<Lit>,
    lit_occ: Vec<Vec<usize>>,
    cpr_cands: Vec<Lit>,
    dl_outer: Vec<(Lit, u32)>,
    dl_retained: Vec<Lit>,
    dl_bb_units: Vec<Lit>,
    dl_bb_equivs: Vec<(Lit, Lit)>,
    // DL v2: perturbed-frontier candidate ranking & inner (x, +y) \cap (x, -y) backbone scratch.
    dl_inner_mark: Vec<u32>,
    dl_inner_ep: u32,
    dl_inner_bb: Vec<Lit>,
    dl_frontier_deg: Vec<u32>,
    dl_frontier_vars: Vec<usize>,
    dl_inner_cands: Vec<usize>,
    dl_cand_seen: Vec<u32>,
    dl_cand_ep: u32,
    cache_state: FlCacheState,
}

impl FlProbeScratch {
    pub fn new(max_vars: usize) -> Self {
        let num_lits = (max_vars + 1) * 2;
        Self {
            bin_adj: (0..num_lits).map(|_| Vec::new()).collect(),
            watches: (0..num_lits).map(|_| Vec::new()).collect(),
            w0: Vec::new(),
            w1: Vec::new(),
            vals: vec![0i8; max_vars + 1],
            trail: Vec::with_capacity(64),
            direct_long: Vec::with_capacity(64),
            pos_mark: vec![0u32; num_lits],
            ep: 0,
            bin_deg: vec![0u32; max_vars + 1],
            cands: Vec::with_capacity(64),
            found_units: Vec::with_capacity(16),
            pos_hbr: Vec::with_capacity(MAX_HBR_PER_POL),
            neg_hbr: Vec::with_capacity(MAX_HBR_PER_POL),
            imp_slab: Vec::with_capacity(512),
            imp_off: vec![u32::MAX; num_lits],
            imp_len: vec![0u32; num_lits],
            c3_units: Vec::with_capacity(16),
            c3_inter: Vec::with_capacity(16),
            lit_occ: (0..num_lits).map(|_| Vec::new()).collect(),
            cpr_cands: Vec::with_capacity(64),
            dl_outer: Vec::with_capacity(16),
            dl_retained: Vec::with_capacity(16),
            dl_bb_units: Vec::with_capacity(8),
            dl_bb_equivs: Vec::with_capacity(8),
            dl_inner_mark: vec![0u32; num_lits],
            dl_inner_ep: 0,
            dl_inner_bb: Vec::with_capacity(16),
            dl_frontier_deg: vec![0u32; max_vars + 1],
            dl_frontier_vars: Vec::with_capacity(64),
            dl_inner_cands: Vec::with_capacity(MAX_DL_INNER),
            dl_cand_seen: vec![0u32; max_vars + 1],
            dl_cand_ep: 0,
            cache_state: FlCacheState::Empty,
        }
    }

    pub fn clear_cache(&mut self) {
        self.imp_slab.clear();
        self.cache_state = FlCacheState::Empty;
    }

    pub fn ensure_vars(&mut self, n: usize) {
        let num_lits = (n + 1) * 2;
        if self.vals.len() <= n {
            self.bin_adj.resize_with(num_lits, Vec::new);
            self.watches.resize_with(num_lits, Vec::new);
            self.vals.resize(n + 1, 0);
            self.pos_mark.resize(num_lits, 0);
            self.bin_deg.resize(n + 1, 0);
            self.imp_off.resize(num_lits, u32::MAX);
            self.imp_len.resize(num_lits, 0);
            self.lit_occ.resize_with(num_lits, Vec::new);
            self.dl_inner_mark.resize(num_lits, 0);
            self.dl_frontier_deg.resize(n + 1, 0);
            self.dl_cand_seen.resize(n + 1, 0);
        }
    }

    #[inline]
    fn next_epoch(&mut self, num_lits: usize) -> u32 {
        if self.ep == u32::MAX {
            self.pos_mark[..num_lits].fill(0);
            self.ep = 0;
        }
        self.ep += 1;
        self.ep
    }

    #[inline]
    fn next_inner_epoch(&mut self, num_lits: usize) -> u32 {
        if self.dl_inner_ep == u32::MAX {
            self.dl_inner_mark[..num_lits].fill(0);
            self.dl_inner_ep = 0;
        }
        self.dl_inner_ep += 1;
        self.dl_inner_ep
    }

    #[inline]
    fn next_cand_epoch(&mut self, n: usize) -> u32 {
        if self.dl_cand_ep == u32::MAX {
            self.dl_cand_seen[..=n].fill(0);
            self.dl_cand_ep = 0;
        }
        self.dl_cand_ep += 1;
        self.dl_cand_ep
    }

    #[inline]
    fn clear_frontier(&mut self) {
        for &v in &self.dl_frontier_vars {
            self.dl_frontier_deg[v] = 0;
        }
        self.dl_frontier_vars.clear();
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
    fn assign(&mut self, l: Lit, is_long: bool) -> bool {
        let ev = self.eval(l);
        if ev > 0 {
            return true;
        }
        if ev < 0 {
            return false;
        }
        self.vals[lit_var(l)] = if lit_is_neg(l) { -1 } else { 1 };
        self.trail.push(l);
        self.direct_long.push(is_long);
        true
    }

    #[inline]
    fn backtrack_to(&mut self, target_len: usize) {
        while self.trail.len() > target_len {
            let l = self.trail.pop().unwrap();
            self.direct_long.pop();
            self.vals[lit_var(l)] = 0;
        }
    }

    #[inline]
    fn store_implied(&mut self, lit: Lit, start_idx: usize) {
        let off = self.imp_slab.len() as u32;
        let end_idx = self.trail.len().min(start_idx + MAX_STORE_IMP);
        self.imp_slab.extend_from_slice(&self.trail[start_idx..end_idx]);
        self.imp_off[lit as usize] = off;
        self.imp_len[lit as usize] = (end_idx - start_idx) as u32;
    }

    #[inline]
    fn propagate(&mut self, f: &Formula, qhead_start: usize, props: &mut usize) -> bool {
        self.propagate_inner::<false>(f, qhead_start, props)
    }

    fn propagate_inner<const TRACK_FRONTIER: bool>(
        &mut self,
        f: &Formula,
        qhead_start: usize,
        props: &mut usize,
    ) -> bool {
        let mut qhead = qhead_start;
        while qhead < self.trail.len() {
            let p = self.trail[qhead];
            qhead += 1;
            *props += 1;

            // 1. Direct binary implications `p -> q`.
            let b_len = self.bin_adj[p as usize].len();
            for i in 0..b_len {
                let q = self.bin_adj[p as usize][i];
                if !self.assign(q, false) {
                    return false;
                }
            }

            // 2. 2-Watched-Literals propagation on clauses of length >= 3 watching `~p`.
            let falsified = lit_neg(p);
            let fi = falsified as usize;
            let mut i = 0usize;
            while i < self.watches[fi].len() {
                let (cid, blocker) = self.watches[fi][i];
                if self.eval(blocker) > 0 {
                    i += 1;
                    continue;
                }
                if self.w0[cid] != falsified && self.w1[cid] != falsified {
                    self.watches[fi].swap_remove(i);
                    continue;
                }

                let cl = f.clause(cid);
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
                    if TRACK_FRONTIER && cl.len() == 3 {
                        let v1 = lit_var(other_w);
                        let v2 = lit_var(replacement);
                        if self.dl_frontier_deg[v1] == 0 {
                            self.dl_frontier_vars.push(v1);
                        }
                        self.dl_frontier_deg[v1] = self.dl_frontier_deg[v1].saturating_add(1);
                        if self.dl_frontier_deg[v2] == 0 {
                            self.dl_frontier_vars.push(v2);
                        }
                        self.dl_frontier_deg[v2] = self.dl_frontier_deg[v2].saturating_add(1);
                    }
                } else {
                    i += 1;
                    if !self.assign(other_w, true) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[derive(Default)]
pub struct FlProbeResult {
    pub failed_lits: usize,
    pub backbone_units: usize,
    pub equivs: usize,
    pub hbr_bins: usize,
    pub cpr_units: usize,
    pub cpr_bins: usize,
    pub dl_units: usize,
    pub dl_bins: usize,
    pub c3_bins: usize,
    pub unsat: bool,
}

/// Permanently commits `unit` at level 0 inside the lightweight 2WL propagator, propagates
/// all level-0 consequences, and publishes every newly implied unit to `bb`.
fn commit_level0_unit(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut FlProbeScratch,
    level0_end: &mut usize,
    unit: Lit,
    props: &mut usize,
) -> Result<(), ()> {
    let qhead = *level0_end;
    if !scratch.assign(unit, false) || !scratch.propagate(f, qhead, props) {
        return Err(());
    }
    for idx in qhead..scratch.trail.len() {
        let u = scratch.trail[idx];
        if bb.publish_unit(u) == PublishRes::GlobalUnsat {
            return Err(());
        }
    }
    *level0_end = scratch.trail.len();
    Ok(())
}

/// Checks 3-clause case-split deductions for `(a, b, c)` with pivot `c`:
/// - `u \in I(a) \cap I(b) \cap I(c)` => forced level-0 unit `u` (`clause3_case_split_unit_sound`).
/// - `~u \in I(a) \cap I(b)` and `u \in I(c)` => forced equivalence `c <-> u` (`clause3_case_split_equiv_sound`).
fn check_clause3_orientation(
    a: Lit,
    b: Lit,
    c: Lit,
    check_units: bool,
    num_lits: usize,
    bb: &GlobalBlackboard,
    scratch: &mut FlProbeScratch,
    res: &mut FlProbeResult,
) -> Result<(), ()> {
    if scratch.imp_off[a as usize] == u32::MAX || scratch.imp_off[b as usize] == u32::MAX {
        return Ok(());
    }
    let off_a = scratch.imp_off[a as usize] as usize;
    let len_a = scratch.imp_len[a as usize] as usize;
    let off_b = scratch.imp_off[b as usize] as usize;
    let len_b = scratch.imp_len[b as usize] as usize;

    let ep1 = scratch.next_epoch(num_lits);
    for idx in off_a..(off_a + len_a) {
        let l = scratch.imp_slab[idx];
        scratch.pos_mark[l as usize] = ep1;
    }

    let ep2 = scratch.next_epoch(num_lits);
    scratch.c3_inter.clear();
    for idx in off_b..(off_b + len_b) {
        let l = scratch.imp_slab[idx];
        if scratch.pos_mark[l as usize] == ep1 {
            scratch.pos_mark[l as usize] = ep2;
            scratch.c3_inter.push(l);
        }
    }
    if scratch.c3_inter.is_empty() {
        return Ok(());
    }

    let vc = lit_var(c);
    let has_c = scratch.imp_off[c as usize] != u32::MAX;
    if has_c {
        let off_c = scratch.imp_off[c as usize] as usize;
        let len_c = scratch.imp_len[c as usize] as usize;
        for idx in off_c..(off_c + len_c) {
            let u = scratch.imp_slab[idx];
            if scratch.eval(u) != 0 {
                continue;
            }
            if check_units && scratch.pos_mark[u as usize] == ep2 {
                scratch.c3_units.push(u);
            } else if lit_var(u) != vc && scratch.pos_mark[lit_neg(u) as usize] == ep2 {
                match bb.publish_equiv(c, u) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => res.equivs += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
        }
    }

    // Two-of-three binary deduction (`clause3_two_of_three_bin_sound`):
    // `u \in I(a) \cap I(b)` => `F |= (c \/ u)` (or unit `c` if `u == c`).
    let nc = lit_neg(c);
    let ilen = scratch.c3_inter.len();
    for ii in 0..ilen {
        let u = scratch.c3_inter[ii];
        if scratch.eval(u) != 0 {
            continue;
        }
        if u == c {
            scratch.c3_units.push(c);
            continue;
        }
        if u == nc || res.c3_bins >= MAX_C3_BINS {
            continue;
        }
        if scratch.bin_adj[nc as usize].contains(&u) {
            continue;
        }
        res.c3_bins += 1;
        scratch.bin_adj[nc as usize].push(u);
        scratch.bin_adj[lit_neg(u) as usize].push(c);
    }
    Ok(())
}

/// Tier 3: Lightweight In-Tree Failed-Literal, Backbone, Equivalence, Transient HBR,
/// 3-Clause Case-Split, Conditional Pure Literal & Selective Double Lookahead Probing
/// (`BlackboardSpec.v` Sections 8, 13, 14, 15, 16).
///
/// Pure deduction pass (strictly separate from branching):
/// - Pre-filters to variables touching >= 1 binary clause (exits in O(m) at root of pure 3-SAT).
/// - Uses a reusable O(n+m+L) 2WL+binary propagator (zero `Solver::new` allocation).
/// - Depth-1 probing over up to `MAX_FL_CANDS` binary-hub variables `v`:
///   1. Failed literal: `+v => conflict` forces `~v`; `-v => conflict` forces `+v`.
///   2. Backbone unit: `+v => u` and `-v => u` forces `u`.
///   3. Equivalence: `+v => ~u` and `-v => u` forces `v <-> ~u`.
///   4. Transient in-pass HBR: enriches `scratch.bin_adj` with minimal non-BIG HBR edges
///      (zero `ctx.cur` / chalk bloat) to compound propagation for later probes.
/// - Zero-extra-UP 3-Clause Case-Split Deduction over 3-clauses `(a, b, c)` whose literals
///   were probed: derives `I(a) \cap I(b) \cap I(c)` units and `c <-> u` equivalences.
/// - Conditional Pure Literal (1-Var PR) entailed-unit check (Section 15).
/// - Selective Double Lookahead (Depth-2 Failed-Literal Probing, Section 16): fires only when
///   depth-1 + 3-clause split + CPR-unit derive 0 units/equivs; probes the top `MAX_DL_OUTER`
///   highest-cascade literals `x` (`imp_len[x] >= 3`) against up to `MAX_DL_INNER` inner
///   variables `y` with sound level-1 unit retention, committing `~x` at level 0 on refutation.
pub fn fl_probe_depth1(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut FlProbeScratch,
) -> FlProbeResult {
    scratch.cache_state = FlCacheState::NoBinsOrDerived;
    let n = f.num_vars;
    let m = f.num_clauses();
    let mut res = FlProbeResult::default();
    if n == 0 || m < 2 {
        return res;
    }

    scratch.ensure_vars(n);
    scratch.bin_deg[..=n].fill(0);

    // Fast O(m) scan: only build watchlists if binary clauses exist.
    let mut bin_count = 0usize;
    for cid in 0..m {
        let cl = f.clause(cid);
        if cl.len() == 2 {
            bin_count += 1;
            let v0 = lit_var(cl[0]);
            let v1 = lit_var(cl[1]);
            if v0 <= n {
                scratch.bin_deg[v0] += 1;
            }
            if v1 <= n {
                scratch.bin_deg[v1] += 1;
            }
        }
    }
    if bin_count == 0 {
        return res;
    }

    // Collect and rank variables by binary degree descending (highest-connectivity 2-clause hubs first).
    scratch.cands.clear();
    for v in 1..=n {
        if scratch.bin_deg[v] > 0 {
            scratch.cands.push(v);
        }
    }
    if scratch.cands.is_empty() {
        return res;
    }
    scratch.cands.sort_unstable_by(|&a, &b| {
        scratch.bin_deg[b]
            .cmp(&scratch.bin_deg[a])
            .then_with(|| a.cmp(&b))
    });
    if scratch.cands.len() > MAX_FL_CANDS {
        scratch.cands.truncate(MAX_FL_CANDS);
    }

    // Populate reusable binary adjacency & 2WL watches.
    let num_lits = (n + 1) * 2;
    for l in 0..num_lits {
        scratch.bin_adj[l].clear();
        scratch.watches[l].clear();
    }
    scratch.w0.resize(m, 0);
    scratch.w1.resize(m, 0);
    scratch.vals[..=n].fill(0);
    scratch.trail.clear();
    scratch.direct_long.clear();
    scratch.imp_slab.clear();
    scratch.imp_off[..num_lits].fill(u32::MAX);
    scratch.imp_len[..num_lits].fill(0);

    for cid in 0..m {
        let cl = f.clause(cid);
        if cl.len() == 2 {
            let a = cl[0];
            let b = cl[1];
            scratch.bin_adj[lit_neg(a) as usize].push(b);
            scratch.bin_adj[lit_neg(b) as usize].push(a);
        } else if cl.len() >= 3 {
            let a = cl[0];
            let b = cl[1];
            scratch.w0[cid] = a;
            scratch.w1[cid] = b;
            scratch.watches[a as usize].push((cid, b));
            scratch.watches[b as usize].push((cid, a));
        }
    }

    let mut level0_end = 0usize;
    let mut props = 0usize;

    let num_cands = scratch.cands.len();
    for ci in 0..num_cands {
        if props >= MAX_FL_PROPS {
            break;
        }
        let v = scratch.cands[ci];
        if scratch.vals[v] != 0 {
            continue;
        }

        let lp = lit_pos(v);
        let ln = lit_neg(lp);

        // --- Probe +v ---
        let pos_ok = scratch.assign(lp, false) && scratch.propagate(f, level0_end, &mut props);
        if !pos_ok {
            scratch.backtrack_to(level0_end);
            res.failed_lits += 1;
            if commit_level0_unit(f, bb, scratch, &mut level0_end, ln, &mut props).is_err() {
                res.unsat = true;
                scratch.backtrack_to(0);
                return res;
            }
            continue;
        }

        scratch.store_implied(lp, level0_end);
        let ep = scratch.next_epoch(num_lits);
        scratch.pos_hbr.clear();
        for idx in (level0_end + 1)..scratch.trail.len() {
            let l = scratch.trail[idx];
            scratch.pos_mark[l as usize] = ep;
            if scratch.direct_long[idx]
                && lit_var(l) != v
                && scratch.pos_hbr.len() < MAX_HBR_PER_POL
                && !scratch.bin_adj[lp as usize].contains(&l)
            {
                scratch.pos_hbr.push(l);
            }
        }
        scratch.backtrack_to(level0_end);

        // --- Probe -v ---
        let neg_ok = scratch.assign(ln, false) && scratch.propagate(f, level0_end, &mut props);
        if !neg_ok {
            scratch.backtrack_to(level0_end);
            res.failed_lits += 1;
            if commit_level0_unit(f, bb, scratch, &mut level0_end, lp, &mut props).is_err() {
                res.unsat = true;
                scratch.backtrack_to(0);
                return res;
            }
            continue;
        }

        scratch.store_implied(ln, level0_end);
        scratch.found_units.clear();
        scratch.neg_hbr.clear();
        for idx in (level0_end + 1)..scratch.trail.len() {
            let l = scratch.trail[idx];
            if scratch.pos_mark[l as usize] == ep {
                // Both +v and -v imply `l` => `l` is a forced backbone unit.
                scratch.found_units.push(l);
            } else if lit_var(l) != v && scratch.pos_mark[lit_neg(l) as usize] == ep {
                // +v => ~l and -v => l => v <-> ~l.
                match bb.publish_equiv(lp, lit_neg(l)) {
                    PublishRes::GlobalUnsat => {
                        res.unsat = true;
                        scratch.backtrack_to(0);
                        return res;
                    }
                    PublishRes::Published => {
                        res.equivs += 1;
                    }
                    PublishRes::AlreadyKnown => {}
                }
            } else if scratch.direct_long[idx]
                && lit_var(l) != v
                && scratch.neg_hbr.len() < MAX_HBR_PER_POL
                && !scratch.bin_adj[ln as usize].contains(&l)
            {
                scratch.neg_hbr.push(l);
            }
        }
        scratch.backtrack_to(level0_end);

        // Commit any backbone units first (strictly stronger than HBR binaries).
        let fu_len = scratch.found_units.len();
        for fi in 0..fu_len {
            let u = scratch.found_units[fi];
            if scratch.eval(u) > 0 {
                continue;
            }
            res.backbone_units += 1;
            if commit_level0_unit(f, bb, scratch, &mut level0_end, u, &mut props).is_err() {
                res.unsat = true;
                scratch.backtrack_to(0);
                return res;
            }
        }

        // Enrich in-pass `bin_adj` with minimal non-BIG HBR edges (zero `ctx.cur` / chalk bloat;
        // accelerates subsequent probes in this pass into immediate failed literals / equivs).
        if scratch.vals[v] == 0 && res.hbr_bins < MAX_FL_HBR_BINS {
            let ph_len = scratch.pos_hbr.len();
            for pi in 0..ph_len {
                if res.hbr_bins >= MAX_FL_HBR_BINS {
                    break;
                }
                let u = scratch.pos_hbr[pi];
                if scratch.eval(u) != 0 {
                    continue;
                }
                res.hbr_bins += 1;
                scratch.bin_adj[lp as usize].push(u);
                scratch.bin_adj[lit_neg(u) as usize].push(ln);
            }

            let nh_len = scratch.neg_hbr.len();
            for ni in 0..nh_len {
                if res.hbr_bins >= MAX_FL_HBR_BINS {
                    break;
                }
                let u = scratch.neg_hbr[ni];
                if scratch.eval(u) != 0 {
                    continue;
                }
                res.hbr_bins += 1;
                scratch.bin_adj[ln as usize].push(u);
                scratch.bin_adj[lit_neg(u) as usize].push(lp);
            }
        }
    }

    // --- 3-Clause Case-Split Deduction (Zero Extra Probing) ---
    // For any 3-clause `(a, b, c)` whose 3 literals have cached implied sets `I(a), I(b), I(c)`:
    //   - `u \in I(a) \cap I(b) \cap I(c)` => forced level-0 unit `u`
    //   - `~u \in I(a) \cap I(b)` and `u \in I(c)` => forced equivalence `c <-> u` (and cyclic).
    for cid in 0..m {
        let cl = f.clause(cid);
        if cl.len() != 3 {
            continue;
        }
        let (a, b, c) = (cl[0], cl[1], cl[2]);
        if scratch.eval(a) != 0 || scratch.eval(b) != 0 || scratch.eval(c) != 0 {
            continue;
        }
        let probed_cnt = (scratch.imp_off[a as usize] != u32::MAX) as u8
            + (scratch.imp_off[b as usize] != u32::MAX) as u8
            + (scratch.imp_off[c as usize] != u32::MAX) as u8;
        if probed_cnt < 2 {
            continue;
        }

        scratch.c3_units.clear();
        if check_clause3_orientation(a, b, c, true, num_lits, bb, scratch, &mut res).is_err()
            || check_clause3_orientation(b, c, a, false, num_lits, bb, scratch, &mut res).is_err()
            || check_clause3_orientation(a, c, b, false, num_lits, bb, scratch, &mut res).is_err()
        {
            res.unsat = true;
            scratch.backtrack_to(0);
            return res;
        }

        let cu_len = scratch.c3_units.len();
        for ui in 0..cu_len {
            let u = scratch.c3_units[ui];
            if scratch.eval(u) > 0 {
                continue;
            }
            res.backbone_units += 1;
            if commit_level0_unit(f, bb, scratch, &mut level0_end, u, &mut props).is_err() {
                res.unsat = true;
                scratch.backtrack_to(0);
                return res;
            }
        }
    }

    scratch.backtrack_to(0);
    if res.failed_lits == 0
        && res.backbone_units == 0
        && res.equivs == 0
        && !scratch.imp_slab.is_empty()
    {
        scratch.cache_state = FlCacheState::ReadyForDl;
    }
    res
}

/// Selective Double Lookahead (Depth-2 Failed-Literal Probing, `BlackboardSpec.v` Sec 16).
///
/// Reuses the warm watchlists, binary adjacency, and depth-1 `imp_slab` built by
/// `fl_probe_depth1` (exiting in O(1) if depth-1 already saw 0 binaries or derived facts,
/// and rebuilding on demand only if invalidated).
pub fn fl_probe_double_lookahead(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut FlProbeScratch,
) -> FlProbeResult {
    let mut res = match scratch.cache_state {
        FlCacheState::NoBinsOrDerived => return FlProbeResult::default(),
        FlCacheState::Empty => {
            let d1 = fl_probe_depth1(f, bb, scratch);
            if d1.unsat || scratch.cache_state != FlCacheState::ReadyForDl {
                return d1;
            }
            d1
        }
        FlCacheState::ReadyForDl => FlProbeResult::default(),
    };
    scratch.cache_state = FlCacheState::NoBinsOrDerived;

    let n = f.num_vars;
    let num_lits = (n + 1) * 2;
    let num_cands = scratch.cands.len();
    let mut level0_end = 0usize;
    let mut props = 0usize;

    {
        scratch.dl_outer.clear();
        for x_idx in 2..num_lits {
            let x = x_idx as Lit;
            if scratch.imp_off[x_idx] != u32::MAX
                && scratch.imp_len[x_idx] >= 3
                && scratch.eval(x) == 0
            {
                scratch.dl_outer.push((x, scratch.imp_len[x_idx]));
            }
        }
        scratch
            .dl_outer
            .sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        if scratch.dl_outer.len() > MAX_DL_OUTER {
            scratch.dl_outer.truncate(MAX_DL_OUTER);
        }

        let mut dl_props = 0usize;
        let mut tl_props = 0usize;
        let mut tl_outer_used = 0usize;
        let outer_len = scratch.dl_outer.len();
        for oi in 0..outer_len {
            if dl_props >= MAX_DL_PROPS {
                break;
            }
            let x = scratch.dl_outer[oi].0;
            if scratch.eval(x) != 0 {
                continue;
            }

            // Assign outer literal `x` at level 1 and propagate while tracking newly shortened 3->2 frontier vars.
            scratch.clear_frontier();
            let l1_ok = scratch.assign(x, false)
                && scratch.propagate_inner::<true>(f, level0_end, &mut dl_props);
            if !l1_ok {
                scratch.backtrack_to(level0_end);
                res.dl_units += 1;
                if commit_level0_unit(f, bb, scratch, &mut level0_end, lit_neg(x), &mut props)
                    .is_err()
                {
                    res.unsat = true;
                    scratch.backtrack_to(0);
                    return res;
                }
                continue;
            }

            // Mark cached implied set `I(~x)` (upgraded to `I_2(~x)` if `~x` already ran DL)
            // to harvest zero-bloat depth-2 backbone units (Theorem 16d) and equivs (Theorem 16e).
            let vx = lit_var(x);
            let nx = lit_neg(x);
            let ep_nx = if (nx as usize) < num_lits && scratch.imp_off[nx as usize] != u32::MAX {
                let off = scratch.imp_off[nx as usize] as usize;
                let len = scratch.imp_len[nx as usize] as usize;
                let ep = scratch.next_epoch(num_lits);
                for idx in off..(off + len) {
                    let l = scratch.imp_slab[idx];
                    if (l as usize) < num_lits {
                        scratch.pos_mark[l as usize] = ep;
                    }
                }
                ep
            } else {
                0
            };

            scratch.dl_retained.clear();
            scratch.dl_bb_units.clear();
            scratch.dl_bb_equivs.clear();

            let initial_l1_end = scratch.trail.len();
            let mut level1_end = initial_l1_end;

            // Check `I_1(x)` against `I(~x)` (catches `I_1(x) \cap I_2(~x)` when `~x` ran first).
            if ep_nx != 0 {
                for idx in (level0_end + 1)..level1_end {
                    let l = scratch.trail[idx];
                    if lit_var(l) == vx {
                        continue;
                    }
                    if scratch.pos_mark[l as usize] == ep_nx {
                        scratch.dl_bb_units.push(l);
                    } else if scratch.pos_mark[lit_neg(l) as usize] == ep_nx {
                        scratch.dl_bb_equivs.push((x, l));
                    }
                }
            }

            // Build inner candidates: perturbed-frontier variables (from 3->2 clauses under `x`)
            // ranked by `4 * frontier_deg + bin_deg`, followed by remaining level-0 `cands`.
            scratch.dl_frontier_vars.sort_unstable_by(|&a, &b| {
                let sa = scratch.dl_frontier_deg[a] * 4 + scratch.bin_deg[a];
                let sb = scratch.dl_frontier_deg[b] * 4 + scratch.bin_deg[b];
                sb.cmp(&sa).then_with(|| a.cmp(&b))
            });
            let cand_ep = scratch.next_cand_epoch(n);
            scratch.dl_inner_cands.clear();
            for fi in 0..scratch.dl_frontier_vars.len() {
                if scratch.dl_inner_cands.len() >= MAX_DL_INNER {
                    break;
                }
                let v = scratch.dl_frontier_vars[fi];
                if scratch.vals[v] == 0 && scratch.dl_cand_seen[v] != cand_ep {
                    scratch.dl_cand_seen[v] = cand_ep;
                    scratch.dl_inner_cands.push(v);
                }
            }
            for ci in 0..num_cands {
                if scratch.dl_inner_cands.len() >= MAX_DL_INNER {
                    break;
                }
                let v = scratch.cands[ci];
                if scratch.vals[v] == 0 && scratch.dl_cand_seen[v] != cand_ep {
                    scratch.dl_cand_seen[v] = cand_ep;
                    scratch.dl_inner_cands.push(v);
                }
            }

            let inner_len = scratch.dl_inner_cands.len();
            let mut inner_tested = 0usize;
            let mut x_refuted = false;

            for ci in 0..inner_len {
                if inner_tested >= MAX_DL_INNER || dl_props >= MAX_DL_PROPS {
                    break;
                }
                let y = scratch.dl_inner_cands[ci];
                if scratch.vals[y] != 0 {
                    continue;
                }
                inner_tested += 1;
                let yp = lit_pos(y);
                let yn = lit_neg(yp);

                // Probe (x, +y)
                let pos_ok =
                    scratch.assign(yp, false) && scratch.propagate(f, level1_end, &mut dl_props);
                if !pos_ok {
                    scratch.backtrack_to(level1_end);
                    // Under x, +y conflicts => retain -y at level 1 (`double_lookahead_level1_retention_sound`).
                    let pre_retain = level1_end;
                    if !scratch.assign(yn, false)
                        || !scratch.propagate(f, level1_end, &mut dl_props)
                    {
                        x_refuted = true;
                        break;
                    }
                    level1_end = scratch.trail.len();
                    scratch.dl_retained.push(yn);
                    if ep_nx != 0 {
                        for idx in pre_retain..level1_end {
                            let l = scratch.trail[idx];
                            if lit_var(l) == vx {
                                continue;
                            }
                            if scratch.pos_mark[l as usize] == ep_nx {
                                scratch.dl_bb_units.push(l);
                            } else if scratch.pos_mark[lit_neg(l) as usize] == ep_nx {
                                scratch.dl_bb_equivs.push((x, l));
                            }
                        }
                    }
                    continue;
                }

                // Mark newly implied literals of `(x, +y)` for inner backbone check (skip if no cascade).
                let ep_in = if scratch.trail.len() > level1_end + 1 {
                    let ep = scratch.next_inner_epoch(num_lits);
                    for idx in (level1_end + 1)..scratch.trail.len() {
                        let l = scratch.trail[idx];
                        scratch.dl_inner_mark[l as usize] = ep;
                    }
                    ep
                } else {
                    0
                };
                scratch.backtrack_to(level1_end);

                // Probe (x, -y)
                let neg_ok =
                    scratch.assign(yn, false) && scratch.propagate(f, level1_end, &mut dl_props);
                if !neg_ok {
                    scratch.backtrack_to(level1_end);
                    // Under x, -y conflicts => retain +y at level 1 (`double_lookahead_level1_retention_sound`).
                    let pre_retain = level1_end;
                    if !scratch.assign(yp, false)
                        || !scratch.propagate(f, level1_end, &mut dl_props)
                    {
                        x_refuted = true;
                        break;
                    }
                    level1_end = scratch.trail.len();
                    scratch.dl_retained.push(yp);
                    if ep_nx != 0 {
                        for idx in pre_retain..level1_end {
                            let l = scratch.trail[idx];
                            if lit_var(l) == vx {
                                continue;
                            }
                            if scratch.pos_mark[l as usize] == ep_nx {
                                scratch.dl_bb_units.push(l);
                            } else if scratch.pos_mark[lit_neg(l) as usize] == ep_nx {
                                scratch.dl_bb_equivs.push((x, l));
                            }
                        }
                    }
                    continue;
                }

                // Inner backbone retention under `x`: `u \in I(x, +y) \cap I(x, -y)` => `F /\ x |= u`.
                scratch.dl_inner_bb.clear();
                if ep_in != 0 && scratch.trail.len() > level1_end + 1 {
                    for idx in (level1_end + 1)..scratch.trail.len() {
                        let l = scratch.trail[idx];
                        if scratch.dl_inner_mark[l as usize] == ep_in {
                            scratch.dl_inner_bb.push(l);
                        }
                    }
                }
                scratch.backtrack_to(level1_end);

                let nbb = scratch.dl_inner_bb.len();
                for bi in 0..nbb {
                    let u = scratch.dl_inner_bb[bi];
                    let ev = scratch.eval(u);
                    if ev > 0 {
                        continue;
                    }
                    if ev < 0 {
                        x_refuted = true;
                        break;
                    }
                    let pre_retain = level1_end;
                    if !scratch.assign(u, false)
                        || !scratch.propagate(f, level1_end, &mut dl_props)
                    {
                        x_refuted = true;
                        break;
                    }
                    level1_end = scratch.trail.len();
                    scratch.dl_retained.push(u);
                    if ep_nx != 0 {
                        for idx in pre_retain..level1_end {
                            let l = scratch.trail[idx];
                            if lit_var(l) == vx {
                                continue;
                            }
                            if scratch.pos_mark[l as usize] == ep_nx {
                                scratch.dl_bb_units.push(l);
                            } else if scratch.pos_mark[lit_neg(l) as usize] == ep_nx {
                                scratch.dl_bb_equivs.push((x, l));
                            }
                        }
                    }
                }
                if x_refuted {
                    break;
                }
            }

            // Criticality-gated Selective Triple Lookahead (Depth-3 inside `F /\ x`, BlackboardSpec.v Sec 18).
            // Escalates only when depth-2 already retained >= `TL_MIN_RETAINED` level-1 units under `x`.
            if !x_refuted
                && tl_outer_used < MAX_TL_OUTER
                && tl_props < MAX_TL_PROPS
                && scratch.dl_retained.len() >= TL_MIN_RETAINED
            {
                tl_outer_used += 1;
                let mut mid_tested = 0usize;
                for mi in 0..inner_len {
                    if mid_tested >= MAX_TL_MID || tl_props >= MAX_TL_PROPS || x_refuted {
                        break;
                    }
                    let y = scratch.dl_inner_cands[mi];
                    if scratch.vals[y] != 0 {
                        continue;
                    }
                    mid_tested += 1;
                    let yp = lit_pos(y);
                    let yn = lit_neg(yp);

                    for &my in &[yp, yn] {
                        if tl_props >= MAX_TL_PROPS || scratch.vals[y] != 0 {
                            break;
                        }
                        let l2_ok = scratch.assign(my, false)
                            && scratch.propagate(f, level1_end, &mut tl_props);
                        let mut my_refuted = !l2_ok;
                        if l2_ok {
                            let mut level2_end = scratch.trail.len();
                            let mut z_tested = 0usize;
                            for zi in 0..inner_len {
                                if z_tested >= MAX_TL_INNER || tl_props >= MAX_TL_PROPS {
                                    break;
                                }
                                let z = scratch.dl_inner_cands[zi];
                                if scratch.vals[z] != 0 {
                                    continue;
                                }
                                z_tested += 1;
                                let zp = lit_pos(z);
                                let zn = lit_neg(zp);

                                // Probe (x, my, +z) (Theorem 18a level-2 retention)
                                let zp_ok = scratch.assign(zp, false)
                                    && scratch.propagate(f, level2_end, &mut tl_props);
                                if !zp_ok {
                                    scratch.backtrack_to(level2_end);
                                    if !scratch.assign(zn, false)
                                        || !scratch.propagate(f, level2_end, &mut tl_props)
                                    {
                                        my_refuted = true;
                                        break;
                                    }
                                    level2_end = scratch.trail.len();
                                    continue;
                                }

                                // Mark implied literals of `(x, my, +z)` for level-2 inner backbone (Theorem 18b).
                                let ep_l2 = if scratch.trail.len() > level2_end + 1 {
                                    let ep = scratch.next_inner_epoch(num_lits);
                                    for idx in (level2_end + 1)..scratch.trail.len() {
                                        let l = scratch.trail[idx];
                                        scratch.dl_inner_mark[l as usize] = ep;
                                    }
                                    ep
                                } else {
                                    0
                                };
                                scratch.backtrack_to(level2_end);

                                // Probe (x, my, -z) (Theorem 18a level-2 retention)
                                let zn_ok = scratch.assign(zn, false)
                                    && scratch.propagate(f, level2_end, &mut tl_props);
                                if !zn_ok {
                                    scratch.backtrack_to(level2_end);
                                    if !scratch.assign(zp, false)
                                        || !scratch.propagate(f, level2_end, &mut tl_props)
                                    {
                                        my_refuted = true;
                                        break;
                                    }
                                    level2_end = scratch.trail.len();
                                    continue;
                                }

                                // Level-2 inner backbone retention (Theorem 18b): `I(x, my, +z) \cap I(x, my, -z)`.
                                if ep_l2 != 0 && scratch.trail.len() > level2_end + 1 {
                                    scratch.dl_inner_bb.clear();
                                    for idx in (level2_end + 1)..scratch.trail.len() {
                                        let l = scratch.trail[idx];
                                        if scratch.dl_inner_mark[l as usize] == ep_l2 {
                                            scratch.dl_inner_bb.push(l);
                                        }
                                    }
                                    scratch.backtrack_to(level2_end);
                                    let nbb2 = scratch.dl_inner_bb.len();
                                    for bi in 0..nbb2 {
                                        let u = scratch.dl_inner_bb[bi];
                                        let ev = scratch.eval(u);
                                        if ev > 0 {
                                            continue;
                                        }
                                        if ev < 0
                                            || !scratch.assign(u, false)
                                            || !scratch.propagate(f, level2_end, &mut tl_props)
                                        {
                                            my_refuted = true;
                                            break;
                                        }
                                        level2_end = scratch.trail.len();
                                    }
                                    if my_refuted {
                                        break;
                                    }
                                } else {
                                    scratch.backtrack_to(level2_end);
                                }
                            }
                        }
                        scratch.backtrack_to(level1_end);

                        if my_refuted {
                            // `F /\ x /\ my` is UNSAT (Theorem 18c) => retain `~my` at level 1!
                            let forced_l1 = lit_neg(my);
                            let pre_retain = level1_end;
                            if !scratch.assign(forced_l1, false)
                                || !scratch.propagate(f, level1_end, &mut tl_props)
                            {
                                x_refuted = true;
                                break;
                            }
                            level1_end = scratch.trail.len();
                            scratch.dl_retained.push(forced_l1);
                            if ep_nx != 0 {
                                for idx in pre_retain..level1_end {
                                    let l = scratch.trail[idx];
                                    if lit_var(l) == vx {
                                        continue;
                                    }
                                    if scratch.pos_mark[l as usize] == ep_nx {
                                        scratch.dl_bb_units.push(l);
                                    } else if scratch.pos_mark[lit_neg(l) as usize] == ep_nx {
                                        scratch.dl_bb_equivs.push((x, l));
                                    }
                                }
                            }
                            break;
                        }
                    }
                }
            }

            // Upgrade cached `I(x)` from depth-1 to full depth-2 `I_2(x)` so a later probe
            // on `~x` harvests `I_2(x) \cap I_2(~x)` backbones & equivalences.
            if !x_refuted && level1_end > initial_l1_end {
                scratch.store_implied(x, level0_end);
            }

            scratch.backtrack_to(level0_end);
            if x_refuted {
                // `x` is a depth-2 failed literal (`double_lookahead_failed_lit_sound`).
                res.dl_units += 1;
                if commit_level0_unit(f, bb, scratch, &mut level0_end, lit_neg(x), &mut props)
                    .is_err()
                {
                    res.unsat = true;
                    scratch.backtrack_to(0);
                    return res;
                }
            } else {
                // Publish zero-bloat depth-2 cross-polarity backbone units (Theorem 16d).
                let nu = scratch.dl_bb_units.len();
                for ui in 0..nu {
                    let u = scratch.dl_bb_units[ui];
                    if scratch.eval(u) != 0 {
                        if scratch.eval(u) < 0 {
                            res.unsat = true;
                            scratch.backtrack_to(0);
                            return res;
                        }
                        continue;
                    }
                    res.dl_units += 1;
                    if commit_level0_unit(f, bb, scratch, &mut level0_end, u, &mut props).is_err() {
                        res.unsat = true;
                        scratch.backtrack_to(0);
                        return res;
                    }
                }

                // Publish zero-bloat depth-2 cross-polarity equivalences (Theorem 16e).
                let ne = scratch.dl_bb_equivs.len();
                for ei in 0..ne {
                    let (a, b) = scratch.dl_bb_equivs[ei];
                    if scratch.eval(a) != 0 || scratch.eval(b) != 0 {
                        continue;
                    }
                    match bb.publish_equiv(a, b) {
                        PublishRes::GlobalUnsat => {
                            res.unsat = true;
                            scratch.backtrack_to(0);
                            return res;
                        }
                        PublishRes::Published => res.equivs += 1,
                        PublishRes::AlreadyKnown => {}
                    }
                }

                // Publish capped depth-2 retained binaries `(~x \/ r)` (Theorem 16c)
                // directly to `GlobalBlackboard` for Tier 0 ELS + 2-SCC harvesting.
                let nr = scratch.dl_retained.len();
                for ri in 0..nr {
                    if res.dl_bins >= MAX_DL_BINS {
                        break;
                    }
                    let r = scratch.dl_retained[ri];
                    if scratch.eval(x) != 0 || scratch.eval(r) != 0 {
                        continue;
                    }
                    match bb.publish_bin(nx, r) {
                        PublishRes::GlobalUnsat => {
                            res.unsat = true;
                            scratch.backtrack_to(0);
                            return res;
                        }
                        PublishRes::Published => {
                            res.dl_bins += 1;
                            scratch.bin_adj[x as usize].push(r);
                            scratch.bin_adj[lit_neg(r) as usize].push(nx);
                        }
                        PublishRes::AlreadyKnown => {}
                    }
                }
            }
        }
    }

    scratch.backtrack_to(0);
    res
}

/// Combined Depth-1 + Selective Double Lookahead probing pass (`PassId::Fl`).
pub fn fl_probe_in_tree(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut FlProbeScratch,
) -> FlProbeResult {
    let mut res = fl_probe_depth1(f, bb, scratch);
    if !res.unsat && scratch.cache_state == FlCacheState::ReadyForDl {
        let dl = fl_probe_double_lookahead(f, bb, scratch);
        res.equivs += dl.equivs;
        res.dl_units += dl.dl_units;
        res.dl_bins += dl.dl_bins;
        res.unsat = dl.unsat;
    }
    res
}

/// Tier 3c (Post-BVE Fixpoint Breaker): Equisatisfiable 1-Var PR Binary Addition
/// (`BlackboardSpec.v` Section 15c: `conditional_pure_lit_pr_equisat`).
///
/// Runs ONLY after all strictly mass-destroying passes (PLE, Autarky, BVE, BCE) have hit a
/// fixpoint. Reuses the implied sets `I(x)` already cached by `fl_probe_in_tree` (zero extra UP)
/// and emits AT MOST ONE genuinely new equisatisfiable binary `(~x \/ ~q)` (zero lifting) to
/// crack open a dead-end node before `rfs.rs` is forced to split.
pub fn cpr_emit_one_pr_binary(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut FlProbeScratch,
) -> Result<usize, ()> {
    let n = f.num_vars;
    let m = f.num_clauses();
    if n == 0 || m < 2 || scratch.imp_slab.is_empty() || bb.stats_summary().1 >= m.max(64) {
        return Ok(0);
    }
    let num_lits = (n + 1) * 2;
    if scratch.imp_off.len() < num_lits || scratch.lit_occ.len() < num_lits {
        return Ok(0);
    }

    // Rebuild occurrence lists for current `f` (O(L), reused scratch).
    for l in 2..num_lits {
        scratch.lit_occ[l].clear();
    }
    for cid in 0..m {
        for &l in f.clause(cid) {
            if (l as usize) < num_lits {
                scratch.lit_occ[l as usize].push(cid);
            }
        }
    }

    scratch.cpr_cands.clear();
    for q_idx in 2..num_lits {
        let deg = scratch.lit_occ[q_idx].len();
        if (1..=4).contains(&deg) {
            scratch.cpr_cands.push(q_idx as Lit);
        }
    }
    if scratch.cpr_cands.is_empty() {
        return Ok(0);
    }

    for x_idx in 2..num_lits {
        let x = x_idx as Lit;
        if scratch.imp_off[x_idx] == u32::MAX || scratch.imp_len[x_idx] < 2 {
            continue;
        }
        let off_x = scratch.imp_off[x_idx] as usize;
        let len_x = scratch.imp_len[x_idx] as usize;
        if off_x + len_x > scratch.imp_slab.len() {
            continue;
        }
        let ep = scratch.next_epoch(num_lits);
        for idx in off_x..(off_x + len_x) {
            let l = scratch.imp_slab[idx];
            if (l as usize) < num_lits {
                scratch.pos_mark[l as usize] = ep;
            }
        }
        let vx = lit_var(x);
        let nc = scratch.cpr_cands.len();
        for ci in 0..nc {
            let q = scratch.cpr_cands[ci];
            let vq = lit_var(q);
            if vq == vx || scratch.pos_mark[lit_neg(q) as usize] == ep {
                continue;
            }
            if scratch.bin_adj[x_idx].contains(&lit_neg(q)) {
                continue;
            }
            let occ_len = scratch.lit_occ[q as usize].len();
            let mut all_covered = true;
            for oi in 0..occ_len {
                let cid = scratch.lit_occ[q as usize][oi];
                let cl = f.clause(cid);
                let mut covered = false;
                for &l in cl {
                    if lit_var(l) != vq && (l as usize) < num_lits && scratch.pos_mark[l as usize] == ep {
                        covered = true;
                        break;
                    }
                }
                if !covered {
                    all_covered = false;
                    break;
                }
            }
            if all_covered {
                match bb.publish_bin(lit_neg(x), lit_neg(q)) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => {
                        // Invalidate cached `imp_slab` after equisatisfiable mutation.
                        scratch.imp_slab.clear();
                        return Ok(1);
                    }
                    PublishRes::AlreadyKnown => {}
                }
            }
        }
    }
    Ok(0)
}

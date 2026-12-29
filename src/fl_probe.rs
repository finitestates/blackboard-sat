use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit};
use crate::work::Work;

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
    imp_new_bins: Vec<u32>,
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
    // TL cross-polarity level-2 backbone scratch (`I_2(x, +y) \cap I_2(x, -y)`).
    tl_pos_mark: Vec<u32>,
    tl_pos_ep: u32,
    tl_bb: Vec<Lit>,
    // Reusable O(n + m) flat CSR + iterative Tarjan SCC scratch for residual BIG(F /\ x) & transient bin SCC.
    scc_dyn_head: Vec<u32>,
    scc_dyn_to: Vec<Lit>,
    scc_dyn_next: Vec<u32>,
    scc_dyn_touched: Vec<Lit>,
    scc_index: Vec<u32>,
    scc_low: Vec<u32>,
    scc_comp: Vec<u32>,
    scc_on_stack: Vec<u8>,
    scc_stack: Vec<Lit>,
    scc_dfs: Vec<(Lit, bool, u32)>,
    scc_comp_rep: Vec<Lit>,
    wf_implied_slab: Vec<Lit>,
    captured_sat_model: Option<Vec<u8>>,
    captured_sat_kind: Option<&'static str>,
    cache_state: FlCacheState,
    pub work: Work,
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
            imp_new_bins: vec![0u32; num_lits],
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
            tl_pos_mark: vec![0u32; num_lits],
            tl_pos_ep: 0,
            tl_bb: Vec::with_capacity(16),
            scc_dyn_head: vec![u32::MAX; num_lits],
            scc_dyn_to: Vec::with_capacity(256),
            scc_dyn_next: Vec::with_capacity(256),
            scc_dyn_touched: Vec::with_capacity(128),
            scc_index: vec![0u32; num_lits],
            scc_low: vec![0u32; num_lits],
            scc_comp: vec![u32::MAX; num_lits],
            scc_on_stack: vec![0u8; num_lits],
            scc_stack: Vec::with_capacity(128),
            scc_dfs: Vec::with_capacity(128),
            scc_comp_rep: Vec::with_capacity(128),
            wf_implied_slab: Vec::with_capacity(128),
            captured_sat_model: None,
            captured_sat_kind: None,
            cache_state: FlCacheState::Empty,
            work: Work::default(),
        }
    }

    pub fn clear_cache(&mut self) {
        self.imp_slab.clear();
        self.captured_sat_model = None;
        self.captured_sat_kind = None;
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
            self.imp_new_bins.resize(num_lits, 0);
            self.lit_occ.resize_with(num_lits, Vec::new);
            self.dl_inner_mark.resize(num_lits, 0);
            self.dl_frontier_deg.resize(n + 1, 0);
            self.dl_cand_seen.resize(n + 1, 0);
            self.tl_pos_mark.resize(num_lits, 0);
            self.scc_dyn_head.resize(num_lits, u32::MAX);
            self.scc_index.resize(num_lits, 0);
            self.scc_low.resize(num_lits, 0);
            self.scc_comp.resize(num_lits, u32::MAX);
            self.scc_on_stack.resize(num_lits, 0);
        }
    }

    #[inline]
    fn next_epoch(&mut self, _num_lits: usize) -> u32 {
        if self.ep == u32::MAX {
            self.pos_mark.fill(0);
            self.ep = 0;
        }
        self.ep += 1;
        self.ep
    }

    #[inline]
    fn next_inner_epoch(&mut self, _num_lits: usize) -> u32 {
        if self.dl_inner_ep == u32::MAX {
            self.dl_inner_mark.fill(0);
            self.dl_inner_ep = 0;
        }
        self.dl_inner_ep += 1;
        self.dl_inner_ep
    }

    #[inline]
    fn next_cand_epoch(&mut self, _n: usize) -> u32 {
        if self.dl_cand_ep == u32::MAX {
            self.dl_cand_seen.fill(0);
            self.dl_cand_ep = 0;
        }
        self.dl_cand_ep += 1;
        self.dl_cand_ep
    }

    #[inline]
    fn next_tl_epoch(&mut self, _num_lits: usize) -> u32 {
        if self.tl_pos_ep == u32::MAX {
            self.tl_pos_mark.fill(0);
            self.tl_pos_ep = 0;
        }
        self.tl_pos_ep += 1;
        self.tl_pos_ep
    }

    #[inline]
    fn clear_frontier(&mut self) {
        for &v in &self.dl_frontier_vars {
            self.dl_frontier_deg[v] = 0;
        }
        self.dl_frontier_vars.clear();
    }

    #[inline]
    fn clear_scc_dyn(&mut self) {
        for &l in &self.scc_dyn_touched {
            self.scc_dyn_head[l as usize] = u32::MAX;
        }
        self.scc_dyn_touched.clear();
        self.scc_dyn_to.clear();
        self.scc_dyn_next.clear();
    }

    #[inline]
    fn add_scc_dyn_edge(&mut self, from: Lit, to: Lit) {
        let fi = from as usize;
        if self.scc_dyn_head[fi] == u32::MAX {
            self.scc_dyn_touched.push(from);
        }
        let idx = self.scc_dyn_to.len() as u32;
        self.scc_dyn_to.push(to);
        self.scc_dyn_next.push(self.scc_dyn_head[fi]);
        self.scc_dyn_head[fi] = idx;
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
        self.work.trail_pushes += 1;
        true
    }

    #[inline]
    fn backtrack_to(&mut self, target_len: usize) {
        let popped = self.trail.len().saturating_sub(target_len);
        self.work.trail_pops += popped as u64;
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
        let mut dummy = 0u32;
        self.propagate_inner::<false>(f, qhead_start, props, &mut dummy)
    }

    #[inline]
    fn propagate_count_bins(
        &mut self,
        f: &Formula,
        qhead_start: usize,
        props: &mut usize,
        new_bins: &mut u32,
    ) -> bool {
        self.propagate_inner::<false>(f, qhead_start, props, new_bins)
    }

    fn propagate_inner<const TRACK_FRONTIER: bool>(
        &mut self,
        f: &Formula,
        qhead_start: usize,
        props: &mut usize,
        new_bins: &mut u32,
    ) -> bool {
        let mut qhead = qhead_start;
        let mut bin_e: u64 = 0;
        let mut w_vis: u64 = 0;
        let mut cl_vis: u64 = 0;
        let mut lit_r: u64 = 0;
        while qhead < self.trail.len() {
            let p = self.trail[qhead];
            qhead += 1;
            *props += 1;

            // 1. Direct binary implications `p -> q`.
            let b_len = self.bin_adj[p as usize].len();
            for i in 0..b_len {
                bin_e += 1;
                let q = self.bin_adj[p as usize][i];
                if !self.assign(q, false) {
                    self.work.binary_edges += bin_e;
                    self.work.watch_visits += w_vis;
                    self.work.clause_visits += cl_vis;
                    self.work.literal_reads += lit_r;
                    return false;
                }
            }

            // 2. 2-Watched-Literals propagation on clauses of length >= 3 watching `~p`.
            let falsified = lit_neg(p);
            let fi = falsified as usize;
            let mut i = 0usize;
            while i < self.watches[fi].len() {
                w_vis += 1;
                let (cid, blocker) = self.watches[fi][i];
                if self.eval(blocker) > 0 {
                    i += 1;
                    continue;
                }
                if self.w0[cid] != falsified && self.w1[cid] != falsified {
                    self.watches[fi].swap_remove(i);
                    continue;
                }

                cl_vis += 1;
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
                let mut scanned = 0u64;
                for &r in cl {
                    scanned += 1;
                    if r != other_w && r != falsified && self.eval(r) >= 0 {
                        replacement = r;
                        break;
                    }
                }
                lit_r += scanned;
                if replacement != 0 {
                    if self.w0[cid] == falsified {
                        self.w0[cid] = replacement;
                    } else {
                        self.w1[cid] = replacement;
                    }
                    self.watches[fi].swap_remove(i);
                    self.watches[replacement as usize].push((cid, other_w));
                    if cl.len() == 3 {
                        *new_bins = new_bins.saturating_add(1);
                        if TRACK_FRONTIER {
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
                    }
                } else {
                    i += 1;
                    if !self.assign(other_w, true) {
                        self.work.binary_edges += bin_e;
                        self.work.watch_visits += w_vis;
                        self.work.clause_visits += cl_vis;
                        self.work.literal_reads += lit_r;
                        return false;
                    }
                }
            }
        }
        self.work.binary_edges += bin_e;
        self.work.watch_visits += w_vis;
        self.work.clause_visits += cl_vis;
        self.work.literal_reads += lit_r;
        true
    }

    /// Runs iterative Tarjan 2-SAT SCC on active static `bin_adj` (when `use_static`) plus dynamic
    /// edges (`scc_dyn_*`, when `use_dyn`) over unassigned literals. Returns `false` iff a 2-SAT
    /// contradiction (`comp[+v] == comp[-v]`) is found.
    fn run_tarjan_scc(&mut self, n: usize, use_dyn: bool) -> bool {
        self.run_tarjan_scc_cfg(n, true, use_dyn)
    }

    fn run_tarjan_scc_cfg(&mut self, n: usize, use_static: bool, use_dyn: bool) -> bool {
        let num_lits = (n + 1) * 2;
        self.scc_index[2..num_lits].fill(0);
        self.scc_on_stack[2..num_lits].fill(0);
        self.scc_comp[2..num_lits].fill(u32::MAX);
        self.scc_stack.clear();
        self.scc_dfs.clear();

        let mut timer = 0u32;
        let mut comp_cnt = 0u32;
        let mut scc_e: u64 = 0;

        for start_l in 2..num_lits {
            let start = start_l as Lit;
            if self.eval(start) != 0 || self.scc_index[start_l] != 0 {
                continue;
            }
            if (!use_static || self.bin_adj[start_l].is_empty())
                && (!use_dyn || self.scc_dyn_head[start_l] == u32::MAX)
            {
                continue;
            }

            timer += 1;
            self.scc_index[start_l] = timer;
            self.scc_low[start_l] = timer;
            self.scc_on_stack[start_l] = 1;
            self.scc_stack.push(start);
            self.scc_dfs.push((start, !use_static, if use_static { 0 } else { self.scc_dyn_head[start_l] }));

            while let Some((u, in_dyn, cursor)) = self.scc_dfs.pop() {
                let ui = u as usize;
                let next_w = if !in_dyn {
                    let slen = self.bin_adj[ui].len() as u32;
                    if cursor < slen {
                        self.scc_dfs.push((u, false, cursor + 1));
                        Some(self.bin_adj[ui][cursor as usize])
                    } else if use_dyn && self.scc_dyn_head[ui] != u32::MAX {
                        let head = self.scc_dyn_head[ui];
                        self.scc_dfs.push((u, true, self.scc_dyn_next[head as usize]));
                        Some(self.scc_dyn_to[head as usize])
                    } else {
                        None
                    }
                } else if cursor != u32::MAX {
                    self.scc_dfs.push((u, true, self.scc_dyn_next[cursor as usize]));
                    Some(self.scc_dyn_to[cursor as usize])
                } else {
                    None
                };

                if let Some(w) = next_w {
                    scc_e += 1;
                    if self.eval(w) != 0 {
                        continue;
                    }
                    let wi = w as usize;
                    if self.scc_index[wi] == 0 {
                        timer += 1;
                        self.scc_index[wi] = timer;
                        self.scc_low[wi] = timer;
                        self.scc_on_stack[wi] = 1;
                        self.scc_stack.push(w);
                        self.scc_dfs.push((
                            w,
                            !use_static,
                            if use_static { 0 } else { self.scc_dyn_head[wi] },
                        ));
                    } else if self.scc_on_stack[wi] != 0 && self.scc_index[wi] < self.scc_low[ui] {
                        self.scc_low[ui] = self.scc_index[wi];
                    }
                } else {
                    if let Some(&(parent, _, _)) = self.scc_dfs.last() {
                        let pi = parent as usize;
                        if self.scc_low[ui] < self.scc_low[pi] {
                            self.scc_low[pi] = self.scc_low[ui];
                        }
                    }
                    if self.scc_low[ui] == self.scc_index[ui] {
                        loop {
                            let w = self.scc_stack.pop().unwrap();
                            let wi = w as usize;
                            self.scc_on_stack[wi] = 0;
                            self.scc_comp[wi] = comp_cnt;
                            if w == u {
                                break;
                            }
                        }
                        comp_cnt += 1;
                    }
                }
            }
        }

        self.work.scc_vertices += timer as u64;
        self.work.scc_edges += scc_e;
        for v in 1..=n {
            if self.vals[v] != 0 {
                continue;
            }
            let cp = self.scc_comp[lit_pos(v) as usize];
            if cp != u32::MAX && cp == self.scc_comp[lit_neg(lit_pos(v)) as usize] {
                return false;
            }
        }
        true
    }

    /// Runs Tarjan 2-SAT SCC on the level-0 enriched `bin_adj` (original binaries + transient
    /// HBR + transient 3-clause two-of-three binaries) to harvest zero-bloat equivalences or UNSAT.
    fn run_transient_bin_scc(
        &mut self,
        n: usize,
        bb: &GlobalBlackboard,
        res: &mut FlProbeResult,
    ) -> Result<(), ()> {
        if !self.run_tarjan_scc(n, false) {
            return Err(());
        }
        let num_lits = (n + 1) * 2;
        self.scc_comp_rep.clear();
        for l_usize in 2..num_lits {
            let l = l_usize as Lit;
            if self.eval(l) != 0 {
                continue;
            }
            let c = self.scc_comp[l_usize];
            if c == u32::MAX {
                continue;
            }
            let ci = c as usize;
            if self.scc_comp_rep.len() <= ci {
                self.scc_comp_rep.resize(ci + 1, 0);
            }
            let rep = self.scc_comp_rep[ci];
            if rep == 0 {
                self.scc_comp_rep[ci] = l;
            } else if lit_var(rep) != lit_var(l) {
                match bb.publish_equiv(rep, l) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => res.equivs += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
        }
        Ok(())
    }

    /// Exact residual 2-SAT percolation check (`BIG(F[trail])`) under the current partial assignment:
    /// collects ALL clauses of length >= 3 shortened to exactly 2 unassigned literals (including
    /// unwatched literals!) into `scc_dyn_*`, optionally updates `dl_frontier_deg` with exact
    /// residual 2-clause degrees, and runs iterative Tarjan 2-SAT SCC.
    ///
    /// Returns `false` iff the residual 2-SAT projection is UNSAT (refuting the active assumption).
    fn run_residual_2sat_scc(&mut self, f: &Formula, update_frontier: bool) -> bool {
        self.run_residual_2sat_scc_counted(f, update_frontier).0
    }

    fn try_capture_total_trail(&mut self, f: &Formula) -> bool {
        if f.num_vars < 16 {
            return false;
        }
        if self.captured_sat_model.is_some() {
            return true;
        }
        let n = f.num_vars;
        let mut model = vec![0u8; n + 1];
        for v in 1..=n {
            model[v] = if self.vals[v] > 0 { 1 } else { 0 };
        }
        if f.verify_model(&model) {
            self.captured_sat_model = Some(model);
            self.captured_sat_kind = Some("t3_fl_trail_sat");
            return true;
        }
        false
    }

    fn try_capture_from_scc(
        &mut self,
        f: &Formula,
        invert_unassigned: bool,
        kind: &'static str,
    ) -> bool {
        if f.num_vars < 16 {
            return false;
        }
        if self.captured_sat_model.is_some() {
            return true;
        }
        let n = f.num_vars;
        let mut model = vec![0u8; n + 1];
        for v in 1..=n {
            if self.vals[v] != 0 {
                model[v] = if self.vals[v] > 0 { 1 } else { 0 };
            } else {
                let lp = lit_pos(v);
                let ln = lit_neg(lp);
                let cp = self.scc_comp[lp as usize];
                let cn = self.scc_comp[ln as usize];
                let pos_true = cp < cn;
                model[v] = if invert_unassigned {
                    if pos_true { 0 } else { 1 }
                } else if pos_true {
                    1
                } else {
                    0
                };
            }
        }
        if f.verify_model(&model) {
            self.captured_sat_model = Some(model);
            self.captured_sat_kind = Some(kind);
            return true;
        }
        false
    }

    /// Tests whether the unit-free residual formula `F[trail]` (all active clauses length 2..=3)
    /// is Renamable-Horn via Lewis/Aspvall 2-SAT renaming `R(F[trail])`:
    /// every active clause `C` adds `(~l_i \/ ~l_j)` for all `i < j`. If `R(F[trail])` has a 2-SAT
    /// model `rho`, then every active clause has at most one literal true under `rho`, hence at
    /// least one literal true under `~rho` — immediately certifying global `SAT` in `O(n + m)`.
    fn try_capture_renamable_horn(&mut self, f: &Formula) -> bool {
        if f.num_vars < 16 {
            return false;
        }
        if self.captured_sat_model.is_some() {
            return true;
        }
        let n = f.num_vars;
        let m = f.num_clauses();
        self.clear_scc_dyn();

        for cid in 0..m {
            let cl = f.clause(cid);
            let mut u = [0u32; 3];
            let mut unass = 0usize;
            let mut sat = false;
            for &l in cl {
                let ev = self.eval(l);
                if ev > 0 {
                    sat = true;
                    break;
                } else if ev == 0 {
                    if unass >= 3 {
                        return false;
                    }
                    u[unass] = l;
                    unass += 1;
                }
            }
            if sat {
                continue;
            }
            if unass < 2 {
                return false;
            }
            if unass == 2 {
                let (a, b) = (u[0], u[1]);
                self.add_scc_dyn_edge(a, lit_neg(b));
                self.add_scc_dyn_edge(b, lit_neg(a));
            } else {
                let (a, b, c) = (u[0], u[1], u[2]);
                self.add_scc_dyn_edge(a, lit_neg(b));
                self.add_scc_dyn_edge(b, lit_neg(a));
                self.add_scc_dyn_edge(a, lit_neg(c));
                self.add_scc_dyn_edge(c, lit_neg(a));
                self.add_scc_dyn_edge(b, lit_neg(c));
                self.add_scc_dyn_edge(c, lit_neg(b));
            }
        }

        if self.run_tarjan_scc_cfg(n, false, true) {
            return self.try_capture_from_scc(f, true, "t3_fl_renhorn_capture");
        }
        false
    }

    fn run_residual_2sat_scc_counted(&mut self, f: &Formula, update_frontier: bool) -> (bool, usize) {
        let n = f.num_vars;
        let m = f.num_clauses();
        self.clear_scc_dyn();
        if update_frontier {
            self.clear_frontier();
        }

        let mut new_bin_edges = 0usize;
        let mut rem_3plus = 0usize;
        let mut rem_3_only = 0usize;
        let mut rem_4plus = 0usize;
        let mut has_unit = false;
        for cid in 0..m {
            let cl = f.clause(cid);
            if cl.len() < 3 {
                continue;
            }
            let mut u0 = 0u32;
            let mut u1 = 0u32;
            let mut unass = 0usize;
            let mut sat = false;
            for &l in cl {
                let ev = self.eval(l);
                if ev > 0 {
                    sat = true;
                    break;
                } else if ev == 0 {
                    if unass == 0 {
                        u0 = l;
                    } else if unass == 1 {
                        u1 = l;
                    }
                    unass += 1;
                    if unass >= 4 {
                        break;
                    }
                }
            }
            if sat {
                continue;
            }
            if unass == 0 {
                return (false, new_bin_edges);
            }
            if unass == 1 {
                has_unit = true;
                continue;
            }
            if unass == 2 {
                self.add_scc_dyn_edge(lit_neg(u0), u1);
                self.add_scc_dyn_edge(lit_neg(u1), u0);
                new_bin_edges += 1;
                if update_frontier {
                    let v0 = lit_var(u0);
                    let v1 = lit_var(u1);
                    if self.dl_frontier_deg[v0] == 0 {
                        self.dl_frontier_vars.push(v0);
                    }
                    self.dl_frontier_deg[v0] = self.dl_frontier_deg[v0].saturating_add(1);
                    if self.dl_frontier_deg[v1] == 0 {
                        self.dl_frontier_vars.push(v1);
                    }
                    self.dl_frontier_deg[v1] = self.dl_frontier_deg[v1].saturating_add(1);
                }
            } else if unass == 3 {
                rem_3plus += 1;
                rem_3_only += 1;
            } else {
                rem_3plus += 1;
                rem_4plus += 1;
            }
        }

        // Tier A: Pure residual 2-SAT capture (`rem_3plus == 0`) — zero extra clause scan!
        if !has_unit && rem_3plus == 0 {
            if !self.run_tarjan_scc_cfg(n, true, true) {
                return (false, new_bin_edges);
            }
            self.try_capture_from_scc(f, false, "t3_fl_2sat_capture");
            return (true, new_bin_edges);
        }

        if new_bin_edges > 0 && !self.run_tarjan_scc_cfg(n, true, true) {
            return (false, new_bin_edges);
        }

        // Tier B: Residual Renamable-Horn capture when surviving 3-clauses are sparse enough
        // for the Lewis/Aspvall renaming graph `R(F[trail])` to be near/below 2-SAT threshold.
        let rem_vars = n.saturating_sub(self.trail.len());
        if !has_unit
            && rem_4plus == 0
            && rem_3_only > 0
            && rem_3_only <= 256
            && m <= 4096
            && rem_3_only * 3 <= rem_vars * 2
        {
            self.try_capture_renamable_horn(f);
        }

        (true, new_bin_edges)
    }

    /// Runs residual 2-SAT SCC and writes up to `limit` top unassigned variables sitting on the
    /// newly shortened `3 -> 2` binary percolation wavefront into `out`. Returns `None` iff UNSAT by SCC.
    fn extract_wavefront_and_scc_into(
        &mut self,
        f: &Formula,
        out: &mut [usize; 6],
        limit: usize,
    ) -> Option<(usize, usize, usize)> {
        let (sat, wf_bins) = self.run_residual_2sat_scc_counted(f, true);
        if !sat {
            return None;
        }
        let wf_vars = self.dl_frontier_vars.len();
        let cap = limit.min(out.len()).min(wf_vars);
        // Partial selection of top `cap` variables avoids full O(wf_vars log wf_vars) sort.
        let mut count = 0usize;
        let mut scores = [0u32; 6];
        for &v in &self.dl_frontier_vars {
            if self.vals[v] != 0 {
                continue;
            }
            let sc = self.dl_frontier_deg[v] * 4 + self.bin_deg[v];
            if count < cap {
                let mut pos = count;
                while pos > 0 && (sc > scores[pos - 1] || (sc == scores[pos - 1] && v < out[pos - 1])) {
                    scores[pos] = scores[pos - 1];
                    out[pos] = out[pos - 1];
                    pos -= 1;
                }
                scores[pos] = sc;
                out[pos] = v;
                count += 1;
            } else if cap > 0 && (sc > scores[cap - 1] || (sc == scores[cap - 1] && v < out[cap - 1])) {
                let mut pos = cap - 1;
                while pos > 0 && (sc > scores[pos - 1] || (sc == scores[pos - 1] && v < out[pos - 1])) {
                    scores[pos] = scores[pos - 1];
                    out[pos] = out[pos - 1];
                    pos -= 1;
                }
                scores[pos] = sc;
                out[pos] = v;
            }
        }
        Some((count, wf_bins, wf_vars))
    }

    /// Rebuilds `dl_inner_cands` ranked by `4 * dl_frontier_deg + bin_deg`, falling back to `cands`.
    fn rebuild_inner_cands(&mut self, n: usize) {
        self.dl_frontier_vars.sort_unstable_by(|&a, &b| {
            let sa = self.dl_frontier_deg[a] * 4 + self.bin_deg[a];
            let sb = self.dl_frontier_deg[b] * 4 + self.bin_deg[b];
            sb.cmp(&sa).then_with(|| a.cmp(&b))
        });
        let cand_ep = self.next_cand_epoch(n);
        self.dl_inner_cands.clear();
        for fi in 0..self.dl_frontier_vars.len() {
            if self.dl_inner_cands.len() >= MAX_DL_INNER {
                break;
            }
            let v = self.dl_frontier_vars[fi];
            if self.vals[v] == 0 && self.dl_cand_seen[v] != cand_ep {
                self.dl_cand_seen[v] = cand_ep;
                self.dl_inner_cands.push(v);
            }
        }
        let num_cands = self.cands.len();
        for ci in 0..num_cands {
            if self.dl_inner_cands.len() >= MAX_DL_INNER {
                break;
            }
            let v = self.cands[ci];
            if self.vals[v] == 0 && self.dl_cand_seen[v] != cand_ep {
                self.dl_cand_seen[v] = cand_ep;
                self.dl_inner_cands.push(v);
            }
        }
    }
}

#[derive(Default)]
pub struct FlProbeResult {
    /// Depth-one candidates actually entered and signed probes attempted.
    pub cands_probed: usize,
    pub polarities_probed: usize,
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
    pub sat_model: Option<Vec<u8>>,
    pub sat_kind: Option<&'static str>,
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
    fl_probe_depth1_with_cands(f, bb, scratch, None, MAX_FL_PROPS)
}

/// Depth-1 failed-literal probing with an optional caller-supplied candidate list
/// (preserving caller priority order, filtered to active variables with binary degree > 0)
/// and explicit propagation budget.
pub fn fl_probe_depth1_with_cands(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut FlProbeScratch,
    explicit_cands: Option<&[usize]>,
    max_props: usize,
) -> FlProbeResult {
    scratch.cache_state = FlCacheState::NoBinsOrDerived;
    scratch.captured_sat_model = None;
    scratch.captured_sat_kind = None;
    let n = f.num_vars;
    let m = f.num_clauses();
    let mut res = FlProbeResult::default();
    scratch.work.word_ops += 1;
    if n == 0 || m < 2 {
        return res;
    }

    scratch.ensure_vars(n);
    scratch.bin_deg[..=n].fill(0);
    scratch.work.bytes_copied += 4 * (n + 1) as u64;

    // Fast O(m) scan: only build watchlists if binary clauses exist.
    let mut bin_count = 0usize;
    for cid in 0..m {
        scratch.work.clause_visits += 1;
        let cl = f.clause(cid);
        scratch.work.word_ops += 1;
        if cl.len() == 2 {
            scratch.work.literal_reads += 2;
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

    // Collect and rank variables by binary degree descending (or use explicit caller candidates).
    scratch.cands.clear();
    if let Some(cands) = explicit_cands {
        for &v in cands {
            scratch.work.word_ops += 2;
            if v >= 1 && v <= n && scratch.bin_deg[v] > 0 && !scratch.cands.contains(&v) {
                scratch.cands.push(v);
            }
        }
        if scratch.cands.is_empty() {
            return res;
        }
    } else {
        for v in 1..=n {
            scratch.work.word_ops += 1;
            if scratch.bin_deg[v] > 0 {
                scratch.cands.push(v);
            }
        }
        if scratch.cands.is_empty() {
            return res;
        }
        scratch.work.sort_work(scratch.cands.len(), 8);
        scratch.cands.sort_unstable_by(|&a, &b| {
            scratch.bin_deg[b]
                .cmp(&scratch.bin_deg[a])
                .then_with(|| a.cmp(&b))
        });
        if scratch.cands.len() > MAX_FL_CANDS {
            scratch.cands.truncate(MAX_FL_CANDS);
        }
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
    scratch.imp_new_bins[..num_lits].fill(0);
    scratch.work.bytes_copied += (8 * m + 12 * num_lits + n + 1) as u64;

    for cid in 0..m {
        scratch.work.clause_visits += 1;
        let cl = f.clause(cid);
        if cl.len() == 2 {
            scratch.work.literal_reads += 2;
            scratch.work.bytes_copied += 8;
            let a = cl[0];
            let b = cl[1];
            scratch.bin_adj[lit_neg(a) as usize].push(b);
            scratch.bin_adj[lit_neg(b) as usize].push(a);
        } else if cl.len() >= 3 {
            scratch.work.literal_reads += 2;
            scratch.work.bytes_copied += 32;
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
        if props >= max_props {
            break;
        }
        let v = scratch.cands[ci];
        if scratch.vals[v] != 0 {
            continue;
        }

        let lp = lit_pos(v);
        let ln = lit_neg(lp);

        // Count after budget and level-zero skips, before any early exit.
        res.cands_probed += 1;
        res.polarities_probed += 1;
        // --- Probe +v ---
        let mut pos_new_bins = 0u32;
        let pos_ok = scratch.assign(lp, false)
            && scratch.propagate_count_bins(f, level0_end, &mut props, &mut pos_new_bins);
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
        if scratch.trail.len() == n && scratch.try_capture_total_trail(f) {
            res.sat_model = scratch.captured_sat_model.take();
            res.sat_kind = scratch.captured_sat_kind.take();
            scratch.backtrack_to(0);
            return res;
        }

        scratch.store_implied(lp, level0_end);
        scratch.imp_new_bins[lp as usize] = pos_new_bins;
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

        res.polarities_probed += 1;
        // --- Probe -v ---
        let mut neg_new_bins = 0u32;
        let neg_ok = scratch.assign(ln, false)
            && scratch.propagate_count_bins(f, level0_end, &mut props, &mut neg_new_bins);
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
        if scratch.trail.len() == n && scratch.try_capture_total_trail(f) {
            res.sat_model = scratch.captured_sat_model.take();
            res.sat_kind = scratch.captured_sat_kind.take();
            scratch.backtrack_to(0);
            return res;
        }

        scratch.store_implied(ln, level0_end);
        scratch.imp_new_bins[ln as usize] = neg_new_bins;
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

    // Harvest any UNSAT or zero-bloat equivalences formed by transient HBR + C3 binary edges.
    if res.hbr_bins + res.c3_bins > 0
        && scratch.run_transient_bin_scc(n, bb, &mut res).is_err()
    {
        res.unsat = true;
        scratch.backtrack_to(0);
        return res;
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

/// Supercriticality-Gated Wavefront Dilemma (Depths 4..=6, `BlackboardSpec.v` Sections 20, 22–24):
///
/// 1. Runs exact residual 2-SAT SCC (`BIG(F[trail])`, Section 22c `big_bicycle_unsat`) and selects
///    the top `B` unassigned variables on the newly awakened `3 -> 2` binary percolation wavefront
///    into a stack array.
/// 2. Applies the empirical supercritical percolation staircase on the new-wavefront ratio
///    `r = wf_bins / wf_vars ~= c / (1 - exp(-2*c))` (where `c = wf_bins / rem_vars`):
///    - Depth 4 (`B = 6`): `r >= 0.75` (`wf_bins * 4 >= wf_vars * 3`)
///    - Depth 5 (`B = 3`): `r >= 0.85` (`wf_bins * 20 >= wf_vars * 17`)
///    - Depth 6 (`B = 2`): `r >= 0.95` (`wf_bins * 20 >= wf_vars * 19`)
///    (Worst-case recursive call envelope `max_dive_calls staircase_width 2 = 85`, Section 24b.)
/// 3. Probes `+w` and `-w` via UP (recursively escalating on hot cascades `delta >= 4`),
///    retaining forced literals from failed branches or cross-polarity intersections
///    (`I(base, +w) \cap I(base, -w)`) using the LIFO `wf_implied_slab` with zero heap churn.
///
/// Unconditionally sound and resource-bounded by `BlackboardSpec.v` Theorems 20a–20e & 24a–24g
/// (`BoundedDilemmaRefutes`, `bounded_dilemma_sound`, `SupercriticalCollapseRegion`) regardless
/// of gating predicate. Returns `true` iff `F /\ base` is refuted.
fn wavefront_dilemma_dive(
    f: &Formula,
    scratch: &mut FlProbeScratch,
    cur_depth: u8,
    props: &mut usize,
    props_cap: usize,
) -> bool {
    const MAX_WAVEFRONT_DEPTH: u8 = 6;
    let n = f.num_vars;
    let scc_cost = f.num_clauses() / 4 + 1;
    let mut base_end = scratch.trail.len();
    let width = match cur_depth {
        4 => 6,
        5 => 3,
        _ => 2,
    };

    let mut cands = [0usize; 6];
    *props = props.saturating_add(scc_cost);
    let Some((cand_len, wf_bins, wf_vars)) =
        scratch.extract_wavefront_and_scc_into(f, &mut cands, width)
    else {
        return true;
    };
    if scratch.captured_sat_model.is_some() {
        return false;
    }
    if cand_len == 0 || wf_vars == 0 {
        return false;
    }

    // Supercritical percolation staircase (`wf_bins / wf_vars`):
    //   d=4: >= 0.75 (3/4),  d=5: >= 0.85 (17/20),  d=6: >= 0.95 (19/20)
    let supercritical = match cur_depth {
        4 => wf_bins * 4 >= wf_vars * 3,
        5 => wf_bins * 20 >= wf_vars * 17,
        _ => wf_bins * 20 >= wf_vars * 19,
    };
    if !supercritical {
        return false;
    }

    let mut local_rets = 0usize;
    let mut dirty_scc = false;

    for ci in 0..cand_len {
        if *props >= props_cap || scratch.captured_sat_model.is_some() {
            break;
        }
        let w = cands[ci];
        if scratch.vals[w] != 0 {
            continue;
        }
        let wp = lit_pos(w);
        let wn = lit_neg(wp);

        // Probe `(base, +w)`
        let mut pos_refuted = !(scratch.assign(wp, false) && scratch.propagate(f, base_end, props));
        if !pos_refuted {
            if scratch.trail.len() == n && scratch.try_capture_total_trail(f) {
                return false;
            }
            if cur_depth < MAX_WAVEFRONT_DEPTH && *props < props_cap {
                if scratch.trail.len().saturating_sub(base_end) >= 4 {
                    pos_refuted =
                        wavefront_dilemma_dive(f, scratch, cur_depth + 1, props, props_cap);
                    if scratch.captured_sat_model.is_some() {
                        return false;
                    }
                }
            } else if cur_depth == MAX_WAVEFRONT_DEPTH
                && *props < props_cap
                && scratch.trail.len() * 3 >= n * 2
            {
                *props = props.saturating_add(scc_cost);
                if !scratch.run_residual_2sat_scc(f, false) {
                    pos_refuted = true;
                } else if scratch.captured_sat_model.is_some() {
                    return false;
                }
            }
        }
        if pos_refuted {
            scratch.backtrack_to(base_end);
            let pre = base_end;
            if !scratch.assign(wn, false) || !scratch.propagate(f, base_end, props) {
                return true;
            }
            if scratch.trail.len() == n && scratch.try_capture_total_trail(f) {
                return false;
            }
            base_end = scratch.trail.len();
            local_rets += 1;
            if base_end.saturating_sub(pre) >= 3 {
                *props = props.saturating_add(scc_cost);
                if !scratch.run_residual_2sat_scc(f, false) {
                    return true;
                }
                if scratch.captured_sat_model.is_some() {
                    return false;
                }
                dirty_scc = false;
            } else {
                dirty_scc = true;
            }
            continue;
        }

        // Save `I(base, +w)` onto reusable LIFO slab (zero heap allocation).
        let slab_mark = scratch.wf_implied_slab.len();
        if scratch.trail.len() > base_end + 1 {
            scratch
                .wf_implied_slab
                .extend_from_slice(&scratch.trail[(base_end + 1)..]);
        }
        let pos_end = scratch.wf_implied_slab.len();
        scratch.backtrack_to(base_end);

        // Probe `(base, -w)`
        let mut neg_refuted = !(scratch.assign(wn, false) && scratch.propagate(f, base_end, props));
        if !neg_refuted {
            if scratch.trail.len() == n && scratch.try_capture_total_trail(f) {
                scratch.wf_implied_slab.truncate(slab_mark);
                return false;
            }
            if cur_depth < MAX_WAVEFRONT_DEPTH && *props < props_cap {
                if scratch.trail.len().saturating_sub(base_end) >= 4 {
                    neg_refuted =
                        wavefront_dilemma_dive(f, scratch, cur_depth + 1, props, props_cap);
                    if scratch.captured_sat_model.is_some() {
                        scratch.wf_implied_slab.truncate(slab_mark);
                        return false;
                    }
                }
            } else if cur_depth == MAX_WAVEFRONT_DEPTH
                && *props < props_cap
                && scratch.trail.len() * 3 >= n * 2
            {
                *props = props.saturating_add(scc_cost);
                if !scratch.run_residual_2sat_scc(f, false) {
                    neg_refuted = true;
                } else if scratch.captured_sat_model.is_some() {
                    scratch.wf_implied_slab.truncate(slab_mark);
                    return false;
                }
            }
        }
        if neg_refuted {
            scratch.wf_implied_slab.truncate(slab_mark);
            scratch.backtrack_to(base_end);
            let pre = base_end;
            if !scratch.assign(wp, false) || !scratch.propagate(f, base_end, props) {
                return true;
            }
            if scratch.trail.len() == n && scratch.try_capture_total_trail(f) {
                return false;
            }
            base_end = scratch.trail.len();
            local_rets += 1;
            if base_end.saturating_sub(pre) >= 3 {
                *props = props.saturating_add(scc_cost);
                if !scratch.run_residual_2sat_scc(f, false) {
                    return true;
                }
                if scratch.captured_sat_model.is_some() {
                    return false;
                }
                dirty_scc = false;
            } else {
                dirty_scc = true;
            }
            continue;
        }

        // In-place Dilemma intersection `I(base, +w) \cap I(base, -w)` on `wf_implied_slab[slab_mark..pos_end]`.
        let mut common_end = slab_mark;
        if pos_end > slab_mark && scratch.trail.len() > base_end + 1 {
            for idx in slab_mark..pos_end {
                let u = scratch.wf_implied_slab[idx];
                if scratch.eval(u) > 0 {
                    scratch.wf_implied_slab[common_end] = u;
                    common_end += 1;
                }
            }
        }
        scratch.backtrack_to(base_end);

        if common_end > slab_mark {
            let pre = base_end;
            let mut retained_any = false;
            for idx in slab_mark..common_end {
                let u = scratch.wf_implied_slab[idx];
                let ev = scratch.eval(u);
                if ev > 0 {
                    continue;
                }
                if ev < 0 || !scratch.assign(u, false) || !scratch.propagate(f, base_end, props) {
                    scratch.wf_implied_slab.truncate(slab_mark);
                    return true;
                }
                base_end = scratch.trail.len();
                retained_any = true;
                local_rets += 1;
            }
            if retained_any {
                if base_end == n && scratch.try_capture_total_trail(f) {
                    scratch.wf_implied_slab.truncate(slab_mark);
                    return false;
                }
                if base_end.saturating_sub(pre) >= 3 {
                    *props = props.saturating_add(scc_cost);
                    if !scratch.run_residual_2sat_scc(f, false) {
                        scratch.wf_implied_slab.truncate(slab_mark);
                        return true;
                    }
                    if scratch.captured_sat_model.is_some() {
                        scratch.wf_implied_slab.truncate(slab_mark);
                        return false;
                    }
                    dirty_scc = false;
                } else {
                    dirty_scc = true;
                }
            }
        }
        scratch.wf_implied_slab.truncate(slab_mark);
    }

    if local_rets > 0 && dirty_scc && scratch.captured_sat_model.is_none() {
        *props = props.saturating_add(scc_cost);
        if !scratch.run_residual_2sat_scc(f, false) {
            return true;
        }
    }

    false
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
        FlCacheState::NoBinsOrDerived => {
            scratch.work.word_ops += 1;
            return FlProbeResult::default();
        }
        FlCacheState::Empty => {
            let d1 = fl_probe_depth1(f, bb, scratch);
            if d1.unsat || d1.sat_model.is_some() || scratch.cache_state != FlCacheState::ReadyForDl {
                return d1;
            }
            d1
        }
        FlCacheState::ReadyForDl => {
            scratch.work.word_ops += 1;
            FlProbeResult::default()
        }
    };
    scratch.cache_state = FlCacheState::NoBinsOrDerived;
    scratch.captured_sat_model = None;
    scratch.captured_sat_kind = None;

    let n = f.num_vars;
    let num_lits = (n + 1) * 2;
    let mut level0_end = 0usize;
    let mut props = 0usize;

    {
        scratch.dl_outer.clear();
        scratch.work.word_ops += num_lits.saturating_sub(2) as u64;
        for x_idx in 2..num_lits {
            let x = x_idx as Lit;
            if scratch.imp_off[x_idx] != u32::MAX
                && scratch.imp_len[x_idx] >= 3
                && scratch.eval(x) == 0
            {
                let score = scratch.imp_len[x_idx]
                    .saturating_mul(16)
                    .saturating_add(scratch.imp_new_bins[x_idx]);
                scratch.dl_outer.push((x, score));
            }
        }
        scratch.work.sort_work(scratch.dl_outer.len(), 8);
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
            let mut l1_new_bins = 0u32;
            let l1_ok = scratch.assign(x, false)
                && scratch.propagate_inner::<true>(f, level0_end, &mut dl_props, &mut l1_new_bins)
                && (scratch.trail.len().saturating_sub(level0_end) < 16
                    || scratch.run_residual_2sat_scc(f, true));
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
            if scratch.captured_sat_model.is_some()
                || (scratch.trail.len() == n && scratch.try_capture_total_trail(f))
            {
                res.sat_model = scratch.captured_sat_model.take();
                res.sat_kind = scratch.captured_sat_kind.take();
                scratch.backtrack_to(0);
                return res;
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

            // Build inner candidates from perturbed 3->2 frontier + binary hubs.
            scratch.rebuild_inner_cands(n);

            let mut inner_len = scratch.dl_inner_cands.len();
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

            // Post-DL residual 2-SAT percolation check & exact frontier refresh before TL:
            // catches any 2-SAT contradiction created by level-1 retentions across arbitrary depth.
            if !x_refuted && level1_end > initial_l1_end {
                if !scratch.run_residual_2sat_scc(f, true) {
                    x_refuted = true;
                } else if scratch.captured_sat_model.is_some()
                    || (scratch.trail.len() == n && scratch.try_capture_total_trail(f))
                {
                    res.sat_model = scratch.captured_sat_model.take();
                    res.sat_kind = scratch.captured_sat_kind.take();
                    scratch.backtrack_to(0);
                    return res;
                } else {
                    scratch.rebuild_inner_cands(n);
                    inner_len = scratch.dl_inner_cands.len();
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
                    let mut ep_tl_pos = 0u32;

                    for (pol_idx, &my) in [yp, yn].iter().enumerate() {
                        if tl_props >= MAX_TL_PROPS || scratch.vals[y] != 0 {
                            break;
                        }
                        let l2_ok = scratch.assign(my, false)
                            && scratch.propagate(f, level1_end, &mut tl_props);
                        let mut my_refuted = !l2_ok;
                        if l2_ok {
                            let mut level2_end = scratch.trail.len();
                            let mut l2_z_rets = 0usize;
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
                                    l2_z_rets += 1;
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
                                    l2_z_rets += 1;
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
                                        l2_z_rets += 1;
                                    }
                                    if my_refuted {
                                        break;
                                    }
                                } else {
                                    scratch.backtrack_to(level2_end);
                                }
                            }

                            // Supercriticality-gated Wavefront Dilemma escalation (Depths 4..=6,
                            // `BlackboardSpec.v` Section 20): triggers only on compact subformulas
                            // (`m <= 4096`, bounding O(m) residual wavefront scans) when depth-3
                            // under `(x, my)` accumulated >= 3 retentions and total trail >= 16.
                            if !my_refuted
                                && f.num_clauses() <= 4096
                                && tl_props < MAX_TL_PROPS
                                && l2_z_rets >= 3
                                && level2_end.saturating_sub(level0_end) >= 16
                            {
                                let dive_cap = (tl_props + 25_000).min(MAX_TL_PROPS);
                                scratch.wf_implied_slab.clear();
                                if wavefront_dilemma_dive(f, scratch, 4, &mut tl_props, dive_cap) {
                                    my_refuted = true;
                                } else if scratch.captured_sat_model.is_some()
                                    || (scratch.trail.len() == n
                                        && scratch.try_capture_total_trail(f))
                                {
                                    res.sat_model = scratch.captured_sat_model.take();
                                    res.sat_kind = scratch.captured_sat_kind.take();
                                    scratch.backtrack_to(0);
                                    return res;
                                }
                                level2_end = scratch.trail.len();
                            }

                            if !my_refuted && level2_end > level1_end + 1 {
                                if pol_idx == 0 {
                                    let ep = scratch.next_tl_epoch(num_lits);
                                    for idx in (level1_end + 1)..level2_end {
                                        let l = scratch.trail[idx];
                                        scratch.tl_pos_mark[l as usize] = ep;
                                    }
                                    ep_tl_pos = ep;
                                } else if ep_tl_pos != 0 {
                                    scratch.tl_bb.clear();
                                    for idx in (level1_end + 1)..level2_end {
                                        let l = scratch.trail[idx];
                                        if scratch.tl_pos_mark[l as usize] == ep_tl_pos {
                                            scratch.tl_bb.push(l);
                                        }
                                    }
                                }
                            }
                        }
                        scratch.backtrack_to(level1_end);

                        if my_refuted {
                            // `F /\ x /\ my` is UNSAT (Theorems 18c / 20d) => retain `~my` at level 1!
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
                            if !scratch.run_residual_2sat_scc(f, false) {
                                x_refuted = true;
                            } else if scratch.captured_sat_model.is_some()
                                || (scratch.trail.len() == n && scratch.try_capture_total_trail(f))
                            {
                                res.sat_model = scratch.captured_sat_model.take();
                                res.sat_kind = scratch.captured_sat_kind.take();
                                scratch.backtrack_to(0);
                                return res;
                            }
                            break;
                        } else if pol_idx == 1 && ep_tl_pos != 0 && !scratch.tl_bb.is_empty() {
                            // Level-2 cross-polarity backbone retention under `x`:
                            // `u \in I_2(x, +y) \cap I_2(x, -y)` => `F /\ x |= u`.
                            let ntl = scratch.tl_bb.len();
                            for bi in 0..ntl {
                                let u = scratch.tl_bb[bi];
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
                                    || !scratch.propagate(f, level1_end, &mut tl_props)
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
                            scratch.tl_bb.clear();
                            if !x_refuted {
                                if !scratch.run_residual_2sat_scc(f, false) {
                                    x_refuted = true;
                                } else if scratch.captured_sat_model.is_some()
                                    || (scratch.trail.len() == n
                                        && scratch.try_capture_total_trail(f))
                                {
                                    res.sat_model = scratch.captured_sat_model.take();
                                    res.sat_kind = scratch.captured_sat_kind.take();
                                    scratch.backtrack_to(0);
                                    return res;
                                }
                            }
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
    if !res.unsat && res.sat_model.is_none() && scratch.cache_state == FlCacheState::ReadyForDl {
        let dl = fl_probe_double_lookahead(f, bb, scratch);
        res.equivs += dl.equivs;
        res.dl_units += dl.dl_units;
        res.dl_bins += dl.dl_bins;
        res.unsat = dl.unsat;
        res.sat_model = dl.sat_model;
        res.sat_kind = dl.sat_kind;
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
    scratch.work.word_ops += 1;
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
        scratch.work.clause_visits += 1;
        let cl = f.clause(cid);
        scratch.work.literal_reads += cl.len() as u64;
        for &l in cl {
            if (l as usize) < num_lits {
                scratch.lit_occ[l as usize].push(cid);
                scratch.work.bytes_copied += 8;
            }
        }
    }

    scratch.cpr_cands.clear();
    for q_idx in 2..num_lits {
        scratch.work.word_ops += 1;
        let deg = scratch.lit_occ[q_idx].len();
        if (1..=4).contains(&deg) {
            scratch.cpr_cands.push(q_idx as Lit);
            scratch.work.bytes_copied += 4;
        }
    }
    if scratch.cpr_cands.is_empty() {
        return Ok(0);
    }

    for x_idx in 2..num_lits {
        scratch.work.word_ops += 1;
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
            scratch.work.word_ops += 1;
            let l = scratch.imp_slab[idx];
            if (l as usize) < num_lits {
                scratch.pos_mark[l as usize] = ep;
                scratch.work.bytes_copied += 4;
            }
        }
        let vx = lit_var(x);
        let nc = scratch.cpr_cands.len();
        for ci in 0..nc {
            scratch.work.word_ops += 3;
            let q = scratch.cpr_cands[ci];
            let vq = lit_var(q);
            if vq == vx || scratch.pos_mark[lit_neg(q) as usize] == ep {
                continue;
            }
            scratch.work.binary_edges += scratch.bin_adj[x_idx].len() as u64;
            if scratch.bin_adj[x_idx].contains(&lit_neg(q)) {
                continue;
            }
            let occ_len = scratch.lit_occ[q as usize].len();
            let mut all_covered = true;
            for oi in 0..occ_len {
                let cid = scratch.lit_occ[q as usize][oi];
                scratch.work.clause_visits += 1;
                let cl = f.clause(cid);
                let mut covered = false;
                for &l in cl {
                    scratch.work.literal_reads += 1;
                    scratch.work.word_ops += 2;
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


#[test]
fn epoch_wrap_after_shrink_does_not_publish_a_false_unit() {
    let f = Formula::parse_dimacs("p cnf 5 3\n1 2 0\n1 5 0\n3 4 0\n").unwrap();
    let old = Formula::parse_dimacs("p cnf 5 4\n-1 3 0\n-1 4 0\n-2 5 0\n-2 3 0\n").unwrap();
    let mut s = FlProbeScratch::new(5);
    fl_probe_depth1(&old, &GlobalBlackboard::new(5), &mut s);
    let lit = lit_pos(5);
    assert_eq!(s.pos_mark[lit as usize], 2);
    s.clear_cache();
    s.ep = u32::MAX - 2;
    let small = Formula::parse_dimacs("p cnf 3 2\n1 2 0\n1 3 0\n").unwrap();
    fl_probe_depth1(&small, &GlobalBlackboard::new(3), &mut s);
    s.clear_cache();
    let bb = GlobalBlackboard::new(5);
    let fresh = GlobalBlackboard::new(5);
    fl_probe_depth1(&f, &bb, &mut s);
    fl_probe_depth1(&f, &fresh, &mut FlProbeScratch::new(5));
    assert!(f.verify_model(&[0,1,0,1,0,0]));
    assert_eq!(bb.eval_lit(lit), 0);
    assert_eq!(fresh.eval_lit(lit), 0);
}

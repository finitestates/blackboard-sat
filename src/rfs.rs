use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;

use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, ArticulationScratch, Formula, Lit};
use crate::parallel::split_connected_components;
use crate::reduce::{
    reduce_with_config_scratch, LadderSpec, ReduceConfig, ReduceOutcome, ReduceScratch,
    ReduceStats, UndoStack,
};
use crate::scheduler::SolveOutcome;

/// Compile-time 128-bit truth-table masks for 7 variables (2^7 = 128 states in one register).
const MASK128: [u128; 7] = [
    0xAAAA_AAAA_AAAA_AAAA_AAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC_CCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0_F0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00_FF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000_FFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000_FFFF_FFFF_0000_0000,
    0xFFFF_FFFF_FFFF_FFFF_0000_0000_0000_0000,
];

/// Maximum active variables supported by `bit_leaf_solve` (3-tier SWAR: 8 top + 7 mid + 7 inner).
pub const MAX_LEAF_LIMIT: usize = 22;

/// Selectable split decision rule behind the `reduce`/`split` firewall.
/// Every rule has read-only access only to `(&Formula, &mut SplitScratch)` and emits a
/// disjoint cube partition (`SplitPlan`) covering all models of `Formula`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SplitRule {
    /// v31 default: Pure-`&Formula` 1-RSB Survey Propagation (6-iter pure-product, zero inner `exp/ln`)
    /// + SP dynamic clause tightness & contradiction pressure inside read-only UP + 8-word bitset BIG
    /// dilemma + `8x8` shallow 2-ply beam (`m_2 * 4 < active_vars`) scored by exact 4-leaf Newton
    /// Kullmann-tau (`kullmann_eff_red4`) + native 4-way / asymmetric 3-branch disjoint cube-jumping.
    #[default]
    SpCube4,
    /// Pure-`&Formula` 1-RSB Survey Propagation + exact 4-leaf Newton Kullmann-tau (`SpCube4` with
    /// pure 2-way branching instead of 4-way / asymmetric 3-branch cube-jumping).
    SpTau4,
    /// Pure-`&Formula` `UpBig` + Bitset BIG Dilemma + `8x8` Shallow 2-Ply Beam (`m_2 * 4 < active_vars`)
    /// scored by exact 4-leaf Newton Kullmann-tau (`kullmann_eff_red4`) with log-calibrated reductions.
    Beam2Tau4,
    /// v28 baseline: Pure-`&Formula` read-only UP + BIG-welding + `/rem_vars` density feeder
    /// over top-32 static BIG candidates, with 2-way global variable splitting on `min_len == 3`,
    /// 1-separator Tarjan cut-vertex priority, and asymmetric heavy-first polarity (`>= 1.5x`).
    UpBig,
    /// v27 baseline: Strictly zero-UP Full-BIG transitive closure with static O(L) 2-hop
    /// percolation weighting `w(+v) * w(-v)` when `min_len == 2`, and 6-permutation asymmetric
    /// 3-clause MS when `min_len == 3` (lighter-first polarity).
    BigMs,
    /// Zero-UP `BigMs` with always-heavier-first polarity ordering (excels on one-hot/AMO/CSP SAT).
    PolarHeavy,
    /// v24 baseline: Asymmetric 2-clause Monien-Speckenmeyer perturbation product
    /// `(d(~a)+1)*(d(a)+d(~b)+1)` for `min_len == 2`, balanced product for `min_len >= 3`.
    AsymmMs,
    /// v22 baseline: Symmetric weighted-degree Monien-Speckenmeyer (`sum (d(l)+1)*(d(~l)+1)`).
    SymMs,
    /// Pure textbook Monien-Speckenmeyer control: first shortest active clause, no degree heuristic.
    VanillaMs,
}

impl SplitRule {
    pub const VALID_NAMES: &'static str =
        "sp-cube4, sp-tau4, beam2-tau4, up-big, big-ms, polar-heavy, asymm-ms, sym-ms, vanilla-ms";

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "default" | "sp-cube4" | "sp_cube4" | "cube4" => Ok(Self::SpCube4),
            "sp-tau4" | "sp_tau4" | "sp" => Ok(Self::SpTau4),
            "beam2-tau4" | "beam2_tau4" | "beam-tau2" | "beam_tau2" | "beam2-tau" | "tau4" => {
                Ok(Self::Beam2Tau4)
            }
            "up-big" | "up_big" | "up-asym" | "up_asym" => Ok(Self::UpBig),
            "big-ms" | "big_ms" | "big" => Ok(Self::BigMs),
            "polar-heavy" | "polar_heavy" | "heavy" => Ok(Self::PolarHeavy),
            "asymm-ms" | "asymm_ms" | "asymm" => Ok(Self::AsymmMs),
            "sym-ms" | "sym_ms" | "sym" => Ok(Self::SymMs),
            "vanilla-ms" | "vanilla_ms" | "vanilla" | "ms" => Ok(Self::VanillaMs),
            other => Err(format!(
                "Unknown split rule '{other}'. Valid rules: {}",
                Self::VALID_NAMES
            )),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::SpCube4 => "sp-cube4",
            Self::SpTau4 => "sp-tau4",
            Self::Beam2Tau4 => "beam2-tau4",
            Self::UpBig => "up-big",
            Self::BigMs => "big-ms",
            Self::PolarHeavy => "polar-heavy",
            Self::AsymmMs => "asymm-ms",
            Self::SymMs => "sym-ms",
            Self::VanillaMs => "vanilla-ms",
        }
    }

    fn pick(self, formula: &Formula, scratch: &mut SplitScratch) -> Option<SplitPlan> {
        match self {
            Self::SpCube4 => pick_split_sp_beam(formula, scratch, true),
            Self::SpTau4 => pick_split_sp_beam(formula, scratch, false),
            Self::Beam2Tau4 => pick_split_beam2_tau4(formula, scratch),
            Self::UpBig => pick_split_up_big(formula, scratch),
            Self::BigMs => pick_split_big_ms(formula, scratch, false),
            Self::PolarHeavy => pick_split_big_ms(formula, scratch, true),
            Self::AsymmMs => pick_split_ms_weighted(formula, scratch, true),
            Self::SymMs => pick_split_ms_weighted(formula, scratch, false),
            Self::VanillaMs => pick_split_vanilla_ms(formula),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct RfsConfig {
    /// Active-variable threshold for the bit-parallel truth-table leaf solver (0 disables, max 22).
    pub leaf_limit: usize,
    /// Optional trace depth limit (`Some(d)` prints 1-line node traces for `depth <= d`).
    pub trace_depth: Option<usize>,
    /// Optional custom reduction ladder ordering (`None` uses `LadderSpec::default_ladder()`).
    pub ladder: Option<LadderSpec>,
    /// Zero-lookahead branching rule behind the `reduce`/`split` firewall.
    pub split_rule: SplitRule,
}

impl Default for RfsConfig {
    fn default() -> Self {
        Self {
            leaf_limit: 12,
            trace_depth: None,
            ladder: None,
            split_rule: SplitRule::default(),
        }
    }
}

/// Monotonic per-subtree flags tracking algebraic structure and low-structure expander mode.
#[derive(Clone, Copy, Debug)]
struct SubtreeFlags {
    has_xor: bool,
    has_amo: bool,
    low_structure: bool,
}

#[derive(Clone, Debug, Default)]
pub struct RfsStats {
    pub nodes: u64,
    pub splits: u64,
    pub clause_splits: u64,
    pub cut_splits: u64,
    pub comp_splits: u64,
    pub leaf_calls: u64,
    pub leaf_sat: u64,
    pub leaf_unsat: u64,
    pub max_depth: usize,
    pub low_structure: bool,
    /// Exact fraction of the search space refuted so far (reaches `1.000000` on UNSAT).
    pub space_closed: f64,
}

impl RfsStats {
    pub fn merge(&mut self, other: &Self) {
        self.nodes += other.nodes;
        self.splits += other.splits;
        self.clause_splits += other.clause_splits;
        self.cut_splits += other.cut_splits;
        self.comp_splits += other.comp_splits;
        self.leaf_calls += other.leaf_calls;
        self.leaf_sat += other.leaf_sat;
        self.leaf_unsat += other.leaf_unsat;
        if other.max_depth > self.max_depth {
            self.max_depth = other.max_depth;
        }
        self.space_closed += other.space_closed;
    }

    pub fn format_summary(&self) -> String {
        format!(
            "nodes={} splits={} (ms_cl:{},cut:{}) comp_splits={} leaf=(calls:{},sat:{},unsat:{}) max_depth={} space_closed={:.6}",
            self.nodes,
            self.splits,
            self.clause_splits,
            self.cut_splits,
            self.comp_splits,
            self.leaf_calls,
            self.leaf_sat,
            self.leaf_unsat,
            self.max_depth,
            self.space_closed,
        )
    }
}

/// Strictly isolated scratch buffer for `pick_split` (compile-time firewall:
/// holds NO `GlobalBlackboard`, NO `ReduceScratch`, and NO probe telemetry).
struct SplitScratch {
    lit_deg: Vec<u32>,
    long_deg: Vec<u32>,
    big_adj: Vec<Vec<Lit>>,
    vis: Vec<u32>,
    vis_ep: u32,
    bfs_q: Vec<Lit>,
    art: ArticulationScratch,
    // Lazily allocated buffers for `SplitRule::UpBig` read-only UP scoring:
    big_reach: Vec<u32>,
    occ3: Vec<Vec<u32>>,
    up_val: Vec<i8>,
    up_trail: Vec<Lit>,
    cid_mark: Vec<u32>,
    cid_ep: u32,
    cands: Vec<(u128, usize)>,
    // Lazily allocated buffers for 2-ply bitset dilemma & 1-RSB Survey Propagation (`SpCube4`, `SpTau4`, `Beam2Tau4`):
    bin_lit_deg: Vec<u32>,
    in_nucleus: Vec<u8>,
    reach_bits: Vec<[u64; 8]>,
    cid_mark2: Vec<u32>,
    cid_ep2: u32,
    ply1_bin_adj: Vec<Vec<Lit>>,
    ply1_touched: Vec<Lit>,
    ply1_nuc_deg: Vec<u32>,
    ply1_nuc_vars: Vec<usize>,
    ply1_cands: Vec<(u64, usize)>,
    beam_cands: Vec<(f64, usize)>,
    sp_pi: Vec<f64>,
    sp_edge_u: Vec<f64>,
    sp_w: Vec<f64>,
    sp_w_next: Vec<f64>,
    sp_q_lit: Vec<f64>,
    sp_chi: Vec<f64>,
    sp_q_buf: Vec<f64>,
    sp_prefix: Vec<f64>,
    sp_suffix: Vec<f64>,
}

impl SplitScratch {
    fn new(max_vars: usize) -> Self {
        let num_lits = (max_vars + 1) * 2;
        Self {
            lit_deg: vec![0u32; num_lits],
            long_deg: vec![0u32; num_lits],
            big_adj: (0..num_lits).map(|_| Vec::new()).collect(),
            vis: vec![0u32; num_lits],
            vis_ep: 0,
            bfs_q: Vec::with_capacity(64),
            art: ArticulationScratch::new(max_vars),
            big_reach: Vec::new(),
            occ3: Vec::new(),
            up_val: Vec::new(),
            up_trail: Vec::new(),
            cid_mark: Vec::new(),
            cid_ep: 0,
            cands: Vec::new(),
            bin_lit_deg: Vec::new(),
            in_nucleus: Vec::new(),
            reach_bits: Vec::new(),
            cid_mark2: Vec::new(),
            cid_ep2: 0,
            ply1_bin_adj: Vec::new(),
            ply1_touched: Vec::new(),
            ply1_nuc_deg: Vec::new(),
            ply1_nuc_vars: Vec::new(),
            ply1_cands: Vec::new(),
            beam_cands: Vec::new(),
            sp_pi: Vec::new(),
            sp_edge_u: Vec::new(),
            sp_w: Vec::new(),
            sp_w_next: Vec::new(),
            sp_q_lit: Vec::new(),
            sp_chi: Vec::new(),
            sp_q_buf: Vec::new(),
            sp_prefix: Vec::new(),
            sp_suffix: Vec::new(),
        }
    }

    fn ensure_vars(&mut self, n: usize) {
        let num_lits = (n + 1) * 2;
        if self.lit_deg.len() < num_lits {
            self.lit_deg.resize(num_lits, 0);
            self.long_deg.resize(num_lits, 0);
            self.big_adj.resize_with(num_lits, Vec::new);
            self.vis.resize(num_lits, 0);
        }
    }

    #[inline]
    fn next_ep(&mut self, num_lits: usize) -> u32 {
        if self.vis_ep == u32::MAX {
            self.vis[..num_lits].fill(0);
            self.vis_ep = 0;
        }
        self.vis_ep += 1;
        self.vis_ep
    }

    #[inline]
    fn next_cid_ep(&mut self, m: usize) -> u32 {
        if self.cid_mark.len() < m {
            self.cid_mark.resize(m, 0);
        }
        if self.cid_ep == u32::MAX {
            self.cid_mark[..m].fill(0);
            self.cid_ep = 0;
        }
        self.cid_ep += 1;
        self.cid_ep
    }

    #[inline]
    fn next_cid_ep2(&mut self, m: usize) -> u32 {
        if self.cid_mark2.len() < m {
            self.cid_mark2.resize(m, 0);
        }
        if self.cid_ep2 == u32::MAX {
            self.cid_mark2[..m].fill(0);
            self.cid_ep2 = 0;
        }
        self.cid_ep2 += 1;
        self.cid_ep2
    }
}

/// Isolated scratch workspace for formula compaction, restriction, and component detection.
struct GraphScratch {
    max_vars: usize,
    vals: Vec<i8>,
    tmp_clause: Vec<Lit>,
    used: Vec<bool>,
    global_to_local: Vec<usize>,
    uf_parent: Vec<usize>,
}

impl GraphScratch {
    fn new(max_vars: usize) -> Self {
        Self {
            max_vars,
            vals: vec![0i8; max_vars + 1],
            tmp_clause: Vec::with_capacity(16),
            used: vec![false; max_vars + 1],
            global_to_local: vec![0usize; max_vars + 1],
            uf_parent: (0..=max_vars).collect(),
        }
    }

    fn ensure_vars(&mut self, n: usize) {
        if n > self.max_vars {
            self.max_vars = n;
            self.vals.resize(n + 1, 0);
            self.used.resize(n + 1, false);
            self.global_to_local.resize(n + 1, 0);
            self.uf_parent = (0..=n).collect();
        }
    }

    /// Zero-allocation O(L) check for whether `formula` has 2+ disconnected components.
    /// Avoids calling `split_connected_components` (and its HashMap/Vec allocations) on the 99% single-component path.
    fn has_multiple_components(&mut self, formula: &Formula) -> bool {
        let n = formula.num_vars;
        let m = formula.num_clauses();
        if n == 0 || m <= 1 {
            return false;
        }
        self.ensure_vars(n);
        for v in 0..=n {
            self.uf_parent[v] = v;
            self.used[v] = false;
        }

        #[inline]
        fn find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }

        for cid in 0..m {
            let cl = formula.clause(cid);
            if cl.is_empty() {
                continue;
            }
            let v0 = lit_var(cl[0]);
            self.used[v0] = true;
            let r0 = find(&mut self.uf_parent, v0);
            for &l in &cl[1..] {
                let v = lit_var(l);
                self.used[v] = true;
                let rv = find(&mut self.uf_parent, v);
                if r0 != rv {
                    self.uf_parent[rv] = r0;
                }
            }
        }

        let mut first_root: Option<usize> = None;
        for v in 1..=n {
            if !self.used[v] {
                continue;
            }
            let r = find(&mut self.uf_parent, v);
            match first_root {
                None => first_root = Some(r),
                Some(fr) if fr != r => return true,
                Some(_) => {}
            }
        }
        false
    }
}

/// Isolated workspace for `REDUCE_LADDER` (`GlobalBlackboard` + `ReduceScratch`).
/// Never passed to `pick_split` or `GraphScratch` helpers.
struct ReduceWorkspace {
    max_vars: usize,
    bb: Arc<GlobalBlackboard>,
    rscratch: ReduceScratch,
}

impl ReduceWorkspace {
    fn new(max_vars: usize) -> Self {
        Self {
            max_vars,
            bb: Arc::new(GlobalBlackboard::new(max_vars)),
            rscratch: ReduceScratch::new(max_vars),
        }
    }

    fn ensure_vars(&mut self, n: usize) {
        if n > self.max_vars {
            self.max_vars = n;
            self.bb = Arc::new(GlobalBlackboard::new(n));
        }
    }
}

/// Reusable per-thread LIFO-safe scratch container for `solve_rfs_node`,
/// split into three type-isolated workspaces (`graph`, `split`, `reduce`) so
/// `pick_split` has zero compile-time access to `ReduceWorkspace`.
struct NodeScratch {
    graph: GraphScratch,
    split: SplitScratch,
    reduce: ReduceWorkspace,
}

impl NodeScratch {
    fn new(max_vars: usize) -> Self {
        Self {
            graph: GraphScratch::new(max_vars),
            split: SplitScratch::new(max_vars),
            reduce: ReduceWorkspace::new(max_vars),
        }
    }
}

/// Greedily orders `k` active variables (`8 <= k <= 22`) so that the outermost variables
/// maximize induced clauses completed at the `top` and `top U mid` tiers, maximizing
/// branchless pre-sieving before touching the 7-variable `inner` `u128` register.
///
/// Output layout in `local_to_var[0..k]`:
/// - `0..7`: `inner` variables (`u128`)
/// - `7..min(k, 14)`: `mid` variables (`u128`)
/// - `14..k`: `top` variables (`[u128; 2]` for `k <= 22`)
fn partition_leaf_vars_greedy(
    formula: &Formula,
    active: &[(u32, usize)],
    var_to_act: &[u8],
    local_to_var: &mut [usize; MAX_LEAF_LIMIT],
) {
    let k = active.len();
    let m = formula.num_clauses();
    let mut cl_masks: Vec<(u32, u32)> = Vec::with_capacity(m);
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        let mut mask = 0u32;
        for &l in cl {
            let ai = var_to_act[lit_var(l)] as usize;
            if ai < k {
                mask |= 1u32 << ai;
            }
        }
        let w = match cl.len() {
            2 => 6u32,
            3 => 3u32,
            _ => 1u32,
        };
        cl_masks.push((mask, w));
    }

    let outer_total = k - 7;
    let mut picked_mask = 0u32;
    let mut outer_order = [0usize; MAX_LEAF_LIMIT];

    for step in 0..outer_total {
        let mut best_i = 0usize;
        let mut best_score = (0u32, 0u32, 0u32);
        let mut found_any = false;
        for i in 0..k {
            let bit = 1u32 << i;
            if (picked_mask & bit) != 0 {
                continue;
            }
            let cand_mask = picked_mask | bit;
            let mut completed = 0u32;
            let mut touched = 0u32;
            for &(cm, w) in &cl_masks {
                if (cm & bit) != 0 {
                    if (cm & !cand_mask) == 0 {
                        completed += w;
                    } else if (cm & picked_mask) != 0 {
                        touched += w;
                    }
                }
            }
            let sc = (completed, touched, active[i].0);
            if !found_any || sc > best_score {
                found_any = true;
                best_score = sc;
                best_i = i;
            }
        }
        picked_mask |= 1u32 << best_i;
        outer_order[step] = best_i;
    }

    // Place outermost `top_k` vars in `14..k`, next `mid_k` vars in `7..7+mid_k`,
    // and the remaining 7 unpicked vars in `0..7` (inner).
    let top_k = k.saturating_sub(14);
    let mid_k = outer_total - top_k;
    for j in 0..top_k {
        local_to_var[14 + j] = active[outer_order[j]].1;
    }
    for j in 0..mid_k {
        local_to_var[7 + j] = active[outer_order[top_k + j]].1;
    }
    let mut in_idx = 0usize;
    for i in 0..k {
        if (picked_mask & (1u32 << i)) == 0 {
            local_to_var[in_idx] = active[i].1;
            in_idx += 1;
        }
    }
    debug_assert_eq!(in_idx, 7);
}

/// Bit-parallel 3-tier pre-sieved SWAR truth-table solver for small cores (`active_vars <= 22`).
///
/// - `k <= 7`: single `u128` register covers all `2^k <= 128` states simultaneously.
/// - `8 <= k <= 14`: 2-tier SWAR (`mid` in `u128` pre-sieved by pure-mid clauses, `inner` 7 vars in `u128`).
/// - `15 <= k <= 22`: 3-tier SWAR (`top` <= 8 vars pre-sieved in `[u128; 2]`, `mid` 7 vars in `u128`,
///   `inner` 7 vars in `u128`), iterating only over surviving set bits (`trailing_zeros`).
///
/// Returns `Some(model)` (length `formula.num_vars + 1`) if SAT, or `None` if UNSAT.
pub fn bit_leaf_solve(formula: &Formula) -> Option<Vec<u8>> {
    if formula.unsat_on_load {
        return None;
    }

    let n = formula.num_vars;
    let mut deg = vec![0u32; n + 1];
    for &u in &formula.unit_lits {
        let v = lit_var(u);
        if v <= n {
            deg[v] = deg[v].saturating_add(1);
        }
    }
    for cid in 0..formula.num_clauses() {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            return None;
        }
        let w = if cl.len() == 2 { 2u32 } else { 1u32 };
        for &l in cl {
            let v = lit_var(l);
            if v <= n {
                deg[v] = deg[v].saturating_add(w);
            }
        }
    }

    let mut active: Vec<(u32, usize)> = Vec::with_capacity(MAX_LEAF_LIMIT);
    for v in 1..=n {
        if deg[v] > 0 {
            active.push((deg[v], v));
        }
    }

    let k = active.len();
    if k == 0 {
        return Some(vec![0u8; n + 1]);
    }
    debug_assert!(
        k <= MAX_LEAF_LIMIT,
        "bit_leaf_solve supports at most {MAX_LEAF_LIMIT} active variables"
    );

    active.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let mut local_to_var = [0usize; MAX_LEAF_LIMIT];
    let mut var_to_local = vec![u8::MAX; n + 1];

    // Tier A: k <= 7 -> single u128 register covers all 2^k assignments at once.
    if k <= 7 {
        for (idx, &(_, v)) in active.iter().enumerate() {
            local_to_var[idx] = v;
            var_to_local[v] = idx as u8;
        }

        let mut sat: u128 = if k == 7 {
            u128::MAX
        } else {
            (1u128 << (1usize << k)) - 1
        };

        for &u in &formula.unit_lits {
            let idx = var_to_local[lit_var(u)] as usize;
            let m = if lit_is_neg(u) { !MASK128[idx] } else { MASK128[idx] };
            sat &= m;
            if sat == 0 {
                return None;
            }
        }

        for cid in 0..formula.num_clauses() {
            let mut cmask = 0u128;
            for &l in formula.clause(cid) {
                let idx = var_to_local[lit_var(l)] as usize;
                cmask |= if lit_is_neg(l) { !MASK128[idx] } else { MASK128[idx] };
            }
            sat &= cmask;
            if sat == 0 {
                return None;
            }
        }

        let assign = sat.trailing_zeros();
        let mut model = vec![0u8; n + 1];
        for idx in 0..k {
            model[local_to_var[idx]] = ((assign >> idx) & 1) as u8;
        }
        return Some(model);
    }

    // Greedy induced-clause variable partitioning for Tiers B & C (`8 <= k <= 22`).
    for (ai, &(_, v)) in active.iter().enumerate() {
        var_to_local[v] = ai as u8;
    }
    partition_leaf_vars_greedy(formula, &active, &var_to_local, &mut local_to_var);
    for idx in 0..k {
        var_to_local[local_to_var[idx]] = idx as u8;
    }

    // Tier B: 8 <= k <= 14 -> 2-tier pre-sieved SWAR (`mid_k = k - 7` in u128, `inner` 7 bits in u128).
    if k <= 14 {
        let mid_k = k - 7;
        let mut mid_valid: u128 = if mid_k == 7 {
            u128::MAX
        } else {
            (1u128 << (1usize << mid_k)) - 1
        };
        let mut base_inner: u128 = u128::MAX;

        for &u in &formula.unit_lits {
            let idx = var_to_local[lit_var(u)] as usize;
            if idx < 7 {
                base_inner &= if lit_is_neg(u) { !MASK128[idx] } else { MASK128[idx] };
                if base_inner == 0 {
                    return None;
                }
            } else {
                let mb = idx - 7;
                mid_valid &= if lit_is_neg(u) { !MASK128[mb] } else { MASK128[mb] };
                if mid_valid == 0 {
                    return None;
                }
            }
        }

        #[derive(Clone, Copy)]
        struct MidInnerClause {
            pos_mid: u8,
            neg_mid: u8,
            inner_mask: u128,
            mid_pop: u8,
        }

        let mut mixed: Vec<MidInnerClause> = Vec::with_capacity(formula.num_clauses());
        for cid in 0..formula.num_clauses() {
            let mut has_mid = false;
            let mut has_inner = false;
            let mut pos_mid = 0u8;
            let mut neg_mid = 0u8;
            let mut mid_cmask = 0u128;
            let mut inner_mask = 0u128;

            for &l in formula.clause(cid) {
                let idx = var_to_local[lit_var(l)] as usize;
                if idx < 7 {
                    has_inner = true;
                    inner_mask |= if lit_is_neg(l) { !MASK128[idx] } else { MASK128[idx] };
                } else {
                    has_mid = true;
                    let mb = idx - 7;
                    mid_cmask |= if lit_is_neg(l) { !MASK128[mb] } else { MASK128[mb] };
                    if lit_is_neg(l) {
                        neg_mid |= 1u8 << mb;
                    } else {
                        pos_mid |= 1u8 << mb;
                    }
                }
            }

            if !has_inner {
                mid_valid &= mid_cmask;
                if mid_valid == 0 {
                    return None;
                }
            } else if !has_mid {
                base_inner &= inner_mask;
                if base_inner == 0 {
                    return None;
                }
            } else if (pos_mid & neg_mid) == 0 && inner_mask != u128::MAX {
                mixed.push(MidInnerClause {
                    pos_mid,
                    neg_mid,
                    inner_mask,
                    mid_pop: (pos_mid | neg_mid).count_ones() as u8,
                });
            }
        }

        mixed.sort_unstable_by_key(|c| (c.mid_pop, c.inner_mask.count_ones()));

        let mut mv = mid_valid;
        while mv != 0 {
            let m = mv.trailing_zeros() as u8;
            mv &= mv - 1;
            let not_m = !m;
            let mut sat = base_inner;
            for c in &mixed {
                if (m & c.pos_mid) != 0 || (not_m & c.neg_mid) != 0 {
                    continue;
                }
                sat &= c.inner_mask;
                if sat == 0 {
                    break;
                }
            }
            if sat != 0 {
                let inner = sat.trailing_zeros();
                let mut model = vec![0u8; n + 1];
                for idx in 0..7 {
                    model[local_to_var[idx]] = ((inner >> idx) & 1) as u8;
                }
                for midx in 0..mid_k {
                    model[local_to_var[7 + midx]] = ((m >> midx) & 1) as u8;
                }
                return Some(model);
            }
        }
        return None;
    }

    // Tier C: 15 <= k <= 22 -> 3-tier pre-sieved SWAR (`top_k <= 8`, `mid` 7 bits, `inner` 7 bits).
    let top_k = k - 14;
    let mut top_valid: [u128; 2] = if top_k == 8 {
        [u128::MAX, u128::MAX]
    } else if top_k == 7 {
        [u128::MAX, 0]
    } else {
        [(1u128 << (1usize << top_k)) - 1, 0]
    };
    let mut base_mid: u128 = u128::MAX;
    let mut base_inner: u128 = u128::MAX;

    for &u in &formula.unit_lits {
        let idx = var_to_local[lit_var(u)] as usize;
        if idx < 7 {
            base_inner &= if lit_is_neg(u) { !MASK128[idx] } else { MASK128[idx] };
            if base_inner == 0 {
                return None;
            }
        } else if idx < 14 {
            let mb = idx - 7;
            base_mid &= if lit_is_neg(u) { !MASK128[mb] } else { MASK128[mb] };
            if base_mid == 0 {
                return None;
            }
        } else {
            let tb = idx - 14;
            if tb < 7 {
                let m = if lit_is_neg(u) { !MASK128[tb] } else { MASK128[tb] };
                top_valid[0] &= m;
                top_valid[1] &= m;
            } else if lit_is_neg(u) {
                top_valid[1] = 0;
            } else {
                top_valid[0] = 0;
            }
            if (top_valid[0] | top_valid[1]) == 0 {
                return None;
            }
        }
    }

    #[derive(Clone, Copy)]
    struct TopMidClause {
        pos_top: u8,
        neg_top: u8,
        mid_mask: u128,
        top_pop: u8,
    }

    #[derive(Clone, Copy)]
    struct MixedClause {
        pos_tm: u16,
        neg_tm: u16,
        inner_mask: u128,
        tm_pop: u8,
    }

    let mut top_mid_clauses: Vec<TopMidClause> = Vec::with_capacity(formula.num_clauses() / 2);
    let mut mixed_clauses: Vec<MixedClause> = Vec::with_capacity(formula.num_clauses());

    for cid in 0..formula.num_clauses() {
        let mut has_top = false;
        let mut has_mid = false;
        let mut has_inner = false;
        let mut pos_top = 0u8;
        let mut neg_top = 0u8;
        let mut pos_mid = 0u8;
        let mut neg_mid = 0u8;
        let mut top_cmask0 = 0u128;
        let mut top_cmask1 = 0u128;
        let mut mid_mask = 0u128;
        let mut inner_mask = 0u128;

        for &l in formula.clause(cid) {
            let idx = var_to_local[lit_var(l)] as usize;
            if idx < 7 {
                has_inner = true;
                inner_mask |= if lit_is_neg(l) { !MASK128[idx] } else { MASK128[idx] };
            } else if idx < 14 {
                has_mid = true;
                let mb = idx - 7;
                mid_mask |= if lit_is_neg(l) { !MASK128[mb] } else { MASK128[mb] };
                if lit_is_neg(l) {
                    neg_mid |= 1u8 << mb;
                } else {
                    pos_mid |= 1u8 << mb;
                }
            } else {
                has_top = true;
                let tb = idx - 14;
                if lit_is_neg(l) {
                    neg_top |= 1u8 << tb;
                } else {
                    pos_top |= 1u8 << tb;
                }
                if tb < 7 {
                    let m = if lit_is_neg(l) { !MASK128[tb] } else { MASK128[tb] };
                    top_cmask0 |= m;
                    top_cmask1 |= m;
                } else if lit_is_neg(l) {
                    top_cmask0 = u128::MAX;
                } else {
                    top_cmask1 = u128::MAX;
                }
            }
        }

        if !has_inner && !has_mid {
            top_valid[0] &= top_cmask0;
            top_valid[1] &= top_cmask1;
            if (top_valid[0] | top_valid[1]) == 0 {
                return None;
            }
        } else if !has_inner && !has_top {
            base_mid &= mid_mask;
            if base_mid == 0 {
                return None;
            }
        } else if !has_inner {
            if (pos_top & neg_top) == 0 && mid_mask != u128::MAX {
                top_mid_clauses.push(TopMidClause {
                    pos_top,
                    neg_top,
                    mid_mask,
                    top_pop: (pos_top | neg_top).count_ones() as u8,
                });
            }
        } else if !has_top && !has_mid {
            base_inner &= inner_mask;
            if base_inner == 0 {
                return None;
            }
        } else {
            let pos_tm = ((pos_top as u16) << 7) | (pos_mid as u16);
            let neg_tm = ((neg_top as u16) << 7) | (neg_mid as u16);
            if (pos_tm & neg_tm) == 0 && inner_mask != u128::MAX {
                mixed_clauses.push(MixedClause {
                    pos_tm,
                    neg_tm,
                    inner_mask,
                    tm_pop: (pos_tm | neg_tm).count_ones() as u8,
                });
            }
        }
    }

    top_mid_clauses.sort_unstable_by_key(|c| (c.top_pop, c.mid_mask.count_ones()));
    mixed_clauses.sort_unstable_by_key(|c| (c.tm_pop, c.inner_mask.count_ones()));

    let num_chunks = if top_k == 8 { 2 } else { 1 };
    for chunk in 0..num_chunks {
        let mut tv = top_valid[chunk];
        while tv != 0 {
            let tb = tv.trailing_zeros() as u8;
            tv &= tv - 1;
            let t = ((chunk as u8) << 7) | tb;
            let not_t = !t;

            let mut mid_sat = base_mid;
            for c in &top_mid_clauses {
                if (t & c.pos_top) != 0 || (not_t & c.neg_top) != 0 {
                    continue;
                }
                mid_sat &= c.mid_mask;
                if mid_sat == 0 {
                    break;
                }
            }

            let t_shifted = (t as u16) << 7;
            while mid_sat != 0 {
                let m = mid_sat.trailing_zeros() as u8;
                mid_sat &= mid_sat - 1;
                let tm = t_shifted | (m as u16);
                let not_tm = !tm;

                let mut inner_sat = base_inner;
                for c in &mixed_clauses {
                    if (tm & c.pos_tm) != 0 || (not_tm & c.neg_tm) != 0 {
                        continue;
                    }
                    inner_sat &= c.inner_mask;
                    if inner_sat == 0 {
                        break;
                    }
                }
                if inner_sat != 0 {
                    let inner = inner_sat.trailing_zeros();
                    let mut model = vec![0u8; n + 1];
                    for idx in 0..7 {
                        model[local_to_var[idx]] = ((inner >> idx) & 1) as u8;
                    }
                    for midx in 0..7 {
                        model[local_to_var[7 + midx]] = ((m >> midx) & 1) as u8;
                    }
                    for tidx in 0..top_k {
                        model[local_to_var[14 + tidx]] = ((t >> tidx) & 1) as u8;
                    }
                    return Some(model);
                }
            }
        }
    }

    None
}

/// Renumbers active variables of `formula` into `1..=k` when density drops below 75%.
/// Used inline inside `solve_rfs_node` (no hidden recursion!).
fn compact_active_vars(formula: &Formula, scratch: &mut GraphScratch) -> Option<(Formula, Vec<usize>)> {
    let n = formula.num_vars;
    if n <= 16 {
        return None;
    }
    scratch.ensure_vars(n);
    scratch.used[..=n].fill(false);
    let mut active_cnt = 0usize;
    for &u in &formula.unit_lits {
        let v = lit_var(u);
        if v <= n && !scratch.used[v] {
            scratch.used[v] = true;
            active_cnt += 1;
        }
    }
    for &l in &formula.lit_slab {
        let v = lit_var(l);
        if v <= n && !scratch.used[v] {
            scratch.used[v] = true;
            active_cnt += 1;
        }
    }
    if active_cnt == 0 || active_cnt * 4 >= n * 3 {
        return None;
    }

    let mut local_to_global = Vec::with_capacity(active_cnt + 1);
    local_to_global.push(0);
    for v in 1..=n {
        if scratch.used[v] {
            let lv = local_to_global.len();
            local_to_global.push(v);
            scratch.global_to_local[v] = lv;
        }
    }

    let g2l = &scratch.global_to_local;
    let remap = |l: Lit| -> Lit {
        let lv = g2l[lit_var(l)];
        if lit_is_neg(l) {
            lit_neg(lit_pos(lv))
        } else {
            lit_pos(lv)
        }
    };

    let unit_lits: Vec<Lit> = formula.unit_lits.iter().map(|&u| remap(u)).collect();
    let lit_slab: Vec<Lit> = formula.lit_slab.iter().map(|&l| remap(l)).collect();
    let compact = Formula {
        num_vars: active_cnt,
        lit_slab,
        clause_offs: formula.clause_offs.clone(),
        unit_lits,
        unsat_on_load: formula.unsat_on_load,
    };
    Some((compact, local_to_global))
}

/// Pure O(L) formula restriction `F[lits = true]` reusing `scratch.vals` and `scratch.tmp_clause`.
fn restrict_lits(formula: &Formula, lits: &[Lit], scratch: &mut GraphScratch) -> Option<Formula> {
    if formula.unsat_on_load {
        return None;
    }
    let n = formula.num_vars;
    scratch.ensure_vars(n);
    scratch.vals[..=n].fill(0);
    for &l in lits {
        let v = lit_var(l);
        let s = if lit_is_neg(l) { -1i8 } else { 1i8 };
        if scratch.vals[v] != 0 {
            if scratch.vals[v] != s {
                return None;
            }
        } else {
            scratch.vals[v] = s;
        }
    }

    let mut unit_lits = Vec::with_capacity(formula.unit_lits.len() + 4);
    for &u in &formula.unit_lits {
        let v = lit_var(u);
        let s = if lit_is_neg(u) { -1i8 } else { 1i8 };
        if scratch.vals[v] != 0 {
            if scratch.vals[v] != s {
                return None;
            }
        } else {
            unit_lits.push(u);
        }
    }

    let mut lit_slab = Vec::with_capacity(formula.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(formula.clause_offs.len());
    clause_offs.push(0);

    for cid in 0..formula.num_clauses() {
        scratch.tmp_clause.clear();
        let mut sat = false;
        for &l in formula.clause(cid) {
            let v = lit_var(l);
            let ev = if lit_is_neg(l) { -scratch.vals[v] } else { scratch.vals[v] };
            if ev > 0 {
                sat = true;
                break;
            } else if ev == 0 {
                scratch.tmp_clause.push(l);
            }
        }
        if sat {
            continue;
        }
        match scratch.tmp_clause.len() {
            0 => return None,
            1 => unit_lits.push(scratch.tmp_clause[0]),
            _ => {
                lit_slab.extend_from_slice(&scratch.tmp_clause);
                clause_offs.push(lit_slab.len() as u32);
            }
        }
    }

    Some(Formula {
        num_vars: n,
        lit_slab,
        clause_offs,
        unit_lits,
        unsat_on_load: false,
    })
}

/// Lifts a model of the compacted/reduced local formula back to the caller's variable numbering.
fn lift_model(
    mut model: Vec<u8>,
    undo: Option<&UndoStack>,
    remap: Option<&[usize]>,
    orig_num_vars: usize,
) -> Vec<u8> {
    if let Some(u) = undo {
        u.reconstruct_self(&mut model);
    }
    if let Some(local_to_global) = remap {
        let mut global = vec![0u8; orig_num_vars + 1];
        for lv in 1..local_to_global.len() {
            global[local_to_global[lv]] = model[lv];
        }
        global
    } else {
        model
    }
}

struct SplitPlan {
    /// Length `k` of the shortest active clause split by Monien-Speckenmeyer (or 1 for cut-vertex split).
    clause_len: usize,
    /// Disjoint branch cubes + their exact probability mass fraction (sum <= 1.0).
    branches: Vec<(Vec<Lit>, f64)>,
    /// Immediately refuted probability mass (`2^{-k}` all-false branch of a k-clause split).
    pruned_mass: f64,
    /// True if emitted by articulation-vertex (cut-vertex) separator priority.
    is_cut_split: bool,
}

/// Emits the exact Monien-Speckenmeyer disjoint cube partition (`BlackboardSpec.v` Sec 17a-17b):
/// `[l_0]`, `[~l_0, l_1]`, ..., `[~l_0, ..., ~l_{k-2}, l_{k-1}]`, with pruned all-false mass `2^{-k}`.
fn emit_ms_plan(lits: &[Lit]) -> SplitPlan {
    let k = lits.len();
    let mut branches = Vec::with_capacity(k);
    for i in 0..k {
        let mut cube = Vec::with_capacity(i + 1);
        for &prev in &lits[..i] {
            cube.push(lit_neg(prev));
        }
        cube.push(lits[i]);
        let mass = 0.5_f64.powi((i + 1) as i32);
        branches.push((cube, mass));
    }
    let pruned_mass = 0.5_f64.powi(k as i32);

    SplitPlan {
        clause_len: k,
        branches,
        pruned_mass,
        is_cut_split: false,
    }
}

/// Pure textbook Monien-Speckenmeyer baseline (`SplitRule::VanillaMs`):
/// selects the first shortest active clause in natural literal order with zero degree heuristics.
fn pick_split_vanilla_ms(formula: &Formula) -> Option<SplitPlan> {
    let m = formula.num_clauses();
    let mut best_cid: Option<usize> = None;
    let mut min_len = usize::MAX;
    for cid in 0..m {
        let cl = formula.clause(cid);
        if !cl.is_empty() && cl.len() < min_len {
            min_len = cl.len();
            best_cid = Some(cid);
            if min_len == 2 {
                break;
            }
        }
    }
    let cid = best_cid?;
    Some(emit_ms_plan(formula.clause(cid)))
}

/// Pure, read-only, ZERO-LOOKAHEAD weighted-degree Monien-Speckenmeyer shortest-clause splitter.
/// Never mutates `formula`, never probes, never returns `ForcedUnits`.
///
/// Computes literal degrees weighted toward short clauses (`16` for 2-clauses, `4` for 3-clauses,
/// `1` for 4+-clauses) and selects a shortest active clause strictly behind the `reduce`/`split`
/// firewall (`BlackboardSpec.v` Section 17):
/// - When `use_asymm_2cl` is true (`SplitRule::AsymmMs`, v24) and `min_len == 2`: evaluates both
///   orderings `(a, b)` and `(b, a)` by the exact asymmetric two-branch perturbation product
///   `(d(~a) + 1) * (d(a) + d(~b) + 1)`.
/// - Otherwise (`SplitRule::SymMs`, v22, or `min_len >= 3`): maximizes balanced polarity product
///   `sum (d(l) + 1) * (d(~l) + 1)` and sorts clause literals by descending `(d(l) + 1) * (d(~l) + 1)`.
fn pick_split_ms_weighted(
    formula: &Formula,
    scratch: &mut SplitScratch,
    use_asymm_2cl: bool,
) -> Option<SplitPlan> {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    if m == 0 {
        return None;
    }
    scratch.ensure_vars(n);
    let num_lits = (n + 1) * 2;
    scratch.lit_deg[..num_lits].fill(0);
    let mut min_len = usize::MAX;
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        if cl.len() < min_len {
            min_len = cl.len();
        }
        let w: u32 = match cl.len() {
            2 => 16,
            3 => 4,
            _ => 1,
        };
        for &l in cl {
            scratch.lit_deg[l as usize] = scratch.lit_deg[l as usize].saturating_add(w);
        }
    }
    if min_len == usize::MAX {
        return None;
    }

    let mut best_cid = 0usize;
    let mut best_score = 0u64;
    let mut best_flip2 = false;
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.len() != min_len {
            continue;
        }
        if use_asymm_2cl && min_len == 2 {
            // Exact asymmetric MS two-branch perturbation product (`BlackboardSpec.v` Sec 17d):
            // Branch 1 `[a]` falsifies `~a`; Branch 2 `[~a, b]` falsifies both `a` and `~b`.
            let (a, b) = (cl[0], cl[1]);
            let s_ab = (scratch.lit_deg[lit_neg(a) as usize] as u64 + 1)
                * (scratch.lit_deg[a as usize] as u64 + scratch.lit_deg[lit_neg(b) as usize] as u64 + 1);
            let s_ba = (scratch.lit_deg[lit_neg(b) as usize] as u64 + 1)
                * (scratch.lit_deg[b as usize] as u64 + scratch.lit_deg[lit_neg(a) as usize] as u64 + 1);
            let (sc, fl) = if s_ba > s_ab { (s_ba, true) } else { (s_ab, false) };
            if sc >= best_score {
                best_score = sc;
                best_cid = cid;
                best_flip2 = fl;
            }
        } else {
            let mut score = 0u64;
            for &l in cl {
                let p = scratch.lit_deg[l as usize] as u64 + 1;
                let q = scratch.lit_deg[lit_neg(l) as usize] as u64 + 1;
                score += p * q;
            }
            if score >= best_score {
                best_score = score;
                best_cid = cid;
            }
        }
    }

    let mut lits: Vec<Lit> = formula.clause(best_cid).to_vec();
    if use_asymm_2cl && min_len == 2 {
        if best_flip2 {
            lits.swap(0, 1);
        }
    } else {
        lits.sort_unstable_by(|&a, &b| {
            let da = (scratch.lit_deg[a as usize] as u64 + 1)
                * (scratch.lit_deg[lit_neg(a) as usize] as u64 + 1);
            let db = (scratch.lit_deg[b as usize] as u64 + 1)
                * (scratch.lit_deg[lit_neg(b) as usize] as u64 + 1);
            db.cmp(&da).then_with(|| a.cmp(&b))
        });
    }

    Some(emit_ms_plan(&lits))
}

/// Pure, read-only, ZERO-LOOKAHEAD Full-BIG Perturbation + Asymmetric 3-Clause MS splitter (`SplitRule::BigMs`).
///
/// Strictly behind the `reduce`/`split` firewall (reads only `Formula`, mutates only `SplitScratch`):
/// - When `min_len == 2`: expands each literal's exact transitive closure `BIG(l)` over the
///   binary implication DAG and scores every active variable `v` by the product of 3-clause
///   shrinkage induced by both polarities: `w(+v) * w(-v)` where
///   `w(l) = sum_{q in BIG(l)} (long_deg(~q) + 2)`. Strictly generalizes `asymm-ms` whenever
///   variables participate in multiple binaries on either polarity.
/// - When `min_len == 3`: evaluates all 6 literal permutations of each 3-clause by the exact
///   asymmetric 3-branch geometric perturbation product
///   `(d(~a)+1)^2 * (d(a)+d(~b)+1) * (d(a)+d(b)+d(~c)+1)` and emits the exact MS partition.
/// - When `min_len >= 4`: delegates to `pick_split_ms_weighted`.
fn pick_split_big_ms(
    formula: &Formula,
    scratch: &mut SplitScratch,
    heavy_first: bool,
) -> Option<SplitPlan> {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    if m == 0 {
        return None;
    }
    scratch.ensure_vars(n);
    let num_lits = (n + 1) * 2;
    scratch.lit_deg[..num_lits].fill(0);
    scratch.long_deg[..num_lits].fill(0);
    for l in 2..num_lits {
        scratch.big_adj[l].clear();
    }

    let mut min_len = usize::MAX;
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        if cl.len() < min_len {
            min_len = cl.len();
        }
        if cl.len() == 2 {
            let (a, b) = (cl[0], cl[1]);
            scratch.big_adj[lit_neg(a) as usize].push(b);
            scratch.big_adj[lit_neg(b) as usize].push(a);
            scratch.lit_deg[a as usize] = scratch.lit_deg[a as usize].saturating_add(16);
            scratch.lit_deg[b as usize] = scratch.lit_deg[b as usize].saturating_add(16);
        } else {
            let w: u32 = if cl.len() == 3 { 4 } else { 1 };
            for &l in cl {
                scratch.lit_deg[l as usize] = scratch.lit_deg[l as usize].saturating_add(w);
                scratch.long_deg[l as usize] = scratch.long_deg[l as usize].saturating_add(w);
            }
        }
    }
    if min_len == usize::MAX {
        return None;
    }

    // Articulation-vertex (1-separator) priority strictly behind the firewall:
    // If removing a single variable `v` fractures the primal incidence graph into >= 2
    // variable-bearing pieces with at least 4 variables outside the largest piece,
    // splitting on `[v] / [~v]` guarantees Step 4 AND-factoring fires on BOTH children!
    if n >= 9 {
        scratch.art.compute_cut_balance(formula);
        let mut best_cut_v = 0usize;
        let mut best_cut_key = (0u32, 0u32);
        for v in 1..=n {
            let ms = scratch.art.min_side(v);
            if ms >= 4 {
                let lp = lit_pos(v);
                let deg = scratch.lit_deg[lp as usize]
                    .saturating_add(scratch.lit_deg[lit_neg(lp) as usize]);
                let key = (ms, deg);
                if key > best_cut_key {
                    best_cut_key = key;
                    best_cut_v = v;
                }
            }
        }
        if best_cut_v != 0 {
            let lp = lit_pos(best_cut_v);
            let ln = lit_neg(lp);
            let first = if scratch.lit_deg[lp as usize] >= scratch.lit_deg[ln as usize] {
                lp
            } else {
                ln
            };
            return Some(SplitPlan {
                clause_len: 1,
                branches: vec![(vec![first], 0.5), (vec![lit_neg(first)], 0.5)],
                pruned_mass: 0.0,
                is_cut_split: true,
            });
        }
    }

    if min_len == 2 || min_len == 3 {
        // Static O(L) 2-hop percolation weight (strictly behind the firewall, zero lookahead):
        // Falsifying `a` in a 3-clause `(a, b, c)` creates the new binary `(b \/ c)`, whose
        // percolation impact scales with how strongly `~b` and `~c` already couple into F.
        scratch.long_deg[..num_lits].fill(0);
        for cid in 0..m {
            let cl = formula.clause(cid);
            if cl.len() == 3 {
                let (a, b, c) = (cl[0], cl[1], cl[2]);
                let da = scratch.lit_deg[lit_neg(a) as usize];
                let db = scratch.lit_deg[lit_neg(b) as usize];
                let dc = scratch.lit_deg[lit_neg(c) as usize];
                scratch.long_deg[a as usize] = scratch.long_deg[a as usize].saturating_add(db + dc + 4);
                scratch.long_deg[b as usize] = scratch.long_deg[b as usize].saturating_add(da + dc + 4);
                scratch.long_deg[c as usize] = scratch.long_deg[c as usize].saturating_add(da + db + 4);
            } else if cl.len() >= 4 {
                for &l in cl {
                    scratch.long_deg[l as usize] = scratch.long_deg[l as usize].saturating_add(1);
                }
            }
        }
    }

    if min_len == 2 {
        #[inline]
        fn big_weight(start: Lit, scratch: &mut SplitScratch, num_lits: usize) -> u64 {
            if scratch.big_adj[start as usize].is_empty() {
                return scratch.long_deg[lit_neg(start) as usize] as u64 + 1;
            }
            let ep = scratch.next_ep(num_lits);
            scratch.bfs_q.clear();
            scratch.vis[start as usize] = ep;
            scratch.bfs_q.push(start);
            let mut head = 0usize;
            let mut total = 0u64;
            while head < scratch.bfs_q.len() {
                let u = scratch.bfs_q[head];
                head += 1;
                total += scratch.long_deg[lit_neg(u) as usize] as u64 + 1;
                let alen = scratch.big_adj[u as usize].len();
                for j in 0..alen {
                    let w = scratch.big_adj[u as usize][j];
                    let wi = w as usize;
                    if scratch.vis[wi] != ep {
                        scratch.vis[wi] = ep;
                        scratch.bfs_q.push(w);
                    }
                }
            }
            total
        }

        let mut best_var = 0usize;
        let mut best_prod = 0u128;
        let mut best_sum = 0u64;
        let mut best_first_lit: Lit = 0;

        for v in 1..=n {
            let lp = lit_pos(v);
            let ln = lit_neg(lp);
            if scratch.lit_deg[lp as usize] == 0 && scratch.lit_deg[ln as usize] == 0 {
                continue;
            }
            let wp = big_weight(lp, scratch, num_lits);
            let wn = big_weight(ln, scratch, num_lits);
            let prod = (wp as u128) * (wn as u128);
            let sum = wp + wn;
            if prod > best_prod || (prod == best_prod && sum >= best_sum) {
                best_prod = prod;
                best_sum = sum;
                best_var = v;
                best_first_lit = if heavy_first {
                    if wp >= wn { lp } else { ln }
                } else if wn < wp {
                    ln
                } else {
                    lp
                };
            }
        }
        if best_var == 0 {
            return None;
        }
        return Some(SplitPlan {
            clause_len: 2,
            branches: vec![
                (vec![best_first_lit], 0.5),
                (vec![lit_neg(best_first_lit)], 0.5),
            ],
            pruned_mass: 0.0,
            is_cut_split: false,
        });
    }

    if min_len == 3 {
        let mut best_perm = [0u32; 3];
        let mut best_score = 0u128;
        let mut found = false;
        for cid in 0..m {
            let cl = formula.clause(cid);
            if cl.len() != 3 {
                continue;
            }
            let (l0, l1, l2) = (cl[0], cl[1], cl[2]);
            let perms: [[Lit; 3]; 6] = [
                [l0, l1, l2],
                [l0, l2, l1],
                [l1, l0, l2],
                [l1, l2, l0],
                [l2, l0, l1],
                [l2, l1, l0],
            ];
            for p in perms {
                let p1 = scratch.long_deg[lit_neg(p[0]) as usize] as u128 + 1;
                let p2 = scratch.long_deg[p[0] as usize] as u128
                    + scratch.long_deg[lit_neg(p[1]) as usize] as u128
                    + 1;
                let p3 = scratch.long_deg[p[0] as usize] as u128
                    + scratch.long_deg[p[1] as usize] as u128
                    + scratch.long_deg[lit_neg(p[2]) as usize] as u128
                    + 1;
                let sc = p1 * p1 * p2 * p3;
                if !found || sc >= best_score {
                    found = true;
                    best_score = sc;
                    best_perm = p;
                }
            }
        }
        if !found {
            return None;
        }
        return Some(emit_ms_plan(&best_perm));
    }

    pick_split_ms_weighted(formula, scratch, false)
}

#[derive(Clone, Copy, Default)]
struct UpProbeRes {
    conflict: bool,
    units: u64,
    weld_score: u64,
}

/// Strictly read-only, zero-mutation Unit Propagation probe inside `SplitScratch`
/// for pure-`&Formula` `SplitRule::UpBig` scoring.
fn eval_up_readonly(formula: &Formula, start: Lit, scratch: &mut SplitScratch) -> UpProbeRes {
    let m = formula.num_clauses();
    let ep = scratch.next_cid_ep(m);
    scratch.up_trail.clear();

    let mut res = UpProbeRes::default();

    let v0 = lit_var(start);
    let s0 = if lit_is_neg(start) { -1i8 } else { 1i8 };
    scratch.up_val[v0] = s0;
    scratch.up_trail.push(start);

    let mut head = 0usize;
    'prop: while head < scratch.up_trail.len() {
        let u = scratch.up_trail[head];
        head += 1;

        // 1) Binary implication closure edges `u -> w`
        let blen = scratch.big_adj[u as usize].len();
        for j in 0..blen {
            let w = scratch.big_adj[u as usize][j];
            let wv = lit_var(w);
            let ws = if lit_is_neg(w) { -1i8 } else { 1i8 };
            let cur = scratch.up_val[wv];
            if cur == 0 {
                scratch.up_val[wv] = ws;
                scratch.up_trail.push(w);
            } else if cur != ws {
                res.conflict = true;
                break 'prop;
            }
        }

        // 2) Long clauses (`len >= 3`) containing `~u`
        let neg_u = lit_neg(u) as usize;
        let olen = scratch.occ3[neg_u].len();
        for j in 0..olen {
            let cid = scratch.occ3[neg_u][j] as usize;
            let cl = formula.clause(cid);
            let mut sat = false;
            let mut unass = 0u32;
            let mut r0: Lit = 0;
            let mut r1: Lit = 0;
            for &l in cl {
                let lv = lit_var(l);
                let ls = if lit_is_neg(l) { -1i8 } else { 1i8 };
                let cur = scratch.up_val[lv];
                if cur == ls {
                    sat = true;
                    break;
                } else if cur == 0 {
                    if unass == 0 {
                        r0 = l;
                    } else if unass == 1 {
                        r1 = l;
                    }
                    unass += 1;
                    if unass > 2 {
                        break;
                    }
                }
            }
            if sat {
                continue;
            }
            match unass {
                0 => {
                    res.conflict = true;
                    break 'prop;
                }
                1 => {
                    let rv = lit_var(r0);
                    let rs = if lit_is_neg(r0) { -1i8 } else { 1i8 };
                    scratch.up_val[rv] = rs;
                    scratch.up_trail.push(r0);
                }
                2 => {
                    if scratch.cid_mark[cid] != ep {
                        scratch.cid_mark[cid] = ep;
                        let d = scratch.lit_deg[lit_neg(r0) as usize] as u64
                            + scratch.lit_deg[lit_neg(r1) as usize] as u64
                            + 8;
                        let br0 = scratch.big_reach[r0 as usize] as u64;
                        let br1 = scratch.big_reach[r1 as usize] as u64;
                        let w = (br0 * br1).min(4096) * 4 + d;
                        res.weld_score = res.weld_score.saturating_add(w);
                    }
                }
                _ => {}
            }
        }
    }

    res.units = scratch.up_trail.len() as u64;
    for &l in &scratch.up_trail {
        scratch.up_val[lit_var(l)] = 0;
    }
    res
}

/// Pure-`&Formula` Read-Only UP + BIG-Welding + Asymmetric-Polarity Splitter (`SplitRule::UpBig`, v28 default).
///
/// Strictly behind the `reduce`/`split` firewall (reads ONLY `&Formula`, mutates ONLY `&mut SplitScratch`):
/// 1. 1-Separator Tarjan articulation-vertex priority (`min_side >= 4`) guarantees Step 4 AND-factoring.
/// 2. Pre-filters active variables via static Full-BIG 2-hop percolation (`w(+v) * w(-v)`) to the top-32 candidates.
/// 3. Runs read-only Unit Propagation (`eval_up_readonly`) on both polarities of each candidate, scoring
///    exact `3 -> 1` UP cascades (`64 * (units - 1)`), BIG-welding transitive gain (`|BIG(r0)| * |BIG(r1)|`)
///    on newly created binaries, and child core shrinkage (`/ rem_vars`), maximizing `score(+v) * score(-v)`.
/// 4. Orders branches with asymmetric heavy-first polarity (`max/min >= 1.5x` -> heavier polarity first
///    to trigger AMO/CSP collapse; balanced -> lighter polarity first).
/// 5. Always emits an unconditionally sound disjoint `[first] / [~first]` partition (delegates `min_len >= 4`
///    to `pick_split_ms_weighted`).
fn pick_split_up_big(formula: &Formula, scratch: &mut SplitScratch) -> Option<SplitPlan> {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    if m == 0 {
        return None;
    }
    scratch.ensure_vars(n);
    let num_lits = (n + 1) * 2;
    scratch.lit_deg[..num_lits].fill(0);
    scratch.long_deg[..num_lits].fill(0);
    for l in 2..num_lits {
        scratch.big_adj[l].clear();
    }

    let mut min_len = usize::MAX;
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        if cl.len() < min_len {
            min_len = cl.len();
        }
        if cl.len() == 2 {
            let (a, b) = (cl[0], cl[1]);
            scratch.big_adj[lit_neg(a) as usize].push(b);
            scratch.big_adj[lit_neg(b) as usize].push(a);
            scratch.lit_deg[a as usize] = scratch.lit_deg[a as usize].saturating_add(16);
            scratch.lit_deg[b as usize] = scratch.lit_deg[b as usize].saturating_add(16);
        } else {
            let w: u32 = if cl.len() == 3 { 4 } else { 1 };
            for &l in cl {
                scratch.lit_deg[l as usize] = scratch.lit_deg[l as usize].saturating_add(w);
            }
        }
    }
    if min_len == usize::MAX {
        return None;
    }

    // 1-Separator Tarjan articulation-vertex priority (identical to BigMs).
    if n >= 9 {
        scratch.art.compute_cut_balance(formula);
        let mut best_cut_v = 0usize;
        let mut best_cut_key = (0u32, 0u32);
        for v in 1..=n {
            let ms = scratch.art.min_side(v);
            if ms >= 4 {
                let lp = lit_pos(v);
                let deg = scratch.lit_deg[lp as usize]
                    .saturating_add(scratch.lit_deg[lit_neg(lp) as usize]);
                let key = (ms, deg);
                if key > best_cut_key {
                    best_cut_key = key;
                    best_cut_v = v;
                }
            }
        }
        if best_cut_v != 0 {
            let lp = lit_pos(best_cut_v);
            let ln = lit_neg(lp);
            let first = if scratch.lit_deg[lp as usize] >= scratch.lit_deg[ln as usize] {
                lp
            } else {
                ln
            };
            return Some(SplitPlan {
                clause_len: 1,
                branches: vec![(vec![first], 0.5), (vec![lit_neg(first)], 0.5)],
                pruned_mass: 0.0,
                is_cut_split: true,
            });
        }
    }

    if min_len >= 4 {
        return pick_split_ms_weighted(formula, scratch, false);
    }

    let mut active_vars = 0usize;
    for v in 1..=n {
        let lp = lit_pos(v);
        if scratch.lit_deg[lp as usize] > 0 || scratch.lit_deg[lit_neg(lp) as usize] > 0 {
            active_vars += 1;
        }
    }

    // Precompute `big_reach[l] = |BIG(l)|` for BIG-welding transitive gain on new binaries.
    if scratch.big_reach.len() < num_lits {
        scratch.big_reach.resize(num_lits, 1);
    }
    scratch.big_reach[..num_lits].fill(1);
    if min_len == 2 {
        for l in 2..num_lits {
            if scratch.big_adj[l].is_empty() {
                continue;
            }
            let ep = scratch.next_ep(num_lits);
            scratch.bfs_q.clear();
            scratch.vis[l] = ep;
            scratch.bfs_q.push(l as Lit);
            let mut head = 0usize;
            while head < scratch.bfs_q.len() {
                let u = scratch.bfs_q[head];
                head += 1;
                let alen = scratch.big_adj[u as usize].len();
                for j in 0..alen {
                    let w = scratch.big_adj[u as usize][j];
                    let wi = w as usize;
                    if scratch.vis[wi] != ep {
                        scratch.vis[wi] = ep;
                        scratch.bfs_q.push(w);
                    }
                }
            }
            scratch.big_reach[l] = scratch.bfs_q.len() as u32;
        }
    }

    // Static O(L) 2-hop percolation weights for top-32 candidate pre-filtering.
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.len() == 3 {
            let (a, b, c) = (cl[0], cl[1], cl[2]);
            let da = scratch.lit_deg[lit_neg(a) as usize];
            let db = scratch.lit_deg[lit_neg(b) as usize];
            let dc = scratch.lit_deg[lit_neg(c) as usize];
            scratch.long_deg[a as usize] = scratch.long_deg[a as usize].saturating_add(db + dc + 4);
            scratch.long_deg[b as usize] = scratch.long_deg[b as usize].saturating_add(da + dc + 4);
            scratch.long_deg[c as usize] = scratch.long_deg[c as usize].saturating_add(da + db + 4);
        } else if cl.len() >= 4 {
            for &l in cl {
                scratch.long_deg[l as usize] = scratch.long_deg[l as usize].saturating_add(1);
            }
        }
    }

    #[inline]
    fn big_prefilter_weight(start: Lit, scratch: &mut SplitScratch, num_lits: usize) -> u64 {
        if scratch.big_adj[start as usize].is_empty() {
            return scratch.long_deg[lit_neg(start) as usize] as u64 + 1;
        }
        let ep = scratch.next_ep(num_lits);
        scratch.bfs_q.clear();
        scratch.vis[start as usize] = ep;
        scratch.bfs_q.push(start);
        let mut head = 0usize;
        let mut total = 0u64;
        while head < scratch.bfs_q.len() {
            let u = scratch.bfs_q[head];
            head += 1;
            total = total.saturating_add(scratch.long_deg[lit_neg(u) as usize] as u64 + 1);
            let alen = scratch.big_adj[u as usize].len();
            for j in 0..alen {
                let w = scratch.big_adj[u as usize][j];
                let wi = w as usize;
                if scratch.vis[wi] != ep {
                    scratch.vis[wi] = ep;
                    scratch.bfs_q.push(w);
                }
            }
        }
        total
    }

    scratch.cands.clear();
    for v in 1..=n {
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        if scratch.lit_deg[lp as usize] == 0 && scratch.lit_deg[ln as usize] == 0 {
            continue;
        }
        let wp = big_prefilter_weight(lp, scratch, num_lits);
        let wn = big_prefilter_weight(ln, scratch, num_lits);
        scratch.cands.push(((wp as u128) * (wn as u128), v));
    }
    if scratch.cands.is_empty() {
        return None;
    }
    scratch.cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    let k_lim = scratch.cands.len().min(32);

    // Build read-only occurrence lists for `len >= 3` clauses inside `SplitScratch`.
    if scratch.occ3.len() < num_lits {
        scratch.occ3.resize_with(num_lits, Vec::new);
    }
    for l in 2..num_lits {
        scratch.occ3[l].clear();
    }
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.len() >= 3 {
            let c32 = cid as u32;
            for &l in cl {
                scratch.occ3[l as usize].push(c32);
            }
        }
    }
    if scratch.up_val.len() <= n {
        scratch.up_val.resize(n + 1, 0);
    }

    let mut best_var = 0usize;
    let mut best_prod = 0u128;
    let mut best_sum = 0u64;
    let mut best_first_lit: Lit = 0;

    for idx in 0..k_lim {
        let v = scratch.cands[idx].1;
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        let rp = eval_up_readonly(formula, lp, scratch);
        let rn = eval_up_readonly(formula, ln, scratch);

        let score_side = |r: UpProbeRes| -> u64 {
            if r.conflict {
                return 1u64 << 36;
            }
            let extra_u = r.units.saturating_sub(1);
            let rem_vars = (active_vars as u64).saturating_sub(r.units).max(1);
            let base = r
                .weld_score
                .saturating_add(extra_u.saturating_mul(64))
                .saturating_add(1);
            (base.saturating_mul(1024) / rem_vars).saturating_add(1)
        };

        let sp = score_side(rp);
        let sn = score_side(rn);
        let prod = (sp as u128) * (sn as u128);
        let sum = sp.saturating_add(sn);
        if prod > best_prod || (prod == best_prod && sum >= best_sum) {
            best_prod = prod;
            best_sum = sum;
            best_var = v;
            best_first_lit = if rp.conflict && !rn.conflict {
                ln
            } else if rn.conflict && !rp.conflict {
                lp
            } else {
                // Asymmetric heavy-first polarity: when one polarity is >= 1.5x stronger
                // (one-hot / AMO / CSP signature), assign it first; when balanced, lighter first.
                let (hi, lo, hi_lit, lo_lit) = if sp >= sn {
                    (sp, sn, lp, ln)
                } else {
                    (sn, sp, ln, lp)
                };
                if hi.saturating_mul(2) >= lo.saturating_mul(3) {
                    hi_lit
                } else {
                    lo_lit
                }
            };
        }
    }

    if best_var == 0 {
        return None;
    }
    Some(SplitPlan {
        clause_len: min_len,
        branches: vec![
            (vec![best_first_lit], 0.5),
            (vec![lit_neg(best_first_lit)], 0.5),
        ],
        pruned_mass: 0.0,
        is_cut_split: false,
    })
}

/// Shared 1-separator Tarjan articulation-vertex priority behind the `&Formula` firewall.
fn try_articulation_cut_split(formula: &Formula, scratch: &mut SplitScratch) -> Option<SplitPlan> {
    let n = formula.num_vars;
    if n < 9 {
        return None;
    }
    scratch.art.compute_cut_balance(formula);
    let mut best_cut_v = 0usize;
    let mut best_cut_key = (0u32, 0u32);
    for v in 1..=n {
        let ms = scratch.art.min_side(v);
        if ms >= 4 {
            let lp = lit_pos(v);
            let deg = scratch.lit_deg[lp as usize]
                .saturating_add(scratch.lit_deg[lit_neg(lp) as usize]);
            let key = (ms, deg);
            if key > best_cut_key {
                best_cut_key = key;
                best_cut_v = v;
            }
        }
    }
    if best_cut_v == 0 {
        return None;
    }
    let lp = lit_pos(best_cut_v);
    let ln = lit_neg(lp);
    let first = if scratch.lit_deg[lp as usize] >= scratch.lit_deg[ln as usize] {
        lp
    } else {
        ln
    };
    Some(SplitPlan {
        clause_len: 1,
        branches: vec![(vec![first], 0.5), (vec![lit_neg(first)], 0.5)],
        pruned_mass: 0.0,
        is_cut_split: true,
    })
}

/// Prepares common graph, BIG, bitset reachability, and degree structures in `SplitScratch`
/// for `SpCube4`, `SpTau4`, and `Beam2Tau4`. Returns `(min_len, active_vars, m2, use_bits, words)`.
fn prep_percolation_scratch(
    formula: &Formula,
    scratch: &mut SplitScratch,
) -> Option<(usize, usize, usize, bool, usize)> {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    if m == 0 {
        return None;
    }
    scratch.ensure_vars(n);
    let num_lits = (n + 1) * 2;
    scratch.lit_deg[..num_lits].fill(0);
    scratch.long_deg[..num_lits].fill(0);
    if scratch.bin_lit_deg.len() < num_lits {
        scratch.bin_lit_deg.resize(num_lits, 0);
    }
    scratch.bin_lit_deg[..num_lits].fill(0);
    if scratch.occ3.len() < num_lits {
        scratch.occ3.resize_with(num_lits, Vec::new);
    }
    for l in 2..num_lits {
        scratch.big_adj[l].clear();
        scratch.occ3[l].clear();
    }
    if scratch.in_nucleus.len() <= n {
        scratch.in_nucleus.resize(n + 1, 0);
    }
    scratch.in_nucleus[..=n].fill(0);
    if scratch.up_val.len() <= n {
        scratch.up_val.resize(n + 1, 0);
    }
    scratch.up_val[..=n].fill(0);

    let mut min_len = usize::MAX;
    let mut m2 = 0usize;
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        if cl.len() < min_len {
            min_len = cl.len();
        }
        if cl.len() == 2 {
            m2 += 1;
            let (a, b) = (cl[0], cl[1]);
            scratch.big_adj[lit_neg(a) as usize].push(b);
            scratch.big_adj[lit_neg(b) as usize].push(a);
            scratch.bin_lit_deg[a as usize] = scratch.bin_lit_deg[a as usize].saturating_add(1);
            scratch.bin_lit_deg[b as usize] = scratch.bin_lit_deg[b as usize].saturating_add(1);
            scratch.in_nucleus[lit_var(a)] = 1;
            scratch.in_nucleus[lit_var(b)] = 1;
            scratch.lit_deg[a as usize] = scratch.lit_deg[a as usize].saturating_add(16);
            scratch.lit_deg[b as usize] = scratch.lit_deg[b as usize].saturating_add(16);
        } else {
            let c32 = cid as u32;
            let w: u32 = if cl.len() == 3 { 4 } else { 1 };
            for &l in cl {
                scratch.lit_deg[l as usize] = scratch.lit_deg[l as usize].saturating_add(w);
                scratch.long_deg[l as usize] = scratch.long_deg[l as usize].saturating_add(w);
                scratch.occ3[l as usize].push(c32);
            }
        }
    }
    if min_len == usize::MAX {
        return None;
    }

    let mut active_vars = 0usize;
    for v in 1..=n {
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        if scratch.lit_deg[lp as usize] > 0 || scratch.lit_deg[ln as usize] > 0 {
            active_vars += 1;
        }
    }

    // Precompute 8-word bitset BIG transitive closure (`reach_bits`) when `m2 > 0 && num_lits <= 512`.
    let use_bits = m2 > 0 && num_lits <= 512;
    let words = (num_lits + 63) >> 6;
    if use_bits {
        if scratch.reach_bits.len() < num_lits {
            scratch.reach_bits.resize(num_lits, [0u64; 8]);
        }
        for l in 2..num_lits {
            let mut bits = [0u64; 8];
            bits[l >> 6] |= 1u64 << (l & 63);
            if !scratch.big_adj[l].is_empty() {
                let ep = scratch.next_ep(num_lits);
                scratch.bfs_q.clear();
                scratch.vis[l] = ep;
                scratch.bfs_q.push(l as Lit);
                let mut head = 0usize;
                while head < scratch.bfs_q.len() {
                    let u = scratch.bfs_q[head];
                    head += 1;
                    let alen = scratch.big_adj[u as usize].len();
                    for j in 0..alen {
                        let w = scratch.big_adj[u as usize][j];
                        let wi = w as usize;
                        if scratch.vis[wi] != ep {
                            scratch.vis[wi] = ep;
                            bits[wi >> 6] |= 1u64 << (wi & 63);
                            scratch.bfs_q.push(w);
                        }
                    }
                }
            }
            scratch.reach_bits[l] = bits;
        }
    }

    Some((min_len, active_vars, m2, use_bits, words))
}

/// Exact 2-branch Newton Kullmann effective reduction: solves `e^{-a y} + e^{-b y} = 1`
/// and returns `ln(2) / y` (higher = smaller asymptotic branching tree).
#[inline]
fn kullmann_eff_red(a: f64, b: f64) -> f64 {
    let da = a.max(0.05);
    let db = b.max(0.05);
    let mut y = std::f64::consts::LN_2 * 2.0 / (da + db);
    for _ in 0..5 {
        let ea = (-da * y).exp();
        let eb = (-db * y).exp();
        let g = ea + eb - 1.0;
        let gp = -da * ea - db * eb;
        if gp.abs() < 1e-18 {
            break;
        }
        y = (y - g / gp).max(1e-7);
    }
    std::f64::consts::LN_2 / y
}

/// Exact 4-leaf Newton Kullmann effective reduction: solves `sum_{i=0..4} e^{-d_i y} = 1`
/// across the 4 depth-2 grandchildren `[x, y_0], [x, ~y_0], [~x, y_1], [~x, ~y_1]`
/// and returns `2 * ln(2) / y` (exact per-ply effective reduction rate).
#[inline]
fn kullmann_eff_red4(d0: f64, d1: f64, d2: f64, d3: f64) -> f64 {
    let a = d0.max(0.05);
    let b = d1.max(0.05);
    let c = d2.max(0.05);
    let d = d3.max(0.05);
    let mut y = 2.0 * std::f64::consts::LN_2 * 4.0 / (a + b + c + d);
    for _ in 0..6 {
        let ea = (-a * y).exp();
        let eb = (-b * y).exp();
        let ec = (-c * y).exp();
        let ed = (-d * y).exp();
        let g = ea + eb + ec + ed - 1.0;
        let gp = -a * ea - b * eb - c * ec - d * ed;
        if gp.abs() < 1e-18 {
            break;
        }
        y = (y - g / gp).max(1e-7);
    }
    (2.0 * std::f64::consts::LN_2) / y
}

/// Populates `scratch.big_reach[l] = |BIG(l)|` using `reach_bits` popcounts when available,
/// or BFS over `big_adj` when `m2 > 0`.
fn fill_big_reach(
    scratch: &mut SplitScratch,
    num_lits: usize,
    m2: usize,
    use_bits: bool,
    words: usize,
) {
    if scratch.big_reach.len() < num_lits {
        scratch.big_reach.resize(num_lits, 1);
    }
    scratch.big_reach[..num_lits].fill(1);
    if use_bits {
        for l in 2..num_lits {
            let mut cnt = 0u32;
            let bits = scratch.reach_bits[l];
            for k in 0..words {
                cnt += bits[k].count_ones();
            }
            scratch.big_reach[l] = cnt.max(1);
        }
    } else if m2 > 0 {
        for l in 2..num_lits {
            if scratch.big_adj[l].is_empty() {
                continue;
            }
            let ep = scratch.next_ep(num_lits);
            scratch.bfs_q.clear();
            scratch.vis[l] = ep;
            scratch.bfs_q.push(l as Lit);
            let mut head = 0usize;
            while head < scratch.bfs_q.len() {
                let u = scratch.bfs_q[head];
                head += 1;
                let alen = scratch.big_adj[u as usize].len();
                for j in 0..alen {
                    let w = scratch.big_adj[u as usize][j];
                    let wi = w as usize;
                    if scratch.vis[wi] != ep {
                        scratch.vis[wi] = ep;
                        scratch.bfs_q.push(w);
                    }
                }
            }
            scratch.big_reach[l] = scratch.bfs_q.len() as u32;
        }
    }
}

/// Emits an exact disjoint 4-way or asymmetric 3-branch literal cube partition directly from
/// a 2-ply beam winner `(x0, y0, y1)` when binary density is subcritical (`m2 * 4 < active_vars`).
///
/// Soundness invariant: `x1 = ~x0`, `lit_var(y0) != lit_var(x0)`, `lit_var(y1) != lit_var(x1)`,
/// so all branch cubes are mutually exclusive and cover 100% of the assignment space
/// (`0.25 * 4 = 1.0` or `0.5 + 0.25 + 0.25 = 1.0`).
#[allow(clippy::too_many_arguments)]
fn try_emit_cube4_or_asym(
    min_len: usize,
    active_vars: usize,
    m2: usize,
    x0: Lit,
    y0: Lit,
    y1: Lit,
    s0: f64,
    s1: f64,
    conf0: bool,
    conf1: bool,
) -> Option<SplitPlan> {
    if active_vars < 8 || m2 * 4 >= active_vars || conf0 || conf1 || y0 == 0 || y1 == 0 {
        return None;
    }
    let x1 = lit_neg(x0);
    if lit_var(y0) == lit_var(x0) || lit_var(y1) == lit_var(x1) {
        return None;
    }
    // Intermediate band (`1/8 <= m2/n < 1/4`): if one ply-1 side is already significantly stronger,
    // let that strong side trigger `REDUCE` immediately (`0.5` mass) while double-jumping the weak side.
    if m2 * 8 >= active_vars {
        if s0 >= 1.35 * s1 {
            return Some(SplitPlan {
                clause_len: min_len,
                branches: vec![
                    (vec![x0], 0.5),
                    (vec![x1, y1], 0.25),
                    (vec![x1, lit_neg(y1)], 0.25),
                ],
                pruned_mass: 0.0,
                is_cut_split: false,
            });
        } else if s1 >= 1.35 * s0 {
            return Some(SplitPlan {
                clause_len: min_len,
                branches: vec![
                    (vec![x0, y0], 0.25),
                    (vec![x0, lit_neg(y0)], 0.25),
                    (vec![x1], 0.5),
                ],
                pruned_mass: 0.0,
                is_cut_split: false,
            });
        }
    }
    Some(SplitPlan {
        clause_len: min_len,
        branches: vec![
            (vec![x0, y0], 0.25),
            (vec![x0, lit_neg(y0)], 0.25),
            (vec![x1, y1], 0.25),
            (vec![x1, lit_neg(y1)], 0.25),
        ],
        pruned_mass: 0.0,
        is_cut_split: false,
    })
}

#[derive(Clone, Copy, Default)]
struct UpDilRes {
    conflict: bool,
    units: usize,
    els_collapses: usize,
    weld_score: u64,
}

/// Fast 2-ply-capable read-only `UpBig` + 8-word bitset BIG dilemma probe inside `SplitScratch`.
#[allow(clippy::too_many_arguments)]
fn eval_up_dilemma2(
    formula: &Formula,
    start: Lit,
    scratch: &mut SplitScratch,
    base_trail_len: usize,
    ply1_ep: u32,
    use_bits: bool,
    words: usize,
    use_ply1_bins: bool,
    record_ply1: bool,
) -> (UpDilRes, u32) {
    let m = formula.num_clauses();
    let num_lits = (formula.num_vars + 1) * 2;
    let ep = if use_ply1_bins {
        scratch.next_cid_ep2(m)
    } else {
        scratch.next_cid_ep(m)
    };
    scratch.up_trail.truncate(base_trail_len);

    let mut res = UpDilRes::default();
    let v0 = lit_var(start);
    let s0 = if lit_is_neg(start) { -1i8 } else { 1i8 };
    let cur0 = scratch.up_val[v0];
    if cur0 != 0 {
        if cur0 != s0 {
            res.conflict = true;
        }
        return (res, ep);
    }
    scratch.up_val[v0] = s0;
    scratch.up_trail.push(start);

    let mut head = base_trail_len;
    'prop: while head < scratch.up_trail.len() {
        let u = scratch.up_trail[head];
        head += 1;
        let u_idx = u as usize;
        let neg_u = lit_neg(u) as usize;

        let blen = scratch.big_adj[u_idx].len();
        for j in 0..blen {
            let w = scratch.big_adj[u_idx][j];
            let wv = lit_var(w);
            let ws = if lit_is_neg(w) { -1i8 } else { 1i8 };
            let cur = scratch.up_val[wv];
            if cur == 0 {
                scratch.up_val[wv] = ws;
                scratch.up_trail.push(w);
            } else if cur != ws {
                res.conflict = true;
                break 'prop;
            }
        }

        if use_ply1_bins {
            let dlen = scratch.ply1_bin_adj[u_idx].len();
            for j in 0..dlen {
                let w = scratch.ply1_bin_adj[u_idx][j];
                let wv = lit_var(w);
                let ws = if lit_is_neg(w) { -1i8 } else { 1i8 };
                let cur = scratch.up_val[wv];
                if cur == 0 {
                    scratch.up_val[wv] = ws;
                    scratch.up_trail.push(w);
                } else if cur != ws {
                    res.conflict = true;
                    break 'prop;
                }
            }
        }

        let olen = scratch.occ3[neg_u].len();
        for j in 0..olen {
            let cid = scratch.occ3[neg_u][j] as usize;
            let cl = formula.clause(cid);
            let mut sat = false;
            let mut unass = 0u32;
            let mut r0: Lit = 0;
            let mut r1: Lit = 0;
            for &l in cl {
                let lv = lit_var(l);
                let ls = if lit_is_neg(l) { -1i8 } else { 1i8 };
                let cur = scratch.up_val[lv];
                if cur == ls {
                    sat = true;
                    break;
                } else if cur == 0 {
                    if unass == 0 {
                        r0 = l;
                    } else if unass == 1 {
                        r1 = l;
                    }
                    unass += 1;
                    if unass > 2 {
                        break;
                    }
                }
            }
            if sat {
                continue;
            }
            match unass {
                0 => {
                    res.conflict = true;
                    break 'prop;
                }
                1 => {
                    let rv = lit_var(r0);
                    let rs = if lit_is_neg(r0) { -1i8 } else { 1i8 };
                    scratch.up_val[rv] = rs;
                    scratch.up_trail.push(r0);
                }
                2 => {
                    let already = if use_ply1_bins {
                        scratch.cid_mark[cid] == ply1_ep || scratch.cid_mark2[cid] == ep
                    } else {
                        scratch.cid_mark[cid] == ep
                    };
                    if !already {
                        if use_ply1_bins {
                            scratch.cid_mark2[cid] = ep;
                        } else {
                            scratch.cid_mark[cid] = ep;
                        }
                        let d = (scratch.lit_deg[lit_neg(r0) as usize] as u64)
                            + (scratch.lit_deg[lit_neg(r1) as usize] as u64)
                            + 8;
                        let br0 = scratch.big_reach[r0 as usize] as u64;
                        let br1 = scratch.big_reach[r1 as usize] as u64;
                        res.weld_score = res
                            .weld_score
                            .saturating_add((br0 * br1).min(4096) * 4 + d);

                        if record_ply1 {
                            let nr0 = lit_neg(r0) as usize;
                            let nr1 = lit_neg(r1) as usize;
                            if scratch.ply1_bin_adj[nr0].is_empty() {
                                scratch.ply1_touched.push(nr0 as Lit);
                            }
                            scratch.ply1_bin_adj[nr0].push(r1);
                            if scratch.ply1_bin_adj[nr1].is_empty() {
                                scratch.ply1_touched.push(nr1 as Lit);
                            }
                            scratch.ply1_bin_adj[nr1].push(r0);
                            let v0 = lit_var(r0);
                            let v1 = lit_var(r1);
                            if scratch.ply1_nuc_deg[v0] == 0 {
                                scratch.ply1_nuc_vars.push(v0);
                            }
                            scratch.ply1_nuc_deg[v0] = scratch.ply1_nuc_deg[v0].saturating_add(1);
                            if scratch.ply1_nuc_deg[v1] == 0 {
                                scratch.ply1_nuc_vars.push(v1);
                            }
                            scratch.ply1_nuc_deg[v1] = scratch.ply1_nuc_deg[v1].saturating_add(1);
                        }

                        if use_bits {
                            let r0_bits = scratch.reach_bits[r0 as usize];
                            let r1_bits = scratch.reach_bits[r1 as usize];
                            let nr1 = lit_neg(r1) as usize;
                            if ((r0_bits[nr1 >> 6] >> (nr1 & 63)) & 1) != 0 {
                                res.els_collapses += 1;
                            }
                            for k in 0..words {
                                let mut common = r0_bits[k] & r1_bits[k];
                                while common != 0 {
                                    let bit = common.trailing_zeros() as usize;
                                    common &= common - 1;
                                    let w = ((k << 6) | bit) as Lit;
                                    if (w as usize) < 2 || (w as usize) >= num_lits {
                                        continue;
                                    }
                                    let wv = lit_var(w);
                                    let ws = if lit_is_neg(w) { -1i8 } else { 1i8 };
                                    let cur = scratch.up_val[wv];
                                    if cur == 0 {
                                        scratch.up_val[wv] = ws;
                                        scratch.up_trail.push(w);
                                    } else if cur != ws {
                                        res.conflict = true;
                                        break 'prop;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    res.units = scratch.up_trail.len().saturating_sub(base_trail_len);
    if !record_ply1 {
        for &l in &scratch.up_trail[base_trail_len..] {
            scratch.up_val[lit_var(l)] = 0;
        }
        scratch.up_trail.truncate(base_trail_len);
    }
    (res, ep)
}

/// Pure-`&Formula` `UpBig` + Bitset BIG Dilemma + `8x8` Shallow 2-Ply Beam scored by exact
/// 4-leaf Newton Kullmann-tau (`SplitRule::Beam2Tau4`).
fn pick_split_beam2_tau4(formula: &Formula, scratch: &mut SplitScratch) -> Option<SplitPlan> {
    let (min_len, active_vars, m2, use_bits, words) = prep_percolation_scratch(formula, scratch)?;

    if let Some(cut_plan) = try_articulation_cut_split(formula, scratch) {
        return Some(cut_plan);
    }
    if min_len >= 4 {
        return pick_split_ms_weighted(formula, scratch, false);
    }

    let n = formula.num_vars;
    let m = formula.num_clauses();
    let num_lits = (n + 1) * 2;
    fill_big_reach(scratch, num_lits, m2, use_bits, words);

    scratch.long_deg[..num_lits].fill(0);
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.len() == 3 {
            let (a, b, c) = (cl[0], cl[1], cl[2]);
            let da = scratch.lit_deg[lit_neg(a) as usize];
            let db = scratch.lit_deg[lit_neg(b) as usize];
            let dc = scratch.lit_deg[lit_neg(c) as usize];
            scratch.long_deg[a as usize] = scratch.long_deg[a as usize].saturating_add(db + dc + 4);
            scratch.long_deg[b as usize] = scratch.long_deg[b as usize].saturating_add(da + dc + 4);
            scratch.long_deg[c as usize] = scratch.long_deg[c as usize].saturating_add(da + db + 4);
        } else if cl.len() >= 4 {
            for &l in cl {
                scratch.long_deg[l as usize] = scratch.long_deg[l as usize].saturating_add(1);
            }
        }
    }

    scratch.cands.clear();
    for v in 1..=n {
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        if scratch.lit_deg[lp as usize] == 0 && scratch.lit_deg[ln as usize] == 0 {
            continue;
        }
        let pre_w = |start: Lit, sc: &mut SplitScratch| -> u64 {
            if sc.big_adj[start as usize].is_empty() {
                return sc.long_deg[lit_neg(start) as usize] as u64 + 1;
            }
            let ep = sc.next_ep(num_lits);
            sc.bfs_q.clear();
            sc.vis[start as usize] = ep;
            sc.bfs_q.push(start);
            let mut head = 0usize;
            let mut total = 0u64;
            while head < sc.bfs_q.len() {
                let u = sc.bfs_q[head];
                head += 1;
                total = total.saturating_add(sc.long_deg[lit_neg(u) as usize] as u64 + 1);
                let alen = sc.big_adj[u as usize].len();
                for j in 0..alen {
                    let w = sc.big_adj[u as usize][j];
                    let wi = w as usize;
                    if sc.vis[wi] != ep {
                        sc.vis[wi] = ep;
                        sc.bfs_q.push(w);
                    }
                }
            }
            total
        };
        let wp = pre_w(lp, scratch);
        let wn = pre_w(ln, scratch);
        scratch.cands.push(((wp as u128) * (wn as u128), v));
    }
    if scratch.cands.is_empty() {
        return None;
    }
    scratch.cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    let k_lim = scratch.cands.len().min(32);

    let score_side_up = |r: UpDilRes, base_n: usize| -> f64 {
        if r.conflict {
            return 1e12;
        }
        let eff_u = r.units + r.els_collapses;
        let extra_u = eff_u.saturating_sub(1) as f64;
        let rem_n = base_n.saturating_sub(eff_u).max(1) as f64;
        let base = (r.weld_score as f64) + extra_u * 64.0 + 1.0;
        (base * 1024.0 / rem_n) + 1.0
    };
    let to_tau_dim = |s: f64| -> f64 { (s / 64.0).ln_1p() };

    let mut best_var = 0usize;
    let mut best_score = -1.0f64;
    let mut best_sum = -1.0f64;
    let mut best_first_lit: Lit = 0;

    let want_beam = m2.saturating_mul(4) < active_vars;
    if want_beam {
        scratch.beam_cands.clear();
    }

    for idx in 0..k_lim {
        let v = scratch.cands[idx].1;
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        let (rp, _) = eval_up_dilemma2(formula, lp, scratch, 0, 0, use_bits, words, false, false);
        let (rn, _) = eval_up_dilemma2(formula, ln, scratch, 0, 0, use_bits, words, false, false);
        let sp = score_side_up(rp, active_vars);
        let sn = score_side_up(rn, active_vars);
        let sc = sp * sn;
        let sum = sp + sn;

        if want_beam {
            scratch.beam_cands.push((sc, v));
        }

        if sc > best_score || (sc == best_score && sum > best_sum) {
            best_score = sc;
            best_sum = sum;
            best_var = v;
            best_first_lit = if rp.conflict && !rn.conflict {
                ln
            } else if rn.conflict && !rp.conflict {
                lp
            } else if sp >= 1.5 * sn {
                lp
            } else if sn >= 1.5 * sp {
                ln
            } else if sp <= sn {
                lp
            } else {
                ln
            };
        }
    }

    if want_beam && best_score < 1e11 && scratch.beam_cands.len() >= 2 {
        scratch
            .beam_cands
            .sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
        let beam_k = scratch.beam_cands.len().min(8);

        if scratch.ply1_bin_adj.len() < num_lits {
            scratch.ply1_bin_adj.resize_with(num_lits, Vec::new);
        }
        if scratch.ply1_nuc_deg.len() <= n {
            scratch.ply1_nuc_deg.resize(n + 1, 0);
        }

        let mut beam_vars = [0usize; 8];
        for i in 0..beam_k {
            beam_vars[i] = scratch.beam_cands[i].1;
        }

        let mut b2_best_var = best_var;
        let mut b2_best_score = -1.0f64;
        let mut b2_best_first = best_first_lit;

        for bi in 0..beam_k {
            let v = beam_vars[bi];
            let lp = lit_pos(v);
            let ln = lit_neg(lp);
            let mut side_sc = [0.0f64; 2];
            let mut side_conf = [false; 2];
            let mut side_leaves = [[0.05f64; 2]; 2];

            for (si, &start_lit) in [lp, ln].iter().enumerate() {
                scratch.ply1_touched.clear();
                scratch.ply1_nuc_vars.clear();
                let (r1, ep1) =
                    eval_up_dilemma2(formula, start_lit, scratch, 0, 0, use_bits, words, false, true);
                let ply1_end = scratch.up_trail.len();

                if r1.conflict {
                    side_conf[si] = true;
                    side_sc[si] = 1e12;
                    side_leaves[si] = [100.0, 100.0];
                } else {
                    let s1 = score_side_up(r1, active_vars);
                    let ply1_n = active_vars.saturating_sub(r1.units + r1.els_collapses).max(1);

                    scratch.ply1_cands.clear();
                    for &nv in &scratch.ply1_nuc_vars {
                        if scratch.up_val[nv] == 0 {
                            let nlp = lit_pos(nv);
                            let nln = lit_neg(nlp);
                            let sc = (scratch.ply1_nuc_deg[nv] as u64) * 512
                                + (scratch.lit_deg[nlp as usize] as u64)
                                + (scratch.lit_deg[nln as usize] as u64);
                            scratch.ply1_cands.push((sc, nv));
                        }
                    }
                    for ci in 0..k_lim.min(8) {
                        let hv = scratch.cands[ci].1;
                        if scratch.up_val[hv] == 0 && scratch.ply1_nuc_deg[hv] == 0 {
                            let hlp = lit_pos(hv);
                            let hln = lit_neg(hlp);
                            let sc = (scratch.lit_deg[hlp as usize] as u64)
                                + (scratch.lit_deg[hln as usize] as u64);
                            scratch.ply1_cands.push((sc, hv));
                        }
                    }
                    scratch.ply1_cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
                    let inner_k = scratch.ply1_cands.len().min(8);
                    let mut inner_vars = [0usize; 8];
                    for ii in 0..inner_k {
                        inner_vars[ii] = scratch.ply1_cands[ii].1;
                    }

                    let d1 = to_tau_dim(s1);
                    let mut best_ply2 = 0.0f64;
                    let mut best_pair = [d1, d1];

                    for ii in 0..inner_k {
                        let w = inner_vars[ii];
                        let wp = lit_pos(w);
                        let wn = lit_neg(wp);
                        let (r2p, _) = eval_up_dilemma2(
                            formula, wp, scratch, ply1_end, ep1, use_bits, words, true, false,
                        );
                        let (r2n, _) = eval_up_dilemma2(
                            formula, wn, scratch, ply1_end, ep1, use_bits, words, true, false,
                        );
                        let s2p = score_side_up(r2p, ply1_n).min(1e7);
                        let s2n = score_side_up(r2n, ply1_n).min(1e7);
                        let d2p = to_tau_dim(s2p);
                        let d2n = to_tau_dim(s2n);
                        let eff = kullmann_eff_red(d1 + d2p, d1 + d2n);
                        if eff > best_ply2 {
                            best_ply2 = eff;
                            best_pair = [d1 + d2p, d1 + d2n];
                        }
                    }
                    side_leaves[si] = best_pair;
                    side_sc[si] = best_ply2.max(d1);
                }

                for &l in &scratch.up_trail {
                    scratch.up_val[lit_var(l)] = 0;
                }
                scratch.up_trail.clear();
                for &tl in &scratch.ply1_touched {
                    scratch.ply1_bin_adj[tl as usize].clear();
                }
                scratch.ply1_touched.clear();
                for &nv in &scratch.ply1_nuc_vars {
                    scratch.ply1_nuc_deg[nv] = 0;
                }
                scratch.ply1_nuc_vars.clear();
            }

            let total_sc = kullmann_eff_red4(
                side_leaves[0][0],
                side_leaves[0][1],
                side_leaves[1][0],
                side_leaves[1][1],
            );
            if total_sc > b2_best_score {
                b2_best_score = total_sc;
                b2_best_var = v;
                b2_best_first = if side_conf[0] && !side_conf[1] {
                    ln
                } else if side_conf[1] && !side_conf[0] {
                    lp
                } else if side_sc[0] >= 1.5 * side_sc[1] {
                    lp
                } else if side_sc[1] >= 1.5 * side_sc[0] {
                    ln
                } else if side_sc[0] <= side_sc[1] {
                    lp
                } else {
                    ln
                };
            }
        }
        best_var = b2_best_var;
        best_first_lit = b2_best_first;
    }

    if best_var == 0 {
        return None;
    }
    Some(SplitPlan {
        clause_len: min_len,
        branches: vec![
            (vec![best_first_lit], 0.5),
            (vec![lit_neg(best_first_lit)], 0.5),
        ],
        pruned_mass: 0.0,
        is_cut_split: false,
    })
}

/// Fast pure-product 1-RSB Survey Propagation (Braunstein-Mezard-Zecchina): zero `exp`/`ln`
/// in the inner clause loop. Populates `scratch.sp_pi[l]` (`Pi_l`), `scratch.sp_w[l]` (`-ln Pi_l`),
/// `scratch.sp_q_lit[l]` (SP forced-false marginal), and `scratch.sp_chi[l]` (2-hop SP susceptibility).
fn run_survey_prop(formula: &Formula, scratch: &mut SplitScratch, iters: usize, damp: f64) {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    let num_lits = (n + 1) * 2;
    let total_lits = formula.lit_slab.len();

    if scratch.sp_edge_u.len() < total_lits {
        scratch.sp_edge_u.resize(total_lits, 0.0);
    }
    if scratch.sp_w.len() < num_lits {
        scratch.sp_w.resize(num_lits, 1.0);
        scratch.sp_w_next.resize(num_lits, 1.0);
        scratch.sp_q_lit.resize(num_lits, 0.5);
        scratch.sp_chi.resize(num_lits, 0.0);
    }
    if scratch.sp_pi.len() < num_lits {
        scratch.sp_pi.resize(num_lits, 1.0);
    }
    scratch.sp_w[..num_lits].fill(1.0);
    scratch.sp_chi[..num_lits].fill(0.0);

    for &u in &formula.unit_lits {
        if (u as usize) < num_lits {
            scratch.sp_w[u as usize] = 1e-6;
        }
    }

    // Deterministic symmetry-breaking positive initialization (`eta = 0` is a trivial fixed point).
    for cid in 0..m {
        let s = formula.clause_offs[cid] as usize;
        let e = formula.clause_offs[cid + 1] as usize;
        let len = e.saturating_sub(s);
        if len < 2 {
            continue;
        }
        let base_eta = if len == 2 {
            0.35
        } else if len == 3 {
            0.16
        } else {
            0.05
        };
        for p in s..e {
            let jit = (((p.wrapping_mul(2654435761)) & 15) as f64) * 0.005;
            let eta0 = (base_eta + jit).min(0.95);
            scratch.sp_edge_u[p] = eta0;
            let l = formula.lit_slab[p] as usize;
            scratch.sp_w[l] = (scratch.sp_w[l] * (1.0 - eta0)).max(1e-8);
        }
    }

    for _iter in 0..iters {
        scratch.sp_w_next[..num_lits].fill(1.0);
        for &u in &formula.unit_lits {
            if (u as usize) < num_lits {
                scratch.sp_w_next[u as usize] = 1e-6;
            }
        }
        for cid in 0..m {
            let s = formula.clause_offs[cid] as usize;
            let e = formula.clause_offs[cid + 1] as usize;
            let len = e.saturating_sub(s);
            if len < 2 {
                continue;
            }
            if scratch.sp_q_buf.len() < len {
                scratch.sp_q_buf.resize(len, 0.25);
            }
            for k in 0..len {
                let p = s + k;
                let l = formula.lit_slab[p];
                let eta_old = scratch.sp_edge_u[p].min(0.999);
                let pi_self = (scratch.sp_w[l as usize] / (1.0 - eta_old)).min(1.0);
                let pi_opp = scratch.sp_w[lit_neg(l) as usize];
                let w_bad = (1.0 - pi_opp) * pi_self;
                let denom = pi_opp + pi_self - pi_opp * pi_self + 1e-12;
                scratch.sp_q_buf[k] = (w_bad / denom).clamp(0.0, 1.0);
            }

            if len == 2 {
                let u0 = scratch.sp_q_buf[1];
                let u1 = scratch.sp_q_buf[0];
                let d0 = (damp * scratch.sp_edge_u[s] + (1.0 - damp) * u0).min(0.999);
                let d1 = (damp * scratch.sp_edge_u[s + 1] + (1.0 - damp) * u1).min(0.999);
                scratch.sp_edge_u[s] = d0;
                scratch.sp_edge_u[s + 1] = d1;
                let l0 = formula.lit_slab[s] as usize;
                let l1 = formula.lit_slab[s + 1] as usize;
                scratch.sp_w_next[l0] = (scratch.sp_w_next[l0] * (1.0 - d0)).max(1e-8);
                scratch.sp_w_next[l1] = (scratch.sp_w_next[l1] * (1.0 - d1)).max(1e-8);
            } else if len == 3 {
                let q0 = scratch.sp_q_buf[0];
                let q1 = scratch.sp_q_buf[1];
                let q2 = scratch.sp_q_buf[2];
                let u_arr = [q1 * q2, q0 * q2, q0 * q1];
                for k in 0..3 {
                    let p = s + k;
                    let d = (damp * scratch.sp_edge_u[p] + (1.0 - damp) * u_arr[k]).min(0.999);
                    scratch.sp_edge_u[p] = d;
                    let l = formula.lit_slab[p] as usize;
                    scratch.sp_w_next[l] = (scratch.sp_w_next[l] * (1.0 - d)).max(1e-8);
                }
            } else {
                if scratch.sp_prefix.len() < len {
                    scratch.sp_prefix.resize(len, 1.0);
                    scratch.sp_suffix.resize(len, 1.0);
                }
                let mut acc = 1.0;
                for k in 0..len {
                    scratch.sp_prefix[k] = acc;
                    acc *= scratch.sp_q_buf[k];
                }
                acc = 1.0;
                for k in (0..len).rev() {
                    scratch.sp_suffix[k] = acc;
                    acc *= scratch.sp_q_buf[k];
                }
                for k in 0..len {
                    let p = s + k;
                    let u_new = scratch.sp_prefix[k] * scratch.sp_suffix[k];
                    let d = (damp * scratch.sp_edge_u[p] + (1.0 - damp) * u_new).min(0.999);
                    scratch.sp_edge_u[p] = d;
                    let l = formula.lit_slab[p] as usize;
                    scratch.sp_w_next[l] = (scratch.sp_w_next[l] * (1.0 - d)).max(1e-8);
                }
            }
        }
        std::mem::swap(&mut scratch.sp_w, &mut scratch.sp_w_next);
    }

    for l in 2..num_lits {
        let pi_l = scratch.sp_w[l];
        let pi_opp = scratch.sp_w[lit_neg(l as Lit) as usize];
        scratch.sp_pi[l] = pi_l;
        scratch.sp_w_next[l] = -(pi_l.max(1e-7)).ln();
        let denom = pi_opp + pi_l - pi_opp * pi_l + 1e-12;
        scratch.sp_q_lit[l] = ((1.0 - pi_opp) * pi_l / denom).clamp(0.0, 1.0);
    }
    std::mem::swap(&mut scratch.sp_w, &mut scratch.sp_w_next);

    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.len() == 2 {
            let (a, b) = (cl[0], cl[1]);
            scratch.sp_chi[a as usize] += 3.0 * (1.0 + scratch.sp_w[lit_neg(b) as usize]);
            scratch.sp_chi[b as usize] += 3.0 * (1.0 + scratch.sp_w[lit_neg(a) as usize]);
        } else if cl.len() == 3 {
            let (a, b, c) = (cl[0], cl[1], cl[2]);
            let qa = scratch.sp_q_lit[a as usize];
            let qb = scratch.sp_q_lit[b as usize];
            let qc = scratch.sp_q_lit[c as usize];
            let pa = 1.0 + scratch.sp_w[lit_neg(a) as usize];
            let pb = 1.0 + scratch.sp_w[lit_neg(b) as usize];
            let pc = 1.0 + scratch.sp_w[lit_neg(c) as usize];
            scratch.sp_chi[a as usize] += (qb * pc + qc * pb) + 0.5 * (qb + qc);
            scratch.sp_chi[b as usize] += (qa * pc + qc * pa) + 0.5 * (qa + qc);
            scratch.sp_chi[c as usize] += (qa * pb + qb * pa) + 0.5 * (qa + qb);
        }
    }
}

#[derive(Clone, Copy, Default)]
struct SpUpRes {
    conflict: bool,
    units: usize,
    els_collapses: usize,
    new_e_perc: u64,
    chord2: u32,
    sp_weld: f64,
}

/// 2-ply-capable read-only SP-tightness-weighted UP + 8-word bitset BIG dilemma probe.
#[allow(clippy::too_many_arguments)]
fn eval_sp_up_beam(
    formula: &Formula,
    start: Lit,
    scratch: &mut SplitScratch,
    base_trail_len: usize,
    ply1_ep: u32,
    use_bits: bool,
    words: usize,
    use_ply1_bins: bool,
    record_ply1: bool,
) -> (SpUpRes, u32) {
    let m = formula.num_clauses();
    let num_lits = (formula.num_vars + 1) * 2;
    let ep = if use_ply1_bins {
        scratch.next_cid_ep2(m)
    } else {
        scratch.next_cid_ep(m)
    };
    scratch.up_trail.truncate(base_trail_len);

    let mut res = SpUpRes::default();
    let v0 = lit_var(start);
    let s0 = if lit_is_neg(start) { -1i8 } else { 1i8 };
    let cur0 = scratch.up_val[v0];
    if cur0 != 0 {
        if cur0 != s0 {
            res.conflict = true;
        }
        return (res, ep);
    }
    scratch.up_val[v0] = s0;
    scratch.up_trail.push(start);

    let mut head = base_trail_len;
    'prop: while head < scratch.up_trail.len() {
        let u = scratch.up_trail[head];
        head += 1;
        let u_idx = u as usize;
        let neg_u = lit_neg(u) as usize;

        let blen = scratch.big_adj[u_idx].len();
        for j in 0..blen {
            let w = scratch.big_adj[u_idx][j];
            let wv = lit_var(w);
            let ws = if lit_is_neg(w) { -1i8 } else { 1i8 };
            let cur = scratch.up_val[wv];
            if cur == 0 {
                scratch.up_val[wv] = ws;
                scratch.up_trail.push(w);
            } else if cur != ws {
                res.conflict = true;
                break 'prop;
            }
        }

        if use_ply1_bins {
            let dlen = scratch.ply1_bin_adj[u_idx].len();
            for j in 0..dlen {
                let w = scratch.ply1_bin_adj[u_idx][j];
                let wv = lit_var(w);
                let ws = if lit_is_neg(w) { -1i8 } else { 1i8 };
                let cur = scratch.up_val[wv];
                if cur == 0 {
                    scratch.up_val[wv] = ws;
                    scratch.up_trail.push(w);
                } else if cur != ws {
                    res.conflict = true;
                    break 'prop;
                }
            }
        }

        let olen = scratch.occ3[neg_u].len();
        for j in 0..olen {
            let cid = scratch.occ3[neg_u][j] as usize;
            let cl = formula.clause(cid);
            let mut sat = false;
            let mut unass = 0u32;
            let mut r0: Lit = 0;
            let mut r1: Lit = 0;
            for &l in cl {
                let lv = lit_var(l);
                let ls = if lit_is_neg(l) { -1i8 } else { 1i8 };
                let cur = scratch.up_val[lv];
                if cur == ls {
                    sat = true;
                    break;
                } else if cur == 0 {
                    if unass == 0 {
                        r0 = l;
                    } else if unass == 1 {
                        r1 = l;
                    }
                    unass += 1;
                    if unass > 2 {
                        break;
                    }
                }
            }
            if sat {
                continue;
            }
            match unass {
                0 => {
                    res.conflict = true;
                    break 'prop;
                }
                1 => {
                    let rv = lit_var(r0);
                    let rs = if lit_is_neg(r0) { -1i8 } else { 1i8 };
                    scratch.up_val[rv] = rs;
                    scratch.up_trail.push(r0);
                }
                2 => {
                    let already = if use_ply1_bins {
                        scratch.cid_mark[cid] == ply1_ep || scratch.cid_mark2[cid] == ep
                    } else {
                        scratch.cid_mark[cid] == ep
                    };
                    if !already {
                        if use_ply1_bins {
                            scratch.cid_mark2[cid] = ep;
                        } else {
                            scratch.cid_mark[cid] = ep;
                        }
                        let q0 = scratch.sp_q_lit[r0 as usize];
                        let q1 = scratch.sp_q_lit[r1 as usize];
                        let p0 = 1.0 + scratch.sp_w[lit_neg(r0) as usize];
                        let p1 = 1.0 + scratch.sp_w[lit_neg(r1) as usize];
                        let br0 = (scratch.big_reach[r0 as usize] as f64).min(64.0);
                        let br1 = (scratch.big_reach[r1 as usize] as f64).min(64.0);
                        let tight = 1.0 + 3.0 * (q0 * p1 + q1 * p0) + 4.0 * (q0 * q1);
                        let d = (scratch.lit_deg[lit_neg(r0) as usize]
                            + scratch.lit_deg[lit_neg(r1) as usize]
                            + 8) as f64;
                        res.sp_weld += tight * (br0 * br1).min(256.0) + 0.5 * d;
                        res.new_e_perc = res.new_e_perc.saturating_add(
                            scratch.bin_lit_deg[lit_neg(r0) as usize] as u64
                                + scratch.bin_lit_deg[lit_neg(r1) as usize] as u64,
                        );
                        let v0 = lit_var(r0);
                        let v1 = lit_var(r1);
                        let nuc_hits = (scratch.in_nucleus[v0] as u32)
                            + (scratch.in_nucleus[v1] as u32)
                            + if use_ply1_bins {
                                ((scratch.ply1_nuc_deg[v0] > 0) as u32)
                                    + ((scratch.ply1_nuc_deg[v1] > 0) as u32)
                            } else {
                                0
                            };
                        if nuc_hits >= 2 {
                            res.chord2 += 1;
                        }
                        if record_ply1 {
                            let nr0 = lit_neg(r0) as usize;
                            let nr1 = lit_neg(r1) as usize;
                            if scratch.ply1_bin_adj[nr0].is_empty() {
                                scratch.ply1_touched.push(nr0 as Lit);
                            }
                            scratch.ply1_bin_adj[nr0].push(r1);
                            if scratch.ply1_bin_adj[nr1].is_empty() {
                                scratch.ply1_touched.push(nr1 as Lit);
                            }
                            scratch.ply1_bin_adj[nr1].push(r0);
                            if scratch.ply1_nuc_deg[v0] == 0 {
                                scratch.ply1_nuc_vars.push(v0);
                            }
                            scratch.ply1_nuc_deg[v0] = scratch.ply1_nuc_deg[v0].saturating_add(1);
                            if scratch.ply1_nuc_deg[v1] == 0 {
                                scratch.ply1_nuc_vars.push(v1);
                            }
                            scratch.ply1_nuc_deg[v1] = scratch.ply1_nuc_deg[v1].saturating_add(1);
                        }
                        if use_bits {
                            let r0_bits = scratch.reach_bits[r0 as usize];
                            let r1_bits = scratch.reach_bits[r1 as usize];
                            let nr1 = lit_neg(r1) as usize;
                            if ((r0_bits[nr1 >> 6] >> (nr1 & 63)) & 1) != 0 {
                                res.els_collapses += 1;
                            }
                            for k in 0..words {
                                let mut common = r0_bits[k] & r1_bits[k];
                                while common != 0 {
                                    let bit = common.trailing_zeros() as usize;
                                    common &= common - 1;
                                    let w = ((k << 6) | bit) as Lit;
                                    if (w as usize) < 2 || (w as usize) >= num_lits {
                                        continue;
                                    }
                                    let wv = lit_var(w);
                                    let ws = if lit_is_neg(w) { -1i8 } else { 1i8 };
                                    let cur = scratch.up_val[wv];
                                    if cur == 0 {
                                        scratch.up_val[wv] = ws;
                                        scratch.up_trail.push(w);
                                    } else if cur != ws {
                                        res.conflict = true;
                                        break 'prop;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    res.units = scratch.up_trail.len().saturating_sub(base_trail_len);
    if !record_ply1 {
        for &l in &scratch.up_trail[base_trail_len..] {
            scratch.up_val[lit_var(l)] = 0;
        }
        scratch.up_trail.truncate(base_trail_len);
    }
    (res, ep)
}

/// Pure-`&Formula` 1-RSB Survey Propagation + `8x8` Shallow 2-Ply Micro-Beam scored by exact
/// 4-leaf Newton Kullmann-tau (`SplitRule::SpTau4`), with native 4-way / asymmetric 3-branch
/// disjoint cube-jumping (`SplitRule::SpCube4` when `enable_cube4 == true`).
fn pick_split_sp_beam(
    formula: &Formula,
    scratch: &mut SplitScratch,
    enable_cube4: bool,
) -> Option<SplitPlan> {
    let (min_len, active_vars, m2, use_bits, words) = prep_percolation_scratch(formula, scratch)?;
    if let Some(cut_plan) = try_articulation_cut_split(formula, scratch) {
        return Some(cut_plan);
    }
    if min_len >= 4 {
        return pick_split_ms_weighted(formula, scratch, false);
    }

    let n = formula.num_vars;
    let num_lits = (n + 1) * 2;
    fill_big_reach(scratch, num_lits, m2, use_bits, words);
    run_survey_prop(formula, scratch, 6, 0.4);

    scratch.cands.clear();
    for v in 1..=n {
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        if scratch.lit_deg[lp as usize] == 0 && scratch.lit_deg[ln as usize] == 0 {
            continue;
        }
        let pi_p = scratch.sp_pi[lp as usize];
        let pi_n = scratch.sp_pi[ln as usize];
        let contra = (1.0 - pi_p) * (1.0 - pi_n);
        let sp = scratch.sp_w[ln as usize] + 0.65 * scratch.sp_chi[ln as usize] + 0.1;
        let sn = scratch.sp_w[lp as usize] + 0.65 * scratch.sp_chi[lp as usize] + 0.1;
        let deg_p = scratch.lit_deg[ln as usize] as f64 + 1.0;
        let deg_n = scratch.lit_deg[lp as usize] as f64 + 1.0;
        let key = (((sp * sn) * (1.0 + 4.0 * contra) * 1000.0) + (deg_p * deg_n)) as u128;
        scratch.cands.push((key, v));
    }
    if scratch.cands.is_empty() {
        return None;
    }
    scratch.cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    let k_lim = scratch.cands.len().min(28);

    let score_side = |r: SpUpRes, base_n: usize, contra: f64| -> f64 {
        if r.conflict {
            return 1e12;
        }
        let eff_u = r.units + r.els_collapses;
        let extra_u = eff_u.saturating_sub(1) as f64;
        let rem_n = base_n.saturating_sub(eff_u).max(1) as f64;
        let nuc = (r.new_e_perc as f64) * 8.0 + (r.chord2 as f64) * 16.0;
        let base = (r.sp_weld + nuc) * (1.0 + 0.5 * contra) + extra_u * 64.0 + 1.0;
        (base * 1024.0 / rem_n) + 1.0
    };
    let combine_sides = |sp: f64, sn: f64| -> f64 {
        let prod = sp * sn;
        let hi = sp.max(sn);
        let lo = sp.min(sn);
        prod + 0.12 * hi * (lo * hi).sqrt()
    };
    let to_tau_dim = |s: f64| -> f64 { (s / 64.0).ln_1p() };

    let mut best_var = 0usize;
    let mut best_score = -1.0f64;
    let mut best_sum = -1.0f64;
    let mut best_first_lit: Lit = 0;
    scratch.beam_cands.clear();

    for idx in 0..k_lim {
        let v = scratch.cands[idx].1;
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        let (rp, _) = eval_sp_up_beam(formula, lp, scratch, 0, 0, use_bits, words, false, false);
        let (rn, _) = eval_sp_up_beam(formula, ln, scratch, 0, 0, use_bits, words, false, false);
        let pi_p = scratch.sp_pi[lp as usize];
        let pi_n = scratch.sp_pi[ln as usize];
        let contra = (1.0 - pi_p) * (1.0 - pi_n);
        let sp = score_side(rp, active_vars, contra);
        let sn = score_side(rn, active_vars, contra);
        let sc = combine_sides(sp, sn);
        let sum = sp + sn;
        scratch.beam_cands.push((sc, v));

        if sc > best_score || (sc == best_score && sum > best_sum) {
            best_score = sc;
            best_sum = sum;
            best_var = v;
            best_first_lit = if rp.conflict && !rn.conflict {
                ln
            } else if rn.conflict && !rp.conflict {
                lp
            } else if sp >= 1.5 * sn {
                lp
            } else if sn >= 1.5 * sp {
                ln
            } else if sp <= sn {
                lp
            } else {
                ln
            };
        }
    }

    if m2.saturating_mul(4) < active_vars && best_score < 1e11 && scratch.beam_cands.len() >= 2 {
        scratch
            .beam_cands
            .sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
        let beam_k = scratch.beam_cands.len().min(8);

        if scratch.ply1_bin_adj.len() < num_lits {
            scratch.ply1_bin_adj.resize_with(num_lits, Vec::new);
        }
        if scratch.ply1_nuc_deg.len() <= n {
            scratch.ply1_nuc_deg.resize(n + 1, 0);
        }

        let mut beam_vars = [0usize; 8];
        for i in 0..beam_k {
            beam_vars[i] = scratch.beam_cands[i].1;
        }

        let mut b2_best_var = best_var;
        let mut b2_best_score = -1.0f64;
        let mut b2_best_first = best_first_lit;
        let mut b2_best_y = [0 as Lit; 2];
        let mut b2_best_conf = [false; 2];
        let mut b2_best_s1 = [0.0f64; 2];

        for bi in 0..beam_k {
            let v = beam_vars[bi];
            let lp = lit_pos(v);
            let ln = lit_neg(lp);
            let pi_p = scratch.sp_pi[lp as usize];
            let pi_n = scratch.sp_pi[ln as usize];
            let contra = (1.0 - pi_p) * (1.0 - pi_n);
            let mut side_sc = [0.0f64; 2];
            let mut side_conf = [false; 2];
            let mut side_leaves = [[0.05f64; 2]; 2];
            let mut side_y = [0 as Lit; 2];
            let mut side_s1 = [0.0f64; 2];

            for (si, &start_lit) in [lp, ln].iter().enumerate() {
                scratch.ply1_touched.clear();
                scratch.ply1_nuc_vars.clear();
                let (r1, ep1) =
                    eval_sp_up_beam(formula, start_lit, scratch, 0, 0, use_bits, words, false, true);
                let ply1_end = scratch.up_trail.len();

                if r1.conflict {
                    side_conf[si] = true;
                    side_sc[si] = 1e12;
                    side_s1[si] = 1e12;
                    side_leaves[si] = [100.0, 100.0];
                } else {
                    let s1 = score_side(r1, active_vars, contra);
                    side_s1[si] = s1;
                    let ply1_n = active_vars.saturating_sub(r1.units + r1.els_collapses).max(1);

                    scratch.ply1_cands.clear();
                    for &nv in &scratch.ply1_nuc_vars {
                        if scratch.up_val[nv] == 0 {
                            let nlp = lit_pos(nv);
                            let nln = lit_neg(nlp);
                            let sc = (scratch.ply1_nuc_deg[nv] as u64) * 512
                                + (scratch.lit_deg[nlp as usize] as u64)
                                + (scratch.lit_deg[nln as usize] as u64);
                            scratch.ply1_cands.push((sc, nv));
                        }
                    }
                    for ci in 0..k_lim.min(8) {
                        let hv = scratch.cands[ci].1;
                        if scratch.up_val[hv] == 0 && scratch.ply1_nuc_deg[hv] == 0 {
                            let hlp = lit_pos(hv);
                            let hln = lit_neg(hlp);
                            let sc = (scratch.lit_deg[hlp as usize] as u64)
                                + (scratch.lit_deg[hln as usize] as u64);
                            scratch.ply1_cands.push((sc, hv));
                        }
                    }
                    scratch.ply1_cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
                    let inner_k = scratch.ply1_cands.len().min(8);
                    let mut inner_vars = [0usize; 8];
                    for ii in 0..inner_k {
                        inner_vars[ii] = scratch.ply1_cands[ii].1;
                    }

                    let d1 = to_tau_dim(s1);
                    let mut best_ply2 = 0.0f64;
                    let mut best_pair = [d1, d1];
                    let mut best_y: Lit = 0;

                    for ii in 0..inner_k {
                        let w = inner_vars[ii];
                        let wp = lit_pos(w);
                        let wn = lit_neg(wp);
                        let w_contra =
                            (1.0 - scratch.sp_pi[wp as usize]) * (1.0 - scratch.sp_pi[wn as usize]);
                        let (r2p, _) = eval_sp_up_beam(
                            formula, wp, scratch, ply1_end, ep1, use_bits, words, true, false,
                        );
                        let (r2n, _) = eval_sp_up_beam(
                            formula, wn, scratch, ply1_end, ep1, use_bits, words, true, false,
                        );
                        let s2p = score_side(r2p, ply1_n, w_contra).min(1e7);
                        let s2n = score_side(r2n, ply1_n, w_contra).min(1e7);
                        let d2p = to_tau_dim(s2p);
                        let d2n = to_tau_dim(s2n);
                        let eff = kullmann_eff_red(d1 + d2p, d1 + d2n);
                        if eff > best_ply2 {
                            best_ply2 = eff;
                            best_pair = [d1 + d2p, d1 + d2n];
                            best_y = if r2p.conflict && !r2n.conflict {
                                wn
                            } else if r2n.conflict && !r2p.conflict {
                                wp
                            } else if s2p >= 1.5 * s2n {
                                wp
                            } else if s2n >= 1.5 * s2p {
                                wn
                            } else if s2p <= s2n {
                                wp
                            } else {
                                wn
                            };
                        }
                    }

                    side_y[si] = best_y;
                    side_leaves[si] = best_pair;
                    side_sc[si] = best_ply2.max(d1);
                }

                for &l in &scratch.up_trail {
                    scratch.up_val[lit_var(l)] = 0;
                }
                scratch.up_trail.clear();
                for &tl in &scratch.ply1_touched {
                    scratch.ply1_bin_adj[tl as usize].clear();
                }
                scratch.ply1_touched.clear();
                for &nv in &scratch.ply1_nuc_vars {
                    scratch.ply1_nuc_deg[nv] = 0;
                }
                scratch.ply1_nuc_vars.clear();
            }

            let total_sc = kullmann_eff_red4(
                side_leaves[0][0],
                side_leaves[0][1],
                side_leaves[1][0],
                side_leaves[1][1],
            );
            if total_sc > b2_best_score {
                b2_best_score = total_sc;
                b2_best_var = v;
                b2_best_y = side_y;
                b2_best_conf = side_conf;
                b2_best_s1 = side_s1;
                b2_best_first = if side_conf[0] && !side_conf[1] {
                    ln
                } else if side_conf[1] && !side_conf[0] {
                    lp
                } else if side_sc[0] >= 1.5 * side_sc[1] {
                    lp
                } else if side_sc[1] >= 1.5 * side_sc[0] {
                    ln
                } else if side_sc[0] <= side_sc[1] {
                    lp
                } else {
                    ln
                };
            }
        }
        best_var = b2_best_var;
        best_first_lit = b2_best_first;

        if enable_cube4 && best_var != 0 {
            let (y0, y1, s0, s1, c0, c1) = if best_first_lit == lit_pos(best_var) {
                (
                    b2_best_y[0],
                    b2_best_y[1],
                    b2_best_s1[0],
                    b2_best_s1[1],
                    b2_best_conf[0],
                    b2_best_conf[1],
                )
            } else {
                (
                    b2_best_y[1],
                    b2_best_y[0],
                    b2_best_s1[1],
                    b2_best_s1[0],
                    b2_best_conf[1],
                    b2_best_conf[0],
                )
            };
            if let Some(plan) =
                try_emit_cube4_or_asym(min_len, active_vars, m2, best_first_lit, y0, y1, s0, s1, c0, c1)
            {
                return Some(plan);
            }
        }
    }

    if best_var == 0 {
        return None;
    }
    Some(SplitPlan {
        clause_len: min_len,
        branches: vec![
            (vec![best_first_lit], 0.5),
            (vec![lit_neg(best_first_lit)], 0.5),
        ],
        pruned_mass: 0.0,
        is_cut_split: false,
    })
}

/// Explicit Reduce-Factor-Split + Bit-Parallel Leaf Engine (strictly zero lookahead, zero backjumping).
pub fn solve_rfs(
    formula: &Formula,
    cfg: RfsConfig,
) -> (SolveOutcome, RfsStats, ReduceStats) {
    let mut stats = RfsStats::default();
    let mut scratch = NodeScratch::new(formula.num_vars);
    let root_flags = SubtreeFlags {
        has_xor: true,
        has_amo: true,
        low_structure: false,
    };
    let (outcome, root_rstats) = solve_rfs_node(
        formula,
        0,
        1.0,
        root_flags,
        cfg,
        &mut scratch,
        &mut stats,
    );
    (outcome, stats, root_rstats.unwrap_or_default())
}

/// Single clean, linear-flow RFS node:
///   1. Compact variable IDs in-place (no recursion)
///   2. Leaf shortcut (bit-parallel truth table)
///   3. Reduce to fixpoint (Restart-to-Top Tiers 0–4)
///   4. Factor disconnected components (zero-alloc check, smallest-first AND-split)
///   5. Pure Monien-Speckenmeyer shortest-clause split
fn solve_rfs_node(
    input: &Formula,
    depth: usize,
    weight: f64,
    flags: SubtreeFlags,
    cfg: RfsConfig,
    scratch: &mut NodeScratch,
    stats: &mut RfsStats,
) -> (SolveOutcome, Option<ReduceStats>) {
    stats.nodes += 1;
    if depth > stats.max_depth {
        stats.max_depth = depth;
    }

    // Step 1: Compact sparse variable IDs in-place (kept as a local remap frame, never recurses).
    let (work_owned, remap): (Option<Formula>, Option<Vec<usize>>) =
        match compact_active_vars(input, &mut scratch.graph) {
            Some((c, map)) => (Some(c), Some(map)),
            None => (None, None),
        };
    let work: &Formula = work_owned.as_ref().unwrap_or(input);
    let leaf_cap = cfg.leaf_limit.min(MAX_LEAF_LIMIT);

    // Step 2: Fast bit-parallel leaf shortcut before reduction when already tiny.
    if depth > 0 && leaf_cap > 0 && work.active_vars() <= leaf_cap {
        stats.leaf_calls += 1;
        return match bit_leaf_solve(work) {
            Some(m) => {
                stats.leaf_sat += 1;
                (SolveOutcome::Sat(lift_model(m, None, remap.as_deref(), input.num_vars)), None)
            }
            None => {
                stats.leaf_unsat += 1;
                stats.space_closed += weight;
                (SolveOutcome::Unsat, None)
            }
        };
    }

    // Step 3: Reduce to fixpoint (Restart-to-Top ladder).
    scratch.reduce.ensure_vars(work.num_vars);
    scratch.reduce.bb.reset(work.num_vars);
    let mut rcfg = if depth == 0 {
        ReduceConfig::full()
    } else {
        ReduceConfig::in_tree(
            flags.has_xor,
            flags.has_amo,
            true,
            true,
            flags.low_structure,
        )
        .with_leaf_bailout(leaf_cap)
    };
    if let Some(l) = cfg.ladder {
        rcfg = rcfg.with_ladder(l);
    }

    let (cur, undo, rstats) = match reduce_with_config_scratch(
        work,
        &scratch.reduce.bb,
        rcfg,
        &mut scratch.reduce.rscratch,
    ) {
        (ReduceOutcome::Unsat, rs) => {
            stats.space_closed += weight;
            if cfg.trace_depth.is_some_and(|td| depth <= td) {
                eprintln!(
                    "[rfs d={depth}] reduce -> UNSAT ({})",
                    rs.solved_by.unwrap_or("tier0")
                );
            }
            return (SolveOutcome::Unsat, if depth == 0 { Some(rs) } else { None });
        }
        (ReduceOutcome::Sat(m), rs) => {
            if cfg.trace_depth.is_some_and(|td| depth <= td) {
                eprintln!(
                    "[rfs d={depth}] reduce -> SAT ({})",
                    rs.solved_by.unwrap_or("tier0")
                );
            }
            let lifted = lift_model(m, None, remap.as_deref(), input.num_vars);
            return (SolveOutcome::Sat(lifted), if depth == 0 { Some(rs) } else { None });
        }
        (ReduceOutcome::Reduced(rf, u), rs) => (rf, u, rs),
    };

    let low_structure = if depth == 0 {
        // Root low-structure discriminant: if full root reduction detects zero algebraic
        // structure (XOR/AMO/AM-k/Gate) and < 5% non-FL Tier-3 structural yield on a
        // nontrivial core, switch in-tree reduction to fast expander mode (T0 + oneway_fl
        // + fl + ple + autarky + horn), skipping heavy oneway_bin / ssr / vivify / bve.
        let has_algebra = rstats.final_has_xor
            || rstats.final_has_amo
            || rstats.t1_amk_stabs > 0
            || rstats.t3_gate_equivs > 0
            || rstats.t3_gate_bve_vars > 0;
        let t3_struct_hits = rstats.t0_oneway_subsumed
            + rstats.t0_oneway_strengthened
            + rstats.t3_oneway_trd
            + rstats.t3_fwd_subsumed
            + rstats.t3_ssr_lits
            + rstats.t3_vivify_at
            + rstats.t3_vivify_lits
            + rstats.t3_bve_vars;
        let ls = cfg.ladder.is_none()
            && !has_algebra
            && cur.num_clauses() >= 64
            && t3_struct_hits * 20 <= cur.num_clauses();
        stats.low_structure = ls;
        ls
    } else {
        flags.low_structure
    };

    let next_flags = SubtreeFlags {
        has_xor: if depth == 0 {
            rstats.final_has_xor
        } else {
            flags.has_xor && rstats.final_has_xor
        },
        has_amo: if depth == 0 {
            rstats.final_has_amo
        } else {
            flags.has_amo && rstats.final_has_amo
        },
        low_structure,
    };
    let root_rs = if depth == 0 { Some(rstats) } else { None };

    // Post-reduction leaf check.
    if leaf_cap > 0 && cur.active_vars() <= leaf_cap {
        stats.leaf_calls += 1;
        return match bit_leaf_solve(&cur) {
            Some(m) => {
                stats.leaf_sat += 1;
                let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
                (SolveOutcome::Sat(lifted), root_rs)
            }
            None => {
                stats.leaf_unsat += 1;
                stats.space_closed += weight;
                (SolveOutcome::Unsat, root_rs)
            }
        };
    }

    // Step 4: Factor disconnected components (zero-alloc check first; smallest-first AND-split).
    if scratch.graph.has_multiple_components(&cur) {
        if let Some(components) = split_connected_components(&cur) {
            stats.comp_splits += 1;
            if cfg.trace_depth.is_some_and(|td| depth <= td) {
                eprintln!("[rfs d={depth}] factor -> {} components", components.len());
            }
            let mut combined = vec![0u8; work.num_vars + 1];
            for (sub_f, local_to_global) in components {
                let (sub_out, _) = solve_rfs_node(
                    &sub_f,
                    depth,
                    weight,
                    next_flags,
                    cfg,
                    scratch,
                    stats,
                );
                match sub_out {
                    SolveOutcome::Unsat => return (SolveOutcome::Unsat, root_rs),
                    SolveOutcome::Interrupted => return (SolveOutcome::Interrupted, root_rs),
                    SolveOutcome::Sat(sub_m) => {
                        for lv in 1..local_to_global.len() {
                            combined[local_to_global[lv]] = sub_m[lv];
                        }
                    }
                }
            }
            let lifted = lift_model(combined, Some(&undo), remap.as_deref(), input.num_vars);
            return (SolveOutcome::Sat(lifted), root_rs);
        }
    }

    // Step 5: Pure, read-only zero-lookahead split rule (`cfg.split_rule`).
    let Some(plan) = cfg.split_rule.pick(&cur, &mut scratch.split) else {
        let mut m = vec![0u8; work.num_vars + 1];
        for &u in &cur.unit_lits {
            m[lit_var(u)] = if lit_is_neg(u) { 0 } else { 1 };
        }
        let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
        return (SolveOutcome::Sat(lifted), root_rs);
    };

    stats.splits += 1;
    if plan.is_cut_split {
        stats.cut_splits += 1;
    } else {
        stats.clause_splits += 1;
    }
    stats.space_closed += weight * plan.pruned_mass;

    if cfg.trace_depth.is_some_and(|td| depth <= td) {
        if plan.is_cut_split {
            eprintln!(
                "[rfs d={depth}] core={}v/{}c -> split {} CutVertex",
                cur.active_vars(),
                cur.num_clauses(),
                cfg.split_rule.name()
            );
        } else {
            eprintln!(
                "[rfs d={depth}] core={}v/{}c -> split {} Clause({})",
                cur.active_vars(),
                cur.num_clauses(),
                cfg.split_rule.name(),
                plan.clause_len
            );
        }
    }

    for (cube, frac) in plan.branches {
        let child_weight = weight * frac;
        if let Some(sub_f) = restrict_lits(&cur, &cube, &mut scratch.graph) {
            let (out, _) = solve_rfs_node(
                &sub_f,
                depth + 1,
                child_weight,
                next_flags,
                cfg,
                scratch,
                stats,
            );
            if let SolveOutcome::Sat(mut m) = out {
                for &l in &cube {
                    m[lit_var(l)] = if lit_is_neg(l) { 0 } else { 1 };
                }
                let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
                return (SolveOutcome::Sat(lifted), root_rs);
            }
        } else {
            stats.space_closed += child_weight;
        }
    }

    (SolveOutcome::Unsat, root_rs)
}

/// Immutable reconstruction frame for an offloaded OR-branch in `solve_rfs_parallel`.
/// Allocated ONLY when a sibling branch is actually handed off to the work-stealing queue.
struct NodeLiftFrame {
    undo: Option<UndoStack>,
    remap: Option<Vec<usize>>,
    orig_num_vars: usize,
    /// Cube applied by `parent` to produce this frame's input formula (empty at root).
    entry_cube: Vec<Lit>,
    parent: Option<Arc<NodeLiftFrame>>,
}

/// Zero-allocation stack-linked reconstruction chain during local depth-first recursion.
/// Materialized into `Arc<NodeLiftFrame>` on demand only when a sibling is offloaded.
#[derive(Clone, Copy)]
struct LocalLift<'a> {
    undo: Option<&'a UndoStack>,
    remap: Option<&'a [usize]>,
    orig_num_vars: usize,
    entry_cube: &'a [Lit],
    prev: LocalParent<'a>,
}

#[derive(Clone, Copy)]
enum LocalParent<'a> {
    Arc(Option<&'a Arc<NodeLiftFrame>>),
    Local(&'a LocalLift<'a>),
}

fn materialize_parent(p: LocalParent<'_>) -> Option<Arc<NodeLiftFrame>> {
    match p {
        LocalParent::Arc(a) => a.cloned(),
        LocalParent::Local(lf) => Some(materialize_lift(lf)),
    }
}

fn materialize_lift(lf: &LocalLift<'_>) -> Arc<NodeLiftFrame> {
    let parent = materialize_parent(lf.prev);
    Arc::new(NodeLiftFrame {
        undo: lf.undo.cloned(),
        remap: lf.remap.map(|r| r.to_vec()),
        orig_num_vars: lf.orig_num_vars,
        entry_cube: lf.entry_cube.to_vec(),
        parent,
    })
}

/// Lifts a model of an `OrJob`'s `formula` all the way back to the root formula's variables.
fn lift_job_model_to_root(
    mut m: Vec<u8>,
    entry_cube: &[Lit],
    parent: Option<&Arc<NodeLiftFrame>>,
) -> Vec<u8> {
    for &l in entry_cube {
        m[lit_var(l)] = if lit_is_neg(l) { 0 } else { 1 };
    }
    let mut cur = parent.map(|a| a.as_ref());
    while let Some(frame) = cur {
        m = lift_model(m, frame.undo.as_ref(), frame.remap.as_deref(), frame.orig_num_vars);
        for &l in &frame.entry_cube {
            m[lit_var(l)] = if lit_is_neg(l) { 0 } else { 1 };
        }
        cur = frame.parent.as_deref();
    }
    m
}

struct OrJob {
    formula: Formula,
    depth: usize,
    weight: f64,
    flags: SubtreeFlags,
    entry_cube: Vec<Lit>,
    parent: Option<Arc<NodeLiftFrame>>,
}

struct PoolState {
    queue: Vec<OrJob>,
    busy: usize,
    done: bool,
    sat_model: Option<Vec<u8>>,
    agg_stats: RfsStats,
}

/// Stateless work-stealing OR-tree pool:
/// - Zero shared mutable solver state (no clause DB, no trail, no locks on the hot path).
/// - Each worker owns 1 reusable `NodeScratch` (`O(T * (n + m + L))` linear memory).
/// - Shallowest-depth-first stealing (`min depth` popped from the small bounded frontier).
/// - Lock-free `stop` cancellation the instant any worker discovers a SAT model.
struct ParOrPool {
    state: Mutex<PoolState>,
    cv: Condvar,
    stop: AtomicBool,
    idle_workers: AtomicUsize,
    queued_approx: AtomicUsize,
    max_queue: usize,
}

impl ParOrPool {
    fn new(threads: usize, initial_jobs: Vec<OrJob>, initial_busy: usize) -> Self {
        let qlen = initial_jobs.len();
        Self {
            state: Mutex::new(PoolState {
                queue: initial_jobs,
                busy: initial_busy,
                done: false,
                sat_model: None,
                agg_stats: RfsStats::default(),
            }),
            cv: Condvar::new(),
            stop: AtomicBool::new(false),
            idle_workers: AtomicUsize::new(0),
            queued_approx: AtomicUsize::new(qlen),
            max_queue: (threads * 4).max(8),
        }
    }

    fn push_jobs(&self, jobs: Vec<OrJob>) {
        if jobs.is_empty() || self.stop.load(Ordering::Relaxed) {
            return;
        }
        let n_pushed = jobs.len();
        let mut st = self.state.lock().unwrap();
        if st.done || self.stop.load(Ordering::Relaxed) {
            return;
        }
        st.queue.extend(jobs);
        self.queued_approx.store(st.queue.len(), Ordering::Relaxed);
        if n_pushed == 1 {
            self.cv.notify_one();
        } else {
            self.cv.notify_all();
        }
    }

    fn report_sat(&self, root_model: Vec<u8>) {
        let mut st = self.state.lock().unwrap();
        if st.sat_model.is_none() {
            st.sat_model = Some(root_model);
        }
        st.done = true;
        self.stop.store(true, Ordering::Release);
        self.cv.notify_all();
    }

    /// Pops the shallowest-depth `OrJob` from `queue`, blocking while other workers are busy.
    /// `was_busy` is true when returning from executing a previous job (decrements `busy`).
    fn pop_next(&self, was_busy: bool) -> Option<OrJob> {
        let mut st = self.state.lock().unwrap();
        if was_busy {
            st.busy -= 1;
        }
        loop {
            if st.done || self.stop.load(Ordering::Acquire) {
                return None;
            }
            if !st.queue.is_empty() {
                // Pop minimum-depth job (shallowest = largest subtree stolen first).
                let mut best_i = 0usize;
                let mut best_d = st.queue[0].depth;
                for i in 1..st.queue.len() {
                    if st.queue[i].depth < best_d {
                        best_d = st.queue[i].depth;
                        best_i = i;
                    }
                }
                let job = st.queue.swap_remove(best_i);
                st.busy += 1;
                self.queued_approx.store(st.queue.len(), Ordering::Relaxed);
                return Some(job);
            }
            if st.busy == 0 {
                st.done = true;
                self.cv.notify_all();
                return None;
            }
            self.idle_workers.fetch_add(1, Ordering::Relaxed);
            st = self.cv.wait(st).unwrap();
            self.idle_workers.fetch_sub(1, Ordering::Relaxed);
        }
    }

    fn merge_worker_stats(&self, local: &RfsStats) {
        let mut st = self.state.lock().unwrap();
        st.agg_stats.merge(local);
    }
}

/// Stateless Multi-Core Reduce-Factor-Split solver (`--threads N`).
///
/// - When `threads <= 1`, delegates directly to single-threaded `solve_rfs` with zero overhead.
/// - Runs root reduction & factoring on the calling thread so 0-split algebraic solves spawn
///   zero threads.
/// - For root AND-component splits with multiple large components, solves components concurrently
///   with instant UNSAT cancellation; for a single large component, hands all threads to it.
/// - For OR-splits, spawns a fixed `threads`-worker stateless work-stealing pool (`std::thread::scope`)
///   where Worker 0 reuses the calling thread's `NodeScratch` and explores the preferred SAT branch
///   depth-first while helper threads steal the shallowest sibling subtrees.
pub fn solve_rfs_parallel(
    formula: &Formula,
    cfg: RfsConfig,
    threads: usize,
) -> (SolveOutcome, RfsStats, ReduceStats) {
    if threads <= 1 {
        return solve_rfs(formula, cfg);
    }
    solve_rfs_parallel_inner(formula, cfg, threads, None)
}

fn solve_rfs_parallel_inner(
    input: &Formula,
    cfg: RfsConfig,
    threads: usize,
    ext_stop: Option<&AtomicBool>,
) -> (SolveOutcome, RfsStats, ReduceStats) {
    let mut stats = RfsStats::default();
    if ext_stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
        return (SolveOutcome::Interrupted, stats, ReduceStats::default());
    }

    let mut scratch = NodeScratch::new(input.num_vars);
    stats.nodes += 1;

    // Step 1: Compact root variables in-place.
    let (work_owned, remap): (Option<Formula>, Option<Vec<usize>>) =
        match compact_active_vars(input, &mut scratch.graph) {
            Some((c, map)) => (Some(c), Some(map)),
            None => (None, None),
        };
    let work: &Formula = work_owned.as_ref().unwrap_or(input);
    let leaf_cap = cfg.leaf_limit.min(MAX_LEAF_LIMIT);

    // Step 3 (root): Full reduction to fixpoint on calling thread (0 threads spawned if solved!).
    scratch.reduce.ensure_vars(work.num_vars);
    scratch.reduce.bb.reset(work.num_vars);
    let mut rcfg = ReduceConfig::full();
    if let Some(l) = cfg.ladder {
        rcfg = rcfg.with_ladder(l);
    }

    let (cur, undo, rstats) = match reduce_with_config_scratch(
        work,
        &scratch.reduce.bb,
        rcfg,
        &mut scratch.reduce.rscratch,
    ) {
        (ReduceOutcome::Unsat, rs) => {
            stats.space_closed += 1.0;
            return (SolveOutcome::Unsat, stats, rs);
        }
        (ReduceOutcome::Sat(m), rs) => {
            let lifted = lift_model(m, None, remap.as_deref(), input.num_vars);
            return (SolveOutcome::Sat(lifted), stats, rs);
        }
        (ReduceOutcome::Reduced(rf, u), rs) => (rf, u, rs),
    };

    let has_algebra = rstats.final_has_xor
        || rstats.final_has_amo
        || rstats.t1_amk_stabs > 0
        || rstats.t3_gate_equivs > 0
        || rstats.t3_gate_bve_vars > 0;
    let t3_struct_hits = rstats.t0_oneway_subsumed
        + rstats.t0_oneway_strengthened
        + rstats.t3_oneway_trd
        + rstats.t3_fwd_subsumed
        + rstats.t3_ssr_lits
        + rstats.t3_vivify_at
        + rstats.t3_vivify_lits
        + rstats.t3_bve_vars;
    let low_structure = cfg.ladder.is_none()
        && !has_algebra
        && cur.num_clauses() >= 64
        && t3_struct_hits * 20 <= cur.num_clauses();
    stats.low_structure = low_structure;

    let next_flags = SubtreeFlags {
        has_xor: rstats.final_has_xor,
        has_amo: rstats.final_has_amo,
        low_structure,
    };

    // Post-reduction leaf check at root.
    if leaf_cap > 0 && cur.active_vars() <= leaf_cap {
        stats.leaf_calls += 1;
        return match bit_leaf_solve(&cur) {
            Some(m) => {
                stats.leaf_sat += 1;
                let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
                (SolveOutcome::Sat(lifted), stats, rstats)
            }
            None => {
                stats.leaf_unsat += 1;
                stats.space_closed += 1.0;
                (SolveOutcome::Unsat, stats, rstats)
            }
        };
    }

    // Step 4 (root): Connected-component AND-factoring.
    // Solve tiny components (< 32 vars) first for instant fail-fast UNSAT; then parallelize
    // multiple large components concurrently (with UNSAT early abort) or hand all threads to
    // a single large component.
    if scratch.graph.has_multiple_components(&cur) {
        if let Some(components) = split_connected_components(&cur) {
            stats.comp_splits += 1;
            let mut combined = vec![0u8; work.num_vars + 1];
            let mut big_comps = Vec::new();

            for (sub_f, local_to_global) in components {
                if ext_stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
                    return (SolveOutcome::Interrupted, stats, rstats);
                }
                if sub_f.active_vars() < 32 {
                    let (sub_out, _) = solve_rfs_node_par(
                        &sub_f,
                        0,
                        1.0,
                        next_flags,
                        cfg,
                        &mut scratch,
                        &mut stats,
                        None,
                        ext_stop,
                        &[],
                        LocalParent::Arc(None),
                    );
                    match sub_out {
                        SolveOutcome::Unsat => return (SolveOutcome::Unsat, stats, rstats),
                        SolveOutcome::Interrupted => {
                            return (SolveOutcome::Interrupted, stats, rstats)
                        }
                        SolveOutcome::Sat(sub_m) => {
                            for lv in 1..local_to_global.len() {
                                combined[local_to_global[lv]] = sub_m[lv];
                            }
                        }
                    }
                } else {
                    big_comps.push((sub_f, local_to_global));
                }
            }

            if big_comps.len() == 1 {
                let (sub_f, local_to_global) = big_comps.pop().unwrap();
                let (sub_out, sub_stats, _) =
                    solve_rfs_parallel_inner(&sub_f, cfg, threads, ext_stop);
                stats.merge(&sub_stats);
                match sub_out {
                    SolveOutcome::Unsat => return (SolveOutcome::Unsat, stats, rstats),
                    SolveOutcome::Interrupted => return (SolveOutcome::Interrupted, stats, rstats),
                    SolveOutcome::Sat(sub_m) => {
                        for lv in 1..local_to_global.len() {
                            combined[local_to_global[lv]] = sub_m[lv];
                        }
                    }
                }
            } else if big_comps.len() >= 2 {
                let comp_stop = AtomicBool::new(false);
                let per_comp_threads = (threads / big_comps.len()).max(1);
                let results: Vec<(SolveOutcome, RfsStats, Vec<usize>)> = thread::scope(|s| {
                    let handles: Vec<_> = big_comps
                        .into_iter()
                        .map(|(sub_f, l2g)| {
                            let stop_ref = &comp_stop;
                            s.spawn(move || {
                                let (out, st, _) = solve_rfs_parallel_inner(
                                    &sub_f,
                                    cfg,
                                    per_comp_threads,
                                    Some(stop_ref),
                                );
                                if matches!(out, SolveOutcome::Unsat) {
                                    stop_ref.store(true, Ordering::Release);
                                }
                                (out, st, l2g)
                            })
                        })
                        .collect();
                    handles.into_iter().map(|h| h.join().unwrap()).collect()
                });
                let mut any_unsat = false;
                let mut any_int = false;
                for (out, st, l2g) in results {
                    stats.merge(&st);
                    match out {
                        SolveOutcome::Sat(sub_m) => {
                            for lv in 1..l2g.len() {
                                combined[l2g[lv]] = sub_m[lv];
                            }
                        }
                        SolveOutcome::Unsat => any_unsat = true,
                        SolveOutcome::Interrupted => any_int = true,
                    }
                }
                if any_unsat {
                    return (SolveOutcome::Unsat, stats, rstats);
                }
                if any_int {
                    return (SolveOutcome::Interrupted, stats, rstats);
                }
            }

            let lifted = lift_model(combined, Some(&undo), remap.as_deref(), input.num_vars);
            return (SolveOutcome::Sat(lifted), stats, rstats);
        }
    }

    // Step 5 (root): Pure-`&Formula` Split -> launch stateless work-stealing OR-pool!
    let Some(plan) = cfg.split_rule.pick(&cur, &mut scratch.split) else {
        let mut m = vec![0u8; work.num_vars + 1];
        for &u in &cur.unit_lits {
            m[lit_var(u)] = if lit_is_neg(u) { 0 } else { 1 };
        }
        let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
        return (SolveOutcome::Sat(lifted), stats, rstats);
    };

    stats.splits += 1;
    if plan.is_cut_split {
        stats.cut_splits += 1;
    } else {
        stats.clause_splits += 1;
    }
    stats.space_closed += plan.pruned_mass;

    let root_frame = Arc::new(NodeLiftFrame {
        undo: Some(undo),
        remap,
        orig_num_vars: input.num_vars,
        entry_cube: Vec::new(),
        parent: None,
    });

    let mut init_jobs: Vec<OrJob> = Vec::with_capacity(plan.branches.len());
    for (cube, frac) in plan.branches {
        if let Some(sub_f) = restrict_lits(&cur, &cube, &mut scratch.graph) {
            init_jobs.push(OrJob {
                formula: sub_f,
                depth: 1,
                weight: frac,
                flags: next_flags,
                entry_cube: cube,
                parent: Some(Arc::clone(&root_frame)),
            });
        } else {
            stats.space_closed += frac;
        }
    }

    if init_jobs.is_empty() {
        return (SolveOutcome::Unsat, stats, rstats);
    }

    // Worker 0 immediately executes the preferred SAT branch (`init_jobs[0]`), while
    // sibling branches go into the shallow-first queue for helper threads.
    let first_job = init_jobs.remove(0);
    let helper_vars = cur.num_vars;
    let pool = ParOrPool::new(threads, init_jobs, 1);

    let run_worker = |initial: Option<OrJob>, mut local_scratch: NodeScratch, pool: &ParOrPool| {
        let mut local_stats = RfsStats::default();
        let mut cur_job = initial;
        let mut was_busy = cur_job.is_some();
        loop {
            let job = match cur_job.take() {
                Some(j) => j,
                None => match pool.pop_next(was_busy) {
                    Some(j) => {
                        was_busy = true;
                        j
                    }
                    None => break,
                },
            };
            if ext_stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
                pool.stop.store(true, Ordering::Release);
                pool.cv.notify_all();
                break;
            }
            let (out, _) = solve_rfs_node_par(
                &job.formula,
                job.depth,
                job.weight,
                job.flags,
                cfg,
                &mut local_scratch,
                &mut local_stats,
                Some(pool),
                Some(&pool.stop),
                &job.entry_cube,
                LocalParent::Arc(job.parent.as_ref()),
            );
            if let SolveOutcome::Sat(m) = out {
                let root_m = lift_job_model_to_root(m, &job.entry_cube, job.parent.as_ref());
                pool.report_sat(root_m);
                break;
            }
        }
        pool.merge_worker_stats(&local_stats);
    };

    thread::scope(|s| {
        for _ in 1..threads {
            let pool_ref = &pool;
            s.spawn(move || {
                let worker_scratch = NodeScratch::new(helper_vars);
                run_worker(None, worker_scratch, pool_ref);
            });
        }
        // Calling thread acts as Worker 0, reusing the already-allocated root `scratch`.
        run_worker(Some(first_job), scratch, &pool);
    });

    let mut st = pool.state.into_inner().unwrap();
    stats.merge(&st.agg_stats);

    if let Some(m) = st.sat_model.take() {
        (SolveOutcome::Sat(m), stats, rstats)
    } else if ext_stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
        (SolveOutcome::Interrupted, stats, rstats)
    } else {
        (SolveOutcome::Unsat, stats, rstats)
    }
}

/// Parallel-aware recursive RFS node.
/// - Checks lock-free `stop` cancellation on entry.
/// - When `pool.is_some()` and either an idle worker exists or the shallow frontier buffer
///   has room (`depth <= 8 && queued < max_queue`), offloads sibling OR-branches to `pool`
///   and recurses depth-first on the preferred branch.
/// - When all workers are busy and the frontier buffer is full, runs at 100% native
///   single-threaded speed with zero mutex locks, zero `Arc`, and zero frame cloning.
#[allow(clippy::too_many_arguments)]
fn solve_rfs_node_par(
    input: &Formula,
    depth: usize,
    weight: f64,
    flags: SubtreeFlags,
    cfg: RfsConfig,
    scratch: &mut NodeScratch,
    stats: &mut RfsStats,
    pool: Option<&ParOrPool>,
    stop: Option<&AtomicBool>,
    my_entry_cube: &[Lit],
    my_parent: LocalParent<'_>,
) -> (SolveOutcome, Option<ReduceStats>) {
    if stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
        return (SolveOutcome::Interrupted, None);
    }

    stats.nodes += 1;
    if depth > stats.max_depth {
        stats.max_depth = depth;
    }

    // Step 1: Compact sparse variable IDs in-place.
    let (work_owned, remap): (Option<Formula>, Option<Vec<usize>>) =
        match compact_active_vars(input, &mut scratch.graph) {
            Some((c, map)) => (Some(c), Some(map)),
            None => (None, None),
        };
    let work: &Formula = work_owned.as_ref().unwrap_or(input);
    let leaf_cap = cfg.leaf_limit.min(MAX_LEAF_LIMIT);

    // Step 2: Fast bit-parallel leaf shortcut.
    if depth > 0 && leaf_cap > 0 && work.active_vars() <= leaf_cap {
        stats.leaf_calls += 1;
        return match bit_leaf_solve(work) {
            Some(m) => {
                stats.leaf_sat += 1;
                (
                    SolveOutcome::Sat(lift_model(m, None, remap.as_deref(), input.num_vars)),
                    None,
                )
            }
            None => {
                stats.leaf_unsat += 1;
                stats.space_closed += weight;
                (SolveOutcome::Unsat, None)
            }
        };
    }

    // Step 3: Reduce to fixpoint.
    scratch.reduce.ensure_vars(work.num_vars);
    scratch.reduce.bb.reset(work.num_vars);
    let mut rcfg = if depth == 0 {
        ReduceConfig::full()
    } else {
        ReduceConfig::in_tree(
            flags.has_xor,
            flags.has_amo,
            true,
            true,
            flags.low_structure,
        )
        .with_leaf_bailout(leaf_cap)
    };
    if let Some(l) = cfg.ladder {
        rcfg = rcfg.with_ladder(l);
    }

    let (cur, undo, rstats) = match reduce_with_config_scratch(
        work,
        &scratch.reduce.bb,
        rcfg,
        &mut scratch.reduce.rscratch,
    ) {
        (ReduceOutcome::Unsat, rs) => {
            stats.space_closed += weight;
            return (SolveOutcome::Unsat, if depth == 0 { Some(rs) } else { None });
        }
        (ReduceOutcome::Sat(m), rs) => {
            let lifted = lift_model(m, None, remap.as_deref(), input.num_vars);
            return (
                SolveOutcome::Sat(lifted),
                if depth == 0 { Some(rs) } else { None },
            );
        }
        (ReduceOutcome::Reduced(rf, u), rs) => (rf, u, rs),
    };

    if stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
        return (SolveOutcome::Interrupted, None);
    }

    let next_flags = SubtreeFlags {
        has_xor: flags.has_xor && rstats.final_has_xor,
        has_amo: flags.has_amo && rstats.final_has_amo,
        low_structure: flags.low_structure,
    };

    // Post-reduction leaf check.
    if leaf_cap > 0 && cur.active_vars() <= leaf_cap {
        stats.leaf_calls += 1;
        return match bit_leaf_solve(&cur) {
            Some(m) => {
                stats.leaf_sat += 1;
                let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
                (SolveOutcome::Sat(lifted), None)
            }
            None => {
                stats.leaf_unsat += 1;
                stats.space_closed += weight;
                (SolveOutcome::Unsat, None)
            }
        };
    }

    // Step 4: Factor disconnected components (runs sequentially inside an OR-worker with
    // `pool = None` so partial component models never mix with root OR-models, while still
    // honoring `stop` for instant cancellation).
    if scratch.graph.has_multiple_components(&cur) {
        if let Some(components) = split_connected_components(&cur) {
            stats.comp_splits += 1;
            let mut combined = vec![0u8; work.num_vars + 1];
            for (sub_f, local_to_global) in components {
                if stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
                    return (SolveOutcome::Interrupted, None);
                }
                let (sub_out, _) = solve_rfs_node_par(
                    &sub_f,
                    depth,
                    weight,
                    next_flags,
                    cfg,
                    scratch,
                    stats,
                    None,
                    stop,
                    &[],
                    LocalParent::Arc(None),
                );
                match sub_out {
                    SolveOutcome::Unsat => return (SolveOutcome::Unsat, None),
                    SolveOutcome::Interrupted => return (SolveOutcome::Interrupted, None),
                    SolveOutcome::Sat(sub_m) => {
                        for lv in 1..local_to_global.len() {
                            combined[local_to_global[lv]] = sub_m[lv];
                        }
                    }
                }
            }
            let lifted = lift_model(combined, Some(&undo), remap.as_deref(), input.num_vars);
            return (SolveOutcome::Sat(lifted), None);
        }
    }

    // Step 5: Pure-`&Formula` split.
    let Some(plan) = cfg.split_rule.pick(&cur, &mut scratch.split) else {
        let mut m = vec![0u8; work.num_vars + 1];
        for &u in &cur.unit_lits {
            m[lit_var(u)] = if lit_is_neg(u) { 0 } else { 1 };
        }
        let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
        return (SolveOutcome::Sat(lifted), None);
    };

    stats.splits += 1;
    if plan.is_cut_split {
        stats.cut_splits += 1;
    } else {
        stats.clause_splits += 1;
    }
    stats.space_closed += weight * plan.pruned_mass;

    let this_local = LocalLift {
        undo: Some(&undo),
        remap: remap.as_deref(),
        orig_num_vars: input.num_vars,
        entry_cube: my_entry_cube,
        prev: my_parent,
    };

    let want_offload = pool.is_some_and(|p| {
        plan.branches.len() >= 2
            && cur.active_vars() > leaf_cap + 4
            && (p.idle_workers.load(Ordering::Relaxed) > 0
                || (depth <= 8 && p.queued_approx.load(Ordering::Relaxed) < p.max_queue))
    });

    if want_offload {
        let p = pool.unwrap();
        let shared_frame = materialize_lift(&this_local);
        let mut iter = plan.branches.into_iter();
        let first = iter.next().unwrap();

        let mut offload = Vec::new();
        for (cube, frac) in iter {
            let child_weight = weight * frac;
            if let Some(sub_f) = restrict_lits(&cur, &cube, &mut scratch.graph) {
                offload.push(OrJob {
                    formula: sub_f,
                    depth: depth + 1,
                    weight: child_weight,
                    flags: next_flags,
                    entry_cube: cube,
                    parent: Some(Arc::clone(&shared_frame)),
                });
            } else {
                stats.space_closed += child_weight;
            }
        }
        if !offload.is_empty() {
            p.push_jobs(offload);
        }

        let (cube0, frac0) = first;
        let child_weight0 = weight * frac0;
        if let Some(sub_f0) = restrict_lits(&cur, &cube0, &mut scratch.graph) {
            let (out, _) = solve_rfs_node_par(
                &sub_f0,
                depth + 1,
                child_weight0,
                next_flags,
                cfg,
                scratch,
                stats,
                pool,
                stop,
                &cube0,
                LocalParent::Arc(Some(&shared_frame)),
            );
            if let SolveOutcome::Sat(mut m) = out {
                for &l in &cube0 {
                    m[lit_var(l)] = if lit_is_neg(l) { 0 } else { 1 };
                }
                let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
                return (SolveOutcome::Sat(lifted), None);
            }
            if matches!(out, SolveOutcome::Interrupted) {
                return (SolveOutcome::Interrupted, None);
            }
        } else {
            stats.space_closed += child_weight0;
        }
        return (SolveOutcome::Unsat, None);
    }

    // Zero-overhead local sequential branch loop (no Arc, no Mutex, no cloning).
    for (cube, frac) in plan.branches {
        if stop.is_some_and(|s| s.load(Ordering::Relaxed)) {
            return (SolveOutcome::Interrupted, None);
        }
        let child_weight = weight * frac;
        if let Some(sub_f) = restrict_lits(&cur, &cube, &mut scratch.graph) {
            let (out, _) = solve_rfs_node_par(
                &sub_f,
                depth + 1,
                child_weight,
                next_flags,
                cfg,
                scratch,
                stats,
                pool,
                stop,
                &cube,
                LocalParent::Local(&this_local),
            );
            match out {
                SolveOutcome::Sat(mut m) => {
                    for &l in &cube {
                        m[lit_var(l)] = if lit_is_neg(l) { 0 } else { 1 };
                    }
                    let lifted = lift_model(m, Some(&undo), remap.as_deref(), input.num_vars);
                    return (SolveOutcome::Sat(lifted), None);
                }
                SolveOutcome::Interrupted => return (SolveOutcome::Interrupted, None),
                SolveOutcome::Unsat => {}
            }
        } else {
            stats.space_closed += child_weight;
        }
    }

    (SolveOutcome::Unsat, None)
}

use std::sync::Arc;

use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit};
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

/// Compile-time 64-bit truth-table masks for 6 inner variables (2^6 = 64 states per u64).
const MASK64: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

/// Selectable zero-lookahead split decision rule behind the `reduce`/`split` firewall.
/// Every rule has read-only access only to `(&Formula, &mut SplitScratch)` and emits a
/// disjoint cube partition (`SplitPlan`) covering all models of `Formula`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SplitRule {
    /// v24 default: Asymmetric 2-clause Monien-Speckenmeyer perturbation product
    /// `(d(~a)+1)*(d(a)+d(~b)+1)` for `min_len == 2`, balanced product for `min_len >= 3`.
    #[default]
    AsymmMs,
    /// v22 baseline: Symmetric weighted-degree Monien-Speckenmeyer (`sum (d(l)+1)*(d(~l)+1)`).
    SymMs,
    /// Pure textbook Monien-Speckenmeyer control: first shortest active clause, no degree heuristic.
    VanillaMs,
}

impl SplitRule {
    pub const VALID_NAMES: &'static str = "asymm-ms, sym-ms, vanilla-ms";

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "default" | "asymm-ms" | "asymm_ms" | "asymm" => Ok(Self::AsymmMs),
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
            Self::AsymmMs => "asymm-ms",
            Self::SymMs => "sym-ms",
            Self::VanillaMs => "vanilla-ms",
        }
    }

    fn pick(self, formula: &Formula, scratch: &mut SplitScratch) -> Option<SplitPlan> {
        match self {
            Self::AsymmMs => pick_split_ms_weighted(formula, scratch, true),
            Self::SymMs => pick_split_ms_weighted(formula, scratch, false),
            Self::VanillaMs => pick_split_vanilla_ms(formula),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct RfsConfig {
    /// Active-variable threshold for the bit-parallel truth-table leaf solver (0 disables, max 16).
    pub leaf_limit: usize,
    /// Max width of slack-funded ('chalked') BVE resolvents (0 disables slack spending).
    pub max_chalk_width: usize,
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
            max_chalk_width: 0,
            trace_depth: None,
            ladder: None,
            split_rule: SplitRule::default(),
        }
    }
}

/// Monotonic per-subtree flags tracking whether XOR or AMO structures are still present.
#[derive(Clone, Copy, Debug)]
struct SubtreeFlags {
    has_xor: bool,
    has_amo: bool,
}

#[derive(Clone, Debug, Default)]
pub struct RfsStats {
    pub nodes: u64,
    pub splits: u64,
    pub clause_splits: u64,
    pub chalk_slack_spent: u64,
    pub comp_splits: u64,
    pub leaf_calls: u64,
    pub leaf_sat: u64,
    pub leaf_unsat: u64,
    pub max_depth: usize,
    /// Exact fraction of the search space refuted so far (reaches `1.000000` on UNSAT).
    pub space_closed: f64,
}

impl RfsStats {
    pub fn format_summary(&self) -> String {
        format!(
            "nodes={} splits={} (ms_cl:{}) chalk={} comp_splits={} leaf=(calls:{},sat:{},unsat:{}) max_depth={} space_closed={:.6}",
            self.nodes,
            self.splits,
            self.clause_splits,
            self.chalk_slack_spent,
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
}

impl SplitScratch {
    fn new(max_vars: usize) -> Self {
        Self {
            lit_deg: vec![0u32; (max_vars + 1) * 2],
        }
    }

    fn ensure_vars(&mut self, n: usize) {
        let num_lits = (n + 1) * 2;
        if self.lit_deg.len() < num_lits {
            self.lit_deg.resize(num_lits, 0);
        }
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

/// Bit-parallel SWAR truth-table solver for small cores (`active_vars <= 16`).
///
/// - For `k <= 7` active variables: evaluates all `2^k <= 128` assignments simultaneously in a single `u128`.
/// - For `8 <= k <= 16` active variables: folds inner-only clauses over the 6 highest-degree variables
///   into `base_sat: u64` once, then sweeps `2^{k-6}` outer assignments with pure-outer clauses first.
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
    for &l in &formula.lit_slab {
        let v = lit_var(l);
        if v <= n {
            deg[v] = deg[v].saturating_add(1);
        }
    }

    let mut active: Vec<(u32, usize)> = Vec::with_capacity(16);
    for v in 1..=n {
        if deg[v] > 0 {
            active.push((deg[v], v));
        }
    }

    let k = active.len();
    if k == 0 {
        return Some(vec![0u8; n + 1]);
    }
    debug_assert!(k <= 16, "bit_leaf_solve supports at most 16 active variables");

    active.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let mut local_to_var = [0usize; 16];
    let mut var_to_local = vec![u8::MAX; n + 1];
    for (idx, &(_, v)) in active.iter().enumerate() {
        local_to_var[idx] = v;
        var_to_local[v] = idx as u8;
    }

    // Fast path: k <= 7 -> single u128 register covers all 2^k assignments at once.
    if k <= 7 {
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

    // Chunked u64 path: 8 <= k <= 16 (6 inner bits in u64, outer_k = k - 6 in 0..(1 << outer_k)).
    let outer_k = k - 6;
    let mut base_sat: u64 = u64::MAX;

    #[derive(Clone, Copy)]
    struct OuterClause {
        pos_outer: u16,
        neg_outer: u16,
        inner_mask: u64,
        outer_pop: u8,
    }

    let mut outer_clauses: Vec<OuterClause> =
        Vec::with_capacity(formula.num_clauses() + formula.unit_lits.len());

    for &u in &formula.unit_lits {
        let idx = var_to_local[lit_var(u)] as usize;
        if idx < 6 {
            let m = if lit_is_neg(u) { !MASK64[idx] } else { MASK64[idx] };
            base_sat &= m;
            if base_sat == 0 {
                return None;
            }
        } else {
            let bit = 1u16 << (idx - 6);
            outer_clauses.push(OuterClause {
                pos_outer: if lit_is_neg(u) { 0 } else { bit },
                neg_outer: if lit_is_neg(u) { bit } else { 0 },
                inner_mask: 0,
                outer_pop: 1,
            });
        }
    }

    for cid in 0..formula.num_clauses() {
        let mut pos_outer = 0u16;
        let mut neg_outer = 0u16;
        let mut inner_mask = 0u64;
        for &l in formula.clause(cid) {
            let idx = var_to_local[lit_var(l)] as usize;
            if idx < 6 {
                inner_mask |= if lit_is_neg(l) { !MASK64[idx] } else { MASK64[idx] };
            } else {
                let bit = 1u16 << (idx - 6);
                if lit_is_neg(l) {
                    neg_outer |= bit;
                } else {
                    pos_outer |= bit;
                }
            }
        }
        if pos_outer == 0 && neg_outer == 0 {
            base_sat &= inner_mask;
            if base_sat == 0 {
                return None;
            }
        } else {
            let outer_pop = (pos_outer | neg_outer).count_ones() as u8;
            outer_clauses.push(OuterClause {
                pos_outer,
                neg_outer,
                inner_mask,
                outer_pop,
            });
        }
    }

    outer_clauses.sort_unstable_by_key(|c| (if c.inner_mask == 0 { 0u8 } else { 1u8 }, c.outer_pop));

    let num_outer = 1u32 << outer_k;
    for outer in 0..num_outer {
        let o = outer as u16;
        let not_o = !o;
        let mut sat = base_sat;
        for c in &outer_clauses {
            if (o & c.pos_outer) != 0 || (not_o & c.neg_outer) != 0 {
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
            for idx in 0..6 {
                model[local_to_var[idx]] = ((inner >> idx) & 1) as u8;
            }
            for oidx in 0..outer_k {
                model[local_to_var[6 + oidx]] = ((outer >> oidx) & 1) as u8;
            }
            return Some(model);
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
    /// Length `k` of the shortest active clause split by Monien-Speckenmeyer.
    clause_len: usize,
    /// Disjoint branch cubes + their exact probability mass fraction (sum <= 1.0).
    branches: Vec<(Vec<Lit>, f64)>,
    /// Immediately refuted probability mass (`2^{-k}` all-false branch of a k-clause split).
    pruned_mass: f64,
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
    };
    let root_lits = formula.input_lits();
    let (outcome, root_rstats) = solve_rfs_node(
        formula,
        0,
        1.0,
        root_flags,
        root_lits,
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
    lit_ceiling: usize,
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
    let leaf_cap = cfg.leaf_limit.min(16);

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
            lit_ceiling,
            cfg.max_chalk_width,
        )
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
            stats.chalk_slack_spent += rs.t3_bve_slack_spent as u64;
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
            stats.chalk_slack_spent += rs.t3_bve_slack_spent as u64;
            if cfg.trace_depth.is_some_and(|td| depth <= td) {
                eprintln!(
                    "[rfs d={depth}] reduce -> SAT ({})",
                    rs.solved_by.unwrap_or("tier0")
                );
            }
            let lifted = lift_model(m, None, remap.as_deref(), input.num_vars);
            return (SolveOutcome::Sat(lifted), if depth == 0 { Some(rs) } else { None });
        }
        (ReduceOutcome::Reduced(rf, u), rs) => {
            stats.chalk_slack_spent += rs.t3_bve_slack_spent as u64;
            (rf, u, rs)
        }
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
                let sub_lits = sub_f.input_lits();
                let (sub_out, _) = solve_rfs_node(
                    &sub_f,
                    depth,
                    weight,
                    next_flags,
                    sub_lits,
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
    stats.clause_splits += 1;
    stats.space_closed += weight * plan.pruned_mass;

    if cfg.trace_depth.is_some_and(|td| depth <= td) {
        eprintln!(
            "[rfs d={depth}] core={}v/{}c -> split {} Clause({})",
            cur.active_vars(),
            cur.num_clauses(),
            cfg.split_rule.name(),
            plan.clause_len
        );
    }

    for (cube, frac) in plan.branches {
        let child_weight = weight * frac;
        if let Some(sub_f) = restrict_lits(&cur, &cube, &mut scratch.graph) {
            let (out, _) = solve_rfs_node(
                &sub_f,
                depth + 1,
                child_weight,
                next_flags,
                lit_ceiling,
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

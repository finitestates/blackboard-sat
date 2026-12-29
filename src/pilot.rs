use std::io::{self, BufRead, Write};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::fl_probe::{fl_probe_depth1_with_cands, FlProbeScratch};
use crate::lit::{lit_from_dimacs, lit_is_neg, lit_neg, lit_pos, lit_to_dimacs, lit_var, Formula, Lit};
use crate::observatory::{formula_fingerprint, json_escape, FormulaSnap, ObsLevel, Observatory};
use crate::reduce::{
    effective_binary_count, fl_passes_fss_gate_with_metric, reduce_with_config, FlFssMetric,
    LadderSpec, ReduceConfig, ReduceOutcome, DEFAULT_FL_FSS_REACH, FL_FSS_CRITICAL_ALPHA2,
};
use crate::pilot_ops::{
    add_at_least_k, add_at_most_k, add_lemma_clause, add_xor_parity, analyze_components,
    analyze_structural_cut, apply_bridge, apply_hbr_all, apply_hbr_pair, define_bva, define_ite,
    define_or_onesided, delete_clause, discover_bridges, is_autarky, resolve_clause_pair,
    BridgeResult, ComponentsReport,
};
use std::collections::{BTreeMap, BTreeSet};

use crate::rfs::{
    add_clause_to_formula, add_xor3_parity, define_and, define_or, define_xor2,
    resolve_var, restrict_formula_lits, solve_rfs_parallel_obs,
    substitute_equiv, RfsConfig, SplitRule, SubtreeFlags, MAX_LEAF_LIMIT,
};
use crate::scheduler::SolveOutcome;
use crate::work::Work;
use crate::rfs::{estimate_split_work, split_cubes, transform_work, SplitCubes};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PilotProfileMode {
    /// Faithful solver profile: `full` at root (`depth == 0`), `in-tree` (`tree`/`low`) at mid-search nodes (`depth > 0`) and child branches.
    Auto,
    /// Force root `ReduceConfig::full()` profile everywhere.
    Full,
    /// Force structured `ReduceConfig::in_tree(..., low_structure=false)` everywhere.
    InTree,
    /// Force low-structure expander `ReduceConfig::in_tree(..., low_structure=true)` everywhere.
    LowStruct,
}

impl PilotProfileMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "full" | "root" => Ok(Self::Full),
            "in-tree" | "in_tree" | "tree" => Ok(Self::InTree),
            "low" | "low-struct" | "low_structure" => Ok(Self::LowStruct),
            other => Err(format!("Invalid profile '{other}'. Expected auto|full|in-tree|low")),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Full => "full",
            Self::InTree => "in-tree",
            Self::LowStruct => "low",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PilotCutoff {
    Off,
    Ticks(u64),
    Ratio(f64),
}

impl PilotCutoff {
    pub fn parse(s: &str) -> Result<Self, String> {
        let t = s.trim().to_ascii_lowercase();
        if t == "off" || t == "none" {
            return Ok(Self::Off);
        }
        if let Some(num) = t.strip_suffix('x') {
            let r: f64 = num.parse().map_err(|_| format!("Invalid cutoff ratio '{s}'"))?;
            if !(r.is_finite() && r > 0.0) {
                return Err(format!("Cutoff ratio must be positive: '{s}'"));
            }
            return Ok(Self::Ratio(r));
        }
        let ticks: u64 = t.parse().map_err(|_| format!("Invalid cutoff '{s}'. Use off, <ticks>, or <ratio>x"))?;
        Ok(Self::Ticks(ticks))
    }

    pub fn resolve(self, baseline: Option<u64>) -> Option<u64> {
        match self {
            Self::Off => None,
            Self::Ticks(t) => Some(t),
            Self::Ratio(r) => baseline.map(|b| ((b as f64) * r).round().max(1.0) as u64),
        }
    }

    pub fn display(self) -> String {
        match self {
            Self::Off => "off".to_string(),
            Self::Ticks(t) => format!("{t}"),
            Self::Ratio(r) => format!("{r:.2}x"),
        }
    }
}

#[derive(Clone, Default)]
struct History {
    memory:memory::Memory,
    graph_node: u64,
    graph_ticks: u64,
    scc_history: adaptive::Window,
    counts: BTreeMap<String, u64>,
    limits: FlightLimits,
    solver_limit: Option<u64>,
    carry: u64,
    probes: adaptive::Window,
    work: Work,
    selectors: u64,
    nodes: u64,
    bits: u32,
    samples: u32,
}

#[derive(Clone,Copy)]
pub struct FlightLimits {
    sample: Option<u64>,
    max_depth: usize,
    selector: Option<u64>,
    total: Option<u64>,
}
impl Default for FlightLimits {
    fn default() -> Self { Self { sample: None, max_depth: 256, selector: None, total: None } }
}
impl FlightLimits {
    fn stop(self, limit: Option<u64>, solver: u64, selectors: u64) -> Option<&'static str> {
        if limit.is_some_and(|v| solver >= v) { Some("cutoff") }
        else if self.selector.is_some_and(|v| selectors >= v) { Some("selector_cutoff") }
        else if self.total.is_some_and(|v| solver.saturating_add(selectors) >= v) { Some("total_cutoff") }
        else { None }
    }
    fn solver_limit(self, limit: Option<u64>, selectors: u64) -> Option<u64> {
        limit.into_iter().chain(self.total.map(|v|v.saturating_sub(selectors))).min()
    }
}

#[derive(Clone)]
pub struct PilotConfig {
    pub flight: FlightLimits,
    pub leaf_limit: usize,
    /// Opt in to the pre-reduction bit solver at depth zero.
    pub root_leaf: bool,
    pub fl_fss_reach: Option<f64>,
    pub fl_fss_metric: FlFssMetric,
    pub json_mode: bool,
    pub eval_all_branches: bool,
    pub start_label: String,
    pub start_depth: usize,
    pub start_flags: SubtreeFlags,
    pub profile_mode: PilotProfileMode,
    pub cutoff_ticks: Option<u64>,
    pub split_rule: SplitRule,
    pub ladder: Option<LadderSpec>,
    pub solo: bool,
}

impl Default for PilotConfig {
    fn default() -> Self {
        Self {
            flight: Default::default(),
            root_leaf: false,
            leaf_limit: 14,
            fl_fss_reach: Some(DEFAULT_FL_FSS_REACH),
            fl_fss_metric: FlFssMetric::Raw,
            json_mode: false,
            eval_all_branches: false,
            start_label: "root".to_string(),
            start_depth: 0,
            start_flags: SubtreeFlags::default(),
            profile_mode: PilotProfileMode::Auto,
            cutoff_ticks: None,
            split_rule: SplitRule::SpCube4,
            ladder: None,
            solo: false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CubeCover {
    Exact,
    Imperfect { missing: usize, overlap: usize, total: usize },
    TooWide { num_vars: usize },
}

/// Checks whether `cubes` forms a complete, pairwise-disjoint partition of all truth assignments
/// over the variables appearing in `cubes` (exact brute-force check up to 12 distinct variables).
pub fn check_cube_partition_cover(cubes: &[Vec<Lit>]) -> CubeCover {
    let mut vars: Vec<usize> = Vec::new();
    for c in cubes {
        for &l in c {
            let v = lit_var(l);
            if !vars.contains(&v) {
                vars.push(v);
            }
        }
    }
    let k = vars.len();
    if k == 0 {
        return CubeCover::Imperfect { missing: 1, overlap: 0, total: 1 };
    }
    if k > 12 {
        return CubeCover::TooWide { num_vars: k };
    }
    // Precompute (mask, val) for each cube (skipping internally contradictory cubes).
    let mut masks: Vec<(u16, u16)> = Vec::with_capacity(cubes.len());
    for c in cubes {
        let mut mask = 0u16;
        let mut val = 0u16;
        let mut contra = false;
        for &l in c {
            let bit = vars.iter().position(|&v| v == lit_var(l)).unwrap();
            let bmask = 1u16 << bit;
            let bval = if lit_is_neg(l) { 0u16 } else { bmask };
            if (mask & bmask) != 0 && (val & bmask) != bval {
                contra = true;
                break;
            }
            mask |= bmask;
            val |= bval;
        }
        if !contra {
            masks.push((mask, val));
        }
    }
    let total = 1usize << k;
    let mut missing = 0usize;
    let mut overlap = 0usize;
    for a in 0..total {
        let au = a as u16;
        let mut hits = 0usize;
        for &(m, v) in &masks {
            if (au & m) == v {
                hits += 1;
            }
        }
        if hits == 0 {
            missing += 1;
        } else if hits > 1 {
            overlap += 1;
        }
    }
    if missing == 0 && overlap == 0 {
        CubeCover::Exact
    } else {
        CubeCover::Imperfect { missing, overlap, total }
    }
}

#[derive(Clone, Default)]
enum Siblings {
    #[default]
    Empty,
    Ready(Vec<(String, Formula, Work)>),
    Planned {
        parent: Arc<Formula>,
        rule: SplitRule,
        cubes: std::iter::Enumerate<SplitCubes>,
        skip: Option<usize>,
        base: Work,
    },
}

impl Siblings {
    fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Ready(v) => v.len(),
            Self::Planned { cubes, skip, .. } => cubes.len() - usize::from(skip.is_some()),
        }
    }

    fn pop(&mut self) -> Option<(String, Formula, Work)> {
        match self {
            Self::Empty => None,
            Self::Ready(v) => v.pop(),
            Self::Planned { parent, rule, cubes, skip, base } => {
                for (i, cube) in cubes {
                    if *skip == Some(i) {
                        *skip = None;
                        continue;
                    }
                    if let Some(f) = restrict_formula_lits(parent, &cube) {
                        let mut work = *base;
                        work += transform_work(parent, Some(&f));
                        return Some((format!("{}:b{i}{}", rule.name(), format_cube(&cube)), f, work));
                    }
                }
                None
            }
        }
    }

    fn peek_labels(&self) -> Vec<String> {
        match self {
            Self::Empty => Vec::new(),
            Self::Ready(v) => v.iter().rev().map(|(l, _, _)| l.clone()).collect(),
            Self::Planned { rule, cubes, skip, .. } => {
                let mut out = Vec::new();
                for (i, cube) in cubes.clone() {
                    if *skip == Some(i) {
                        continue;
                    }
                    out.push(format!("{}:b{i}{}", rule.name(), format_cube(&cube)));
                }
                out
            }
        }
    }
}

#[derive(Clone)]
struct PilotFrame {
    formula: Formula,
    label: String,
    work: Work,
    depth: usize,
    subtree_flags: SubtreeFlags,
    siblings: Siblings,
    explored_siblings: Vec<String>,
}

fn active_in_tree_flags(frame: &PilotFrame, cfg: &PilotConfig, is_child: bool) -> Option<SubtreeFlags> {
    match cfg.profile_mode {
        PilotProfileMode::Full => None,
        PilotProfileMode::InTree => Some(SubtreeFlags {
            low_structure: false,
            ..frame.subtree_flags
        }),
        PilotProfileMode::LowStruct => Some(SubtreeFlags {
            low_structure: true,
            ..frame.subtree_flags
        }),
        PilotProfileMode::Auto => {
            if frame.depth > 0 || is_child {
                Some(frame.subtree_flags)
            } else {
                None
            }
        }
    }
}

fn effective_profile_label(frame: &PilotFrame, cfg: &PilotConfig, is_child: bool) -> &'static str {
    match active_in_tree_flags(frame, cfg, is_child) {
        None => "full",
        Some(fl) if fl.low_structure => "low",
        Some(_) => "tree",
    }
}

fn active_profile_label(frame: &PilotFrame, cfg: &PilotConfig) -> &'static str {
    effective_profile_label(frame, cfg, false)
}

fn make_rfs_cfg(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    is_child: bool,
    max_cache_ticks: Option<u64>,
) -> RfsConfig {
    RfsConfig {
        leaf_limit: cfg.leaf_limit,
        root_leaf: cfg.root_leaf,
        trace_depth: None,
        ladder: cfg.ladder.clone(),
        split_rule: cfg.split_rule,
        fl_fss_reach: cfg.fl_fss_reach,
        fl_fss_metric: cfg.fl_fss_metric,
        start_in_tree: active_in_tree_flags(frame, cfg, is_child),
        max_cache_ticks,
    }
}

fn make_reduce_cfg(frame: &PilotFrame, cfg: &PilotConfig, pass_name: &str) -> Result<ReduceConfig, String> {
    let leaf_cap = cfg.leaf_limit.min(MAX_LEAF_LIMIT);
    let base = match active_in_tree_flags(frame, cfg, false) {
        None => ReduceConfig::full(),
        Some(fl) => ReduceConfig::in_tree(fl.has_xor, fl.has_amo, true, true, fl.low_structure)
            .with_leaf_bailout(leaf_cap),
    };
    if pass_name == "full" {
        let mut rcfg = base
            .with_fl_fss_reach(cfg.fl_fss_reach)
            .with_fl_fss_metric(cfg.fl_fss_metric);
        if let Some(ref l) = cfg.ladder {
            rcfg = rcfg.with_ladder(l.clone());
        }
        Ok(rcfg)
    } else {
        let ladder_str = if pass_name == "t0" { "none" } else { pass_name };
        let l = LadderSpec::parse(ladder_str).map_err(|e| format!("Invalid pass '{pass_name}': {e}"))?;
        Ok(base.with_ladder(l).with_fl_fss_reach(None).with_fl_fss_metric(cfg.fl_fss_metric))
    }
}

fn formula_metrics(f: &Formula, reach: Option<f64>, metric: FlFssMetric) -> (FormulaSnap, f64, f64, f64, bool, f64) {
    let snap = FormulaSnap::of(f);
    let n = snap.vars.max(1) as f64;
    let a_tot = snap.clauses as f64 / n;
    let a2 = snap.bins as f64 / n;
    let m2_eff = effective_binary_count(f);
    let eff_m2 = match metric {
        FlFssMetric::Raw => snap.bins as f64,
        FlFssMetric::Effective => m2_eff,
    };
    let deficit = FL_FSS_CRITICAL_ALPHA2 * (snap.vars as f64) - eff_m2;
    let fl_open = fl_passes_fss_gate_with_metric(f, reach, metric);
    (snap, a_tot, a2, deficit, fl_open, m2_eff)
}

fn format_cube(cube: &[Lit]) -> String {
    let parts: Vec<String> = cube.iter().map(|&l| lit_to_dimacs(l).to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn format_cubes(cubes: &[Vec<Lit>]) -> String {
    let parts: Vec<String> = cubes.iter().map(|c| format_cube(c)).collect();
    parts.join(" | ")
}

fn format_cover(cov: CubeCover) -> String {
    match cov {
        CubeCover::Exact => "EXACT".to_string(),
        CubeCover::Imperfect { missing, overlap, total } => {
            format!("WARNING(missing={missing}/{total}, overlap={overlap}/{total})")
        }
        CubeCover::TooWide { num_vars } => format!("UNCHECKED({num_vars} vars > 12)"),
    }
}

fn json_lits(lits: &[Lit]) -> String {
    let mut s = String::from("[");
    for (i, &l) in lits.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&lit_to_dimacs(l).to_string());
    }
    s.push(']');
    s
}

fn json_i32s(vals: &[i32]) -> String {
    let mut s = String::from("[");
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&v.to_string());
    }
    s.push(']');
    s
}

fn json_cubes(cubes: &[Vec<Lit>]) -> String {
    let mut s = String::from("[");
    for (i, c) in cubes.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&json_lits(c));
    }
    s.push(']');
    s
}

fn json_branches(per: &[(String, String, u64, u64, u64)]) -> String {
    let mut s = String::from("[");
    for (i, (lbl, v, n, sp, tk)) in per.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&format!(
            "{{\"label\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{}}}",
            json_escape(lbl),
            json_escape(v),
            n,
            sp,
            tk
        ));
    }
    s.push(']');
    s
}

fn emit_error<W: Write>(out: &mut W, json_mode: bool, cmd: &str, msg: &str) {
    if json_mode {
        let _ = writeln!(
            out,
            "{{\"event\":\"error\",\"cmd\":\"{}\",\"message\":\"{}\"}}",
            json_escape(cmd),
            json_escape(msg)
        );
    } else {
        let _ = writeln!(out, "{msg}");
    }
}

fn emit_info<W: Write>(out: &mut W, json_mode: bool, event: &str, msg: &str) {
    if json_mode {
        let _ = writeln!(
            out,
            "{{\"event\":\"{}\",\"message\":\"{}\"}}",
            json_escape(event),
            json_escape(msg)
        );
    } else {
        let _ = writeln!(out, "{msg}");
    }
}

fn top_degree_vars(f: &Formula, k: usize) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let mut deg = vec![0usize; f.num_vars + 1];
    let mut bdeg = vec![0usize; f.num_vars + 1];
    for &u in &f.unit_lits {
        let v = lit_var(u);
        if v <= f.num_vars {
            deg[v] += 1;
        }
    }
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let is_bin = cl.len() == 2;
        for &l in cl {
            let v = lit_var(l);
            deg[v] += 1;
            if is_bin {
                bdeg[v] += 1;
            }
        }
    }
    let mut vars: Vec<usize> = (1..=f.num_vars).filter(|&v| deg[v] > 0).collect();
    vars.sort_by(|&a, &b| (deg[b], bdeg[b]).cmp(&(deg[a], bdeg[a])));
    vars.truncate(k);
    (vars, deg, bdeg)
}

fn parse_assumptions(spec: &str, f: &Formula) -> Result<Vec<Lit>, String> {
    Ok(policy_assumptions(spec, f)?)
}

fn policy_assumptions(spec: &str, f: &Formula) -> Result<Vec<Lit>, StepError> {
    let lits = policy_lits(spec, f.num_vars)?;
    let mut active = vec![false; f.num_vars + 1];
    for &l in f.unit_lits.iter().chain(&f.lit_slab) {
        active[lit_var(l)] = true;
    }
    for &l in &lits {
        let v = lit_var(l);
        if !active[v] {
            return Err(StepError::Target("inactive", format!("Variable {v} is inactive in this formula. Undo or apply assumptions together before reduction.")));
        }
    }
    Ok(lits)
}

fn parse_lits_in_range(spec: &str, num_vars: usize) -> Result<Vec<Lit>, String> {
    Ok(policy_lits(spec, num_vars)?)
}

fn policy_lits(spec: &str, num_vars: usize) -> Result<Vec<Lit>, StepError> {
    let mut lits = Vec::new();
    for tok in spec.split_whitespace() {
        let d: i32 = tok
            .parse()
            .map_err(|_| format!("Invalid literal: {tok}"))?;
        if d == 0 {
            return Err("Literal cannot be 0".into());
        }
        if d == i32::MIN { return Err("Invalid literal magnitude".into()); }
        let l = lit_from_dimacs(d);
        if lit_var(l) == 0 || lit_var(l) > num_vars {
            return Err(StepError::Target("out_of_range", format!("Literal {d} out of range 1..={num_vars}")));
        }
        lits.push(l);
    }
    if lits.is_empty() {
        return Err("No literals provided".into());
    }
    Ok(lits)
}

fn run_t0_probe(f: &Formula, lits: &[Lit]) -> (String, Option<Formula>, Work) {
    let Some(restricted) = restrict_formula_lits(f, lits) else {
        return ("UNSAT(restrict)".to_string(), None, transform_work(f, None));
    };
    let bb = Arc::new(GlobalBlackboard::new(restricted.num_vars));
    let rcfg = ReduceConfig::full()
        .with_ladder(LadderSpec::parse("none").unwrap())
        .with_fl_fss_reach(None);
    let (outcome, rstats) = reduce_with_config(&restricted, &bb, rcfg);
    let mut work = transform_work(f, Some(&restricted));
    work += rstats.work;
    match outcome {
        ReduceOutcome::Unsat => ("UNSAT(t0)".to_string(), None, work),
        ReduceOutcome::Sat(_) => ("SAT(t0)".to_string(), None, work),
        ReduceOutcome::Reduced(rf, _) => ("UNDECIDED".to_string(), Some(rf), work),
    }
}

type BranchRow = (String, String, u64, u64, u64);

#[derive(Clone, Debug, Default)]
struct ResidualSummary {
    vars: usize,
    clauses: usize,
    lits: usize,
    bins: usize,
    max_len: usize,
    depth: usize,
    ticks: u64,
}

impl ResidualSummary {
    fn of(f: &Formula, depth: usize, ticks: u64) -> Self {
        let s = FormulaSnap::of(f);
        let mut max_len = 0usize;
        for cid in 0..f.num_clauses() {
            max_len = max_len.max(f.clause(cid).len());
        }
        Self { vars: s.vars, clauses: s.clauses, lits: s.lits, bins: s.bins, max_len, depth, ticks }
    }

    fn json(&self) -> String {
        format!(
            r#"{{"vars":{},"clauses":{},"lits":{},"bins":{},"max_len":{},"depth":{},"ticks":{}}}"#,
            self.vars, self.clauses, self.lits, self.bins, self.max_len, self.depth, self.ticks
        )
    }

    fn summary(&self) -> String {
        format!(
            "residual vars={} clauses={} lits={} bins={} max_len={} depth={} ticks={}",
            self.vars, self.clauses, self.lits, self.bins, self.max_len, self.depth, self.ticks
        )
    }
}

#[derive(Default, Clone)]
struct Score {
    model: Option<Vec<u8>>,
    leaf: crate::rfs::LeafStats,
    nodes: u64,
    splits: u64,
    opening: Work,
    downstream: Work,
    sat: bool,
    stopped: bool,
    incomplete: bool,
    stop_reason: Option<&'static str>,
    open_branches: u64,
    residual: Option<ResidualSummary>,
    partial_cover: bool,
    all_branches: bool,
    branches: Vec<BranchRow>,
}

impl Score {
    fn ticks(&self) -> u64 {
        let mut total = self.opening;
        total += self.downstream;
        total.cache_ticks()
    }

    fn verdict(&self) -> &'static str {
        if self.stopped {
            if matches!(self.stop_reason, Some("max_depth" | "fuel")) { "STOPPED" } else { "CUTOFF" }
        } else if self.sat { "SAT" }
        else if self.incomplete { "INCOMPLETE" }
        else if self.partial_cover { "PARTIAL" }
        else { "UNSAT" }
    }

    fn details(&self) -> String {
        let mv = self.opening.cache_ticks();
        // Assign the final partial cache-line carry to the downstream cost.
        let down = self.ticks().saturating_sub(mv);
        let logical = if self.sat { "SAT" }
            else if self.stopped || self.partial_cover || self.incomplete { "UNKNOWN" }
            else { "UNSAT" };
        let complete = !self.stopped && !self.incomplete;
        let mut out = format!("\"move_ticks\":{mv},\"downstream_ticks\":{down},\"complete\":{complete},\"logical_verdict\":\"{logical}\"");
        if self.incomplete {
            out.push_str(&format!(",\"incomplete\":true,\"open_branches\":{}", self.open_branches));
        }
        if let Some(reason) = self.stop_reason {
            out.push_str(&format!(",\"stop_reason\":\"{}\"", json_escape(reason)));
        }
        if let Some(ref res) = self.residual {
            out.push_str(&format!(",\"residual\":{}", res.json()));
        }
        out.push_str(&format!(r#","leaf":{},"accounting_version":"{}""#, self.leaf.json(), crate::work::ACCOUNTING_VERSION));
        out
    }

    fn solve(&mut self, f: &Formula, mut cfg: RfsConfig) -> (&'static str, u64, u64) {
        if let Some(limit) = cfg.max_cache_ticks {
            cfg.max_cache_ticks = Some(limit.saturating_sub(self.ticks()));
        }
        let (out, stats, _) = solve_rfs_parallel_obs(f, cfg, 1, None);
        self.nodes += stats.nodes;
        self.splits += stats.splits;
        self.downstream += stats.work;
        self.leaf.merge(&stats.leaf_stats);
        let verdict = match out {
            SolveOutcome::Sat(m) => {
                self.model = Some(m);
                self.sat = true;
                "SAT"
            }
            SolveOutcome::Unsat => "UNSAT",
            SolveOutcome::Interrupted => {
                self.stopped = true;
                "CUTOFF"
            }
        };
        (verdict, stats.nodes, stats.splits)
    }
}

fn eval_single_formula(f: &Formula, cfg: RfsConfig, opening: Work) -> Score {
    let mut score = Score { opening, ..Score::default() };
    score.solve(f, cfg);
    score
}

fn eval_branches(
    parent: &Formula,
    branches: impl IntoIterator<Item = (String, Option<Formula>)>,
    opening: Work,
    cfg: RfsConfig,
    eval_all: bool,
) -> Score {
    let mut score = Score { opening, all_branches: eval_all, ..Score::default() };
    let mut branches = branches.into_iter();
    loop {
        if branches.size_hint().1 == Some(0) { break; }
        let before = score.ticks();
        if cfg.max_cache_ticks.is_some_and(|lim| before >= lim) {
            score.stopped = true;
            break;
        }
        let Some((label, child)) = branches.next() else { break; };
        score.opening += transform_work(parent, child.as_ref());
        let (verdict, n, sp) = match child {
            None => ("UNSAT(imm)", 0, 0),
            Some(f) => score.solve(&f, cfg),
        };
        let cost = score.ticks().saturating_sub(before);
        score.branches.push((label, verdict.into(), n, sp, cost));
        if score.stopped || (score.sat && !eval_all) { break; }
    }
    score.partial_cover = score.branches.is_empty();
    score
}

#[derive(Clone)]
enum ExplainMove {
    Autopilot,
    Split(SplitRule),
    Var(usize),
    Eq(usize, usize),
    Xor3(usize, usize, usize),
    XorK(Vec<usize>),
    Card(Vec<Lit>, usize),
    Clause(Vec<Lit>),
    DefOr(Lit, Lit),
    DefOr1(Lit, Lit),
    DefAnd(Lit, Lit),
    DefXor(usize, usize),
    DefIte(Lit, Lit, Lit),
    Bva(Vec<Lit>),
    AddClause(Vec<Lit>, bool),
    ResPair(usize, usize),
    HbrPair(Lit, Lit),
    HbrAll(usize),
    Bridge(Lit, Lit),
    DelClause(usize, bool),
    Assume(Vec<Lit>),
    Subst(usize, Lit),
    Resolve(usize, usize),
}

struct SharedBuf(Arc<Mutex<Vec<u8>>>);

impl Write for SharedBuf {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn extract_json_str<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("\"{}\":\"", key);
    let start = line.find(&pat)? + pat.len();
    let rest = &line[start..];
    let end = rest.find('"')?;
    Some(&rest[..end])
}

fn extract_json_u64(slice: &str, key: &str) -> Option<u64> {
    let pat = format!("\"{}\":", key);
    let start = slice.find(&pat)? + pat.len();
    let rest = &slice[start..];
    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
    rest[..end].parse::<u64>().ok()
}

fn extract_work_delta_ticks(line: &str) -> u64 {
    let Some(pos) = line.find("\"work_delta\":") else { return 0; };
    let rest = &line[pos..];
    let end = rest.find('}').unwrap_or(rest.len());
    extract_json_u64(&rest[..end], "ticks").unwrap_or(0)
}

#[derive(Default)]
struct ExplainBranch {
    label: String,
    verdict: &'static str,
    nodes: u64,
    splits: u64,
    ticks: u64,
    decisive: BTreeMap<String, u64>,
}

struct ExplainSummary {
    verdict: &'static str,
    profile: &'static str,
    nodes: u64,
    splits: u64,
    opening_ticks: u64,
    total_ticks: u64,
    pass_ticks: BTreeMap<String, (u64, u64, u64)>,
    decisive: BTreeMap<String, u64>,
    branches: Vec<ExplainBranch>,
}

fn parse_obs_lines(
    raw: &[u8],
    pass_ticks: &mut BTreeMap<String, (u64, u64, u64)>,
    decisive: &mut BTreeMap<String, u64>,
    branch_decisive: Option<&mut BTreeMap<String, u64>>,
) {
    let mut b_dec = branch_decisive;
    let text = String::from_utf8_lossy(raw);
    for line in text.lines() {
        let Some(ev_type) = extract_json_str(line, "type") else { continue; };
        match ev_type {
            "pass_end" => {
                let name = extract_json_str(line, "pass").unwrap_or("pass");
                let tk = extract_work_delta_ticks(line);
                let ded = extract_json_u64(line, "perm_deductions").unwrap_or(0);
                let e = pass_ticks.entry(name.to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
                e.2 += ded;
                let out = extract_json_str(line, "outcome").unwrap_or("");
                if out == "unsat" || out == "sat" {
                    let key = format!("{name}:{out}");
                    *decisive.entry(key.clone()).or_default() += 1;
                    if let Some(bd) = b_dec.as_mut() {
                        *bd.entry(key).or_default() += 1;
                    }
                }
            }
            "work" => {
                let op = extract_json_str(line, "op").unwrap_or("work");
                let tk = extract_work_delta_ticks(line);
                let e = pass_ticks.entry(op.to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
            }
            "branch_split" => {
                let tk = extract_work_delta_ticks(line);
                let e = pass_ticks.entry("split".to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
            }
            "leaf_solve" => {
                let tk = extract_work_delta_ticks(line);
                let e = pass_ticks.entry("leaf".to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
                let out = extract_json_str(line, "outcome").unwrap_or("");
                if out == "unsat" || out == "sat" {
                    let key = format!("leaf:{out}");
                    *decisive.entry(key.clone()).or_default() += 1;
                    if let Some(bd) = b_dec.as_mut() {
                        *bd.entry(key).or_default() += 1;
                    }
                }
            }
            "node_exit" => {
                let reason = extract_json_str(line, "stop_reason").unwrap_or("");
                let out = extract_json_str(line, "outcome").unwrap_or("");
                if reason == "no_plan" && out == "sat" {
                    let key = "no_plan:sat".to_string();
                    *decisive.entry(key.clone()).or_default() += 1;
                    if let Some(bd) = b_dec.as_mut() {
                        *bd.entry(key).or_default() += 1;
                    }
                }
            }
            _ => {}
        }
    }
}

fn solve_with_explain_obs(
    f: &Formula,
    cfg: RfsConfig,
    pass_ticks: &mut BTreeMap<String, (u64, u64, u64)>,
    decisive: &mut BTreeMap<String, u64>,
    branch_decisive: Option<&mut BTreeMap<String, u64>>,
) -> (SolveOutcome, crate::rfs::RfsStats) {
    let buf = Arc::new(Mutex::new(Vec::<u8>::new()));
    let obs = Arc::new(Observatory::from_writer(Box::new(SharedBuf(Arc::clone(&buf))), ObsLevel::Passes));
    let (out, stats, _) = solve_rfs_parallel_obs(f, cfg, 1, Some(&obs));
    obs.flush();
    let raw = buf.lock().unwrap();
    parse_obs_lines(&raw, pass_ticks, decisive, branch_decisive);
    (out, stats)
}

fn explain_move_run(
    f: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    mv: &ExplainMove,
    lim: Option<u64>,
) -> Result<ExplainSummary, String> {
    // Some formula helpers also return None for malformed operands. Validate
    // those before treating a failed construction as a logical contradiction.
    use crate::pilot_ops::validate_distinct_lits;
    match mv {
        ExplainMove::DefOr(a, b) | ExplainMove::DefOr1(a, b) | ExplainMove::DefAnd(a, b) =>
            validate_distinct_lits(f, &[*a, *b], "definition")?,
        ExplainMove::DefIte(c, t, e) =>
            validate_distinct_lits(f, &[*c, *t, *e], "def-ite")?,
        ExplainMove::Bva(lits) => validate_distinct_lits(f, lits, "bva")?,
        _ => {}
    }
    let is_branching = matches!(
        mv,
        ExplainMove::Split(_)
            | ExplainMove::Var(_)
            | ExplainMove::Eq(..)
            | ExplainMove::Xor3(..)
            | ExplainMove::XorK(_)
            | ExplainMove::Card(..)
            | ExplainMove::Clause(_)
    );
    let eff_prof = effective_profile_label(frame, cfg, is_branching);
    let rfs_cfg = make_rfs_cfg(frame, cfg, is_branching, lim);
    let mut pass_ticks: BTreeMap<String, (u64, u64, u64)> = BTreeMap::new();
    let mut decisive: BTreeMap<String, u64> = BTreeMap::new();

    if !is_branching {
        let (target, opening, label_op) = match mv {
            ExplainMove::Autopilot => (Some(f.clone()), Work::default(), None),
            ExplainMove::DefOr(l1, l2) => {
                let res = define_or(f, *l1, *l2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_or"))
            }
            ExplainMove::DefOr1(l1, l2) => {
                let res = define_or_onesided(f, *l1, *l2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_or1"))
            }
            ExplainMove::DefAnd(l1, l2) => {
                let res = define_and(f, *l1, *l2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_and"))
            }
            ExplainMove::DefXor(v1, v2) => {
                let res = define_xor2(f, *v1, *v2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_xor"))
            }
            ExplainMove::DefIte(c, t, e) => {
                let res = define_ite(f, *c, *t, *e).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_ite"))
            }
            ExplainMove::Bva(lits) => {
                let (nf, _, _, _) = define_bva(f, lits)
                    .ok_or_else(|| "No complete biclique matched for bva".to_string())?;
                let ow = transform_work(f, Some(&nf));
                (Some(nf), ow, Some("move:bva"))
            }
            ExplainMove::AddClause(lits, req_rup) => {
                let (res, rup) = add_lemma_clause(f, lits, *req_rup)?;
                let ow = rup.move_work(f, res.as_ref());
                (res, ow, Some("move:add_clause"))
            }
            ExplainMove::ResPair(c1, c2) => {
                let res = resolve_clause_pair(f, *c1, *c2)?.map(|(nf, _, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:res_pair"))
            }
            ExplainMove::HbrPair(l1, l2) => {
                let res = apply_hbr_pair(f, *l1, *l2)?.map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:hbr"))
            }
            ExplainMove::HbrAll(max_add) => {
                let res = apply_hbr_all(f, *max_add).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:hbr"))
            }
            ExplainMove::Bridge(l1, l2) => {
                let res = apply_bridge(f, *l1, *l2)?.map(|br| match br {
                    BridgeResult::Hbr { formula, .. }
                    | BridgeResult::Factorized { formula, .. } => formula,
                });
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:bridge"))
            }
            ExplainMove::DelClause(cid, req_rup) => {
                let (nf, _, rup) = delete_clause(f, *cid, *req_rup)?;
                let ow = rup.move_work(f, Some(&nf));
                (Some(nf), ow, Some("move:del_clause"))
            }
            ExplainMove::Assume(lits) => {
                let res = restrict_formula_lits(f, lits);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:assume"))
            }
            ExplainMove::Subst(v, lit) => {
                let res = substitute_equiv(f, lit_var(*lit), *v, lit_is_neg(*lit));
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:subst"))
            }
            ExplainMove::Resolve(v, max_res) => {
                let res = resolve_var(f, *v, *max_res)?.map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:resolve"))
            }
            _ => unreachable!(),
        };
        let opening_ticks = opening.cache_ticks();
        if let Some(op_name) = label_op {
            if opening_ticks > 0 {
                let e = pass_ticks.entry(op_name.to_string()).or_default();
                e.0 += 1;
                e.1 += opening_ticks;
            }
        }
        let Some(tf) = target else {
            *decisive.entry("imm:unsat".to_string()).or_default() += 1;
            return Ok(ExplainSummary {
                verdict: "UNSAT",
                profile: eff_prof,
                nodes: 0,
                splits: 0,
                opening_ticks,
                total_ticks: opening_ticks,
                pass_ticks,
                decisive,
                branches: Vec::new(),
            });
        };
        let mut scfg = rfs_cfg;
        if let Some(l) = scfg.max_cache_ticks {
            scfg.max_cache_ticks = Some(l.saturating_sub(opening_ticks));
        }
        let (out, stats) = solve_with_explain_obs(&tf, scfg, &mut pass_ticks, &mut decisive, None);
        let mut tot = opening;
        tot += stats.work;
        let verdict = match out {
            SolveOutcome::Sat(_) => "SAT",
            SolveOutcome::Unsat => "UNSAT",
            SolveOutcome::Interrupted => "CUTOFF",
        };
        return Ok(ExplainSummary {
            verdict,
            profile: eff_prof,
            nodes: stats.nodes,
            splits: stats.splits,
            opening_ticks,
            total_ticks: tot.cache_ticks(),
            pass_ticks,
            decisive,
            branches: Vec::new(),
        });
    }

    let (opening_init, branch_items): (Work, Vec<(String, Option<Formula>)>) = match mv {
        ExplainMove::Split(rule) => {
            let plan = split_cubes(f, *rule);
            if plan.len() == 0 {
                return Err(format!("No split plan for rule '{}'", rule.name()));
            }
            let ow = estimate_split_work(f, *rule);
            let items = plan.enumerate().map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, &c))).collect();
            (ow, items)
        }
        ExplainMove::Var(v) => {
            let lp = lit_pos(*v);
            let ln = lit_neg(lp);
            (Work::default(), vec![
                (format!("[+{v}]"), restrict_formula_lits(f, &[lp])),
                (format!("[-{v}]"), restrict_formula_lits(f, &[ln])),
            ])
        }
        ExplainMove::Eq(v1, v2) => (Work::default(), vec![
            (format!("({v1}=={v2})"), substitute_equiv(f, *v1, *v2, false)),
            (format!("({v1}!={v2})"), substitute_equiv(f, *v1, *v2, true)),
        ]),
        ExplainMove::Xor3(v1, v2, v3) => (Work::default(), vec![
            (format!("({v1}^{v2}^{v3}==0)"), add_xor3_parity(f, *v1, *v2, *v3, false)),
            (format!("({v1}^{v2}^{v3}==1)"), add_xor3_parity(f, *v1, *v2, *v3, true)),
        ]),
        ExplainMove::XorK(vars) => {
            let vstr = vars.iter().map(|v| v.to_string()).collect::<Vec<_>>().join("^");
            let even = add_xor_parity(f, vars, false)?.map(|(nf, _, _)| nf);
            let odd = add_xor_parity(f, vars, true)?.map(|(nf, _, _)| nf);
            (Work::default(), vec![
                (format!("({vstr}==0)"), even),
                (format!("({vstr}==1)"), odd),
            ])
        }
        ExplainMove::Card(lits, bound) => {
            let le = add_at_most_k(f, lits, *bound)?.map(|(nf, _, _)| nf);
            let ge = add_at_least_k(f, lits, bound + 1)?.map(|(nf, _, _)| nf);
            (Work::default(), vec![
                (format!("card<={bound}{}", format_cube(lits)), le),
                (format!("card>={}{}", bound + 1, format_cube(lits)), ge),
            ])
        }
        ExplainMove::Clause(lits) => {
            let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
            (Work::default(), vec![
                (format!("+clause{}", format_cube(lits)), add_clause_to_formula(f, lits)),
                (format!("~clause{}", format_cube(&neg)), restrict_formula_lits(f, &neg)),
            ])
        }
        _ => unreachable!(),
    };

    let mut opening = opening_init;
    let mut downstream = Work::default();
    let mut nodes = 0u64;
    let mut splits = 0u64;
    let mut sat = false;
    let mut stopped = false;
    let mut branches = Vec::with_capacity(branch_items.len());

    let init_tk = opening.cache_ticks();
    if init_tk > 0 {
        let e = pass_ticks.entry("move:split".to_string()).or_default();
        e.0 += 1;
        e.1 += init_tk;
    }

    for (blabel, child_opt) in branch_items {
        let mut cur_tot = opening;
        cur_tot += downstream;
        let before = cur_tot.cache_ticks();
        if lim.is_some_and(|l| before >= l) {
            stopped = true;
            break;
        }
        let rw = transform_work(f, child_opt.as_ref());
        let rw_tk = rw.cache_ticks();
        if rw_tk > 0 {
            let e = pass_ticks.entry("move:restrict".to_string()).or_default();
            e.0 += 1;
            e.1 += rw_tk;
        }
        opening += rw;
        let mut b_dec: BTreeMap<String, u64> = BTreeMap::new();
        let (b_verdict, b_nodes, b_splits) = match child_opt {
            None => {
                *decisive.entry("imm:unsat".to_string()).or_default() += 1;
                *b_dec.entry("imm:unsat".to_string()).or_default() += 1;
                ("UNSAT(imm)", 0, 0)
            }
            Some(bf) => {
                let mut bcfg = rfs_cfg.clone();
                if let Some(l) = lim {
                    let mut now_tot = opening;
                    now_tot += downstream;
                    bcfg.max_cache_ticks = Some(l.saturating_sub(now_tot.cache_ticks()));
                }
                let (out, stats) = solve_with_explain_obs(&bf, bcfg, &mut pass_ticks, &mut decisive, Some(&mut b_dec));
                nodes += stats.nodes;
                splits += stats.splits;
                downstream += stats.work;
                let bv = match out {
                    SolveOutcome::Sat(_) => { sat = true; "SAT" }
                    SolveOutcome::Unsat => "UNSAT",
                    SolveOutcome::Interrupted => { stopped = true; "CUTOFF" }
                };
                (bv, stats.nodes, stats.splits)
            }
        };
        let mut after_tot = opening;
        after_tot += downstream;
        let b_cost = after_tot.cache_ticks().saturating_sub(before);
        branches.push(ExplainBranch {
            label: blabel,
            verdict: b_verdict,
            nodes: b_nodes,
            splits: b_splits,
            ticks: b_cost,
            decisive: b_dec,
        });
        if stopped || (sat && !cfg.eval_all_branches) {
            break;
        }
    }

    let mut total = opening;
    total += downstream;
    let verdict = if stopped { "CUTOFF" } else if sat { "SAT" } else { "UNSAT" };
    Ok(ExplainSummary {
        verdict,
        profile: eff_prof,
        nodes,
        splits,
        opening_ticks: opening.cache_ticks(),
        total_ticks: total.cache_ticks(),
        pass_ticks,
        decisive,
        branches,
    })
}

fn format_decisive_text(dec: &BTreeMap<String, u64>) -> String {
    if dec.is_empty() {
        return "none".to_string();
    }
    dec.iter().map(|(k, v)| format!("{k}({v})")).collect::<Vec<_>>().join(", ")
}

fn format_decisive_json(dec: &BTreeMap<String, u64>) -> String {
    let inner = dec
        .iter()
        .map(|(k, v)| format!("\"{}\":{v}", json_escape(k)))
        .collect::<Vec<_>>()
        .join(",");
    format!("{{{inner}}}")
}

fn write_sweep<W: Write>(
    out: &mut W,
    event: &str,
    k: usize,
    json: bool,
    base_prof: &'static str,
    child_prof: &'static str,
    mut rows: Vec<(String, Score, ExplainMove)>,
    wall: f64,
) -> Vec<(String, ExplainMove)> {
    let base = &rows[0].1;
    let baseline = (!base.stopped && base.ticks() > 0).then_some(base.ticks());
    let mut ranked = Vec::new();
    let mut ranked_moves = Vec::new();
    let mut incomplete = Vec::new();
    let mut exhaustive = Vec::new();
    rows.sort_by_key(|(_, s, _)| s.ticks());
    for (name, score, mv) in rows {
        let tk = score.ticks();
        let separate = score.all_branches && score.sat;
        let ratio = baseline.filter(|_| !score.stopped && !separate)
            .map(|b| format!("{:.4}", tk as f64 / b as f64));
        let is_ranked = !score.stopped && !separate;
        if is_ranked {
            ranked_moves.push((name.clone(), mv));
        }
        let bucket = if score.stopped { &mut incomplete }
            else if separate { &mut exhaustive } else { &mut ranked };
        let (v, n, sp) = (score.verdict(), score.nodes, score.splits);
        let line = if json {
            format!("{{\"move\":\"{}\",\"verdict\":\"{v}\",\"nodes\":{n},\"splits\":{sp},\"cache_ticks\":{tk},{},\"ratio\":{}}}",
                json_escape(&name), score.details(), ratio.as_deref().unwrap_or("null"))
        } else {
            let suffix = ratio.map(|r| format!(" ({r}x)")).unwrap_or_default();
            format!("  {name:26} -> {v:6} | Nodes={n:4} Splits={sp:4} CacheTicks={tk:11}{suffix}")
        };
        bucket.push(line);
    }
    if json {
        let base = baseline.map(|b| b.to_string()).unwrap_or_else(|| "null".into());
        let _ = writeln!(out,
            "{{\"event\":\"{event}\",\"k\":{k},\"profile\":\"{base_prof}\",\"child_profile\":\"{child_prof}\",\"baseline_ticks\":{base},\"wall_ms\":{wall:.3},\"ranked\":[{}],\"all_branch_scores\":[{}],\"incomplete\":[{}]}}",
            ranked.join(","), exhaustive.join(","), incomplete.join(","));
    } else {
        let _ = writeln!(out, "{event} (k={k}, prof={base_prof}, child_prof={child_prof}, wall={wall:.1}ms)");
        for (label, lines) in [("Ranked", ranked), ("All branches", exhaustive), ("Incomplete", incomplete)] {
            if !lines.is_empty() { let _ = writeln!(out, "{label}\n{}", lines.join("\n")); }
        }
    }
    ranked_moves
}

struct CoPair {
    v1: usize,
    v2: usize,
    count: usize,
    weight: usize,
    dom_l1: i32,
    dom_l2: i32,
    dom_count: usize,
}

struct BridgePair {
    v1: usize,
    v2: usize,
    shared_bins: usize,
}

struct PartialXor3 {
    v1: usize,
    v2: usize,
    v3: usize,
    rhs: u8,
    present: usize,
    missing: Vec<[i32; 3]>,
}

struct WaveEntry {
    lit: i32,
    status: String,
    n: usize,
    dn: isize,
    m2: usize,
    dm2: isize,
    fss_deficit: f64,
    d_deficit: f64,
    fl_open: bool,
    ticks: u64,
}

fn discover_pairs(f: &Formula, k: usize) -> (Vec<CoPair>, Vec<BridgePair>) {
    let mut pair_counts: BTreeMap<(usize, usize), (usize, usize)> = BTreeMap::new();
    let mut lit_pair_counts: BTreeMap<(usize, usize), BTreeMap<(i32, i32), usize>> = BTreeMap::new();
    let mut bin_adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); f.num_vars + 1];

    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        if cl.len() == 2 {
            let v1 = lit_var(cl[0]);
            let v2 = lit_var(cl[1]);
            if v1 != v2 && v1 <= f.num_vars && v2 <= f.num_vars {
                bin_adj[v1].insert(v2);
                bin_adj[v2].insert(v1);
            }
        } else if (3..=6).contains(&cl.len()) {
            let w = 60usize / (cl.len() - 1);
            let mut lits: [i32; 6] = [0; 6];
            let len = cl.len();
            for i in 0..len {
                lits[i] = lit_to_dimacs(cl[i]);
            }
            lits[..len].sort_by_key(|x| x.unsigned_abs());
            for i in 0..len {
                for j in (i + 1)..len {
                    let u = lits[i].unsigned_abs() as usize;
                    let v = lits[j].unsigned_abs() as usize;
                    if u < v {
                        let e = pair_counts.entry((u, v)).or_insert((0, 0));
                        e.0 += 1;
                        e.1 += w;
                        *lit_pair_counts
                            .entry((u, v))
                            .or_default()
                            .entry((lits[i], lits[j]))
                            .or_insert(0) += 1;
                    }
                }
            }
        }
    }

    let mut co_pairs: Vec<CoPair> = pair_counts
        .into_iter()
        .map(|((v1, v2), (count, weight))| {
            let mut best_lp = (v1 as i32, v2 as i32);
            let mut best_c = 0usize;
            if let Some(m) = lit_pair_counts.get(&(v1, v2)) {
                for (&lp, &c) in m {
                    if c > best_c {
                        best_c = c;
                        best_lp = lp;
                    }
                }
            }
            CoPair {
                v1,
                v2,
                count,
                weight,
                dom_l1: best_lp.0,
                dom_l2: best_lp.1,
                dom_count: best_c,
            }
        })
        .collect();
    co_pairs.sort_by(|a, b| {
        (b.weight, b.count, b.dom_count, a.v1, a.v2).cmp(&(a.weight, a.count, a.dom_count, b.v1, b.v2))
    });
    co_pairs.truncate(k);

    // Non-adjacent binary-bridge pairs: share binary neighbors without being directly linked.
    let mut shared: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for w in 1..=f.num_vars {
        let nbrs: Vec<usize> = bin_adj[w].iter().copied().collect();
        if nbrs.len() > 64 {
            continue;
        }
        for i in 0..nbrs.len() {
            for j in (i + 1)..nbrs.len() {
                let u = nbrs[i];
                let v = nbrs[j];
                if !bin_adj[u].contains(&v) {
                    *shared.entry((u, v)).or_insert(0) += 1;
                }
            }
        }
    }
    let mut bridge_pairs: Vec<BridgePair> = shared
        .into_iter()
        .map(|((v1, v2), shared_bins)| BridgePair { v1, v2, shared_bins })
        .collect();
    bridge_pairs.sort_by(|a, b| (b.shared_bins, a.v1, a.v2).cmp(&(a.shared_bins, b.v1, b.v2)));
    bridge_pairs.truncate(k);

    (co_pairs, bridge_pairs)
}

fn discover_motifs(f: &Formula, k: usize) -> (Vec<PartialXor3>, usize, usize) {
    let mut groups3: BTreeMap<[usize; 3], u8> = BTreeMap::new();
    let mut bin_adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); f.num_vars + 1];

    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        if cl.len() == 2 {
            let v1 = lit_var(cl[0]);
            let v2 = lit_var(cl[1]);
            if v1 != v2 && v1 <= f.num_vars && v2 <= f.num_vars {
                bin_adj[v1].insert(v2);
                bin_adj[v2].insert(v1);
            }
        } else if cl.len() == 3 {
            let mut vs = [lit_var(cl[0]), lit_var(cl[1]), lit_var(cl[2])];
            vs.sort_unstable();
            if vs[0] < vs[1] && vs[1] < vs[2] {
                let mut mask = 0u8;
                for &l in cl {
                    let v = lit_var(l);
                    let pos = if v == vs[0] { 0 } else if v == vs[1] { 1 } else { 2 };
                    if lit_is_neg(l) {
                        mask |= 1 << pos;
                    }
                }
                *groups3.entry(vs).or_insert(0) |= 1u8 << mask;
            }
        }
    }

    const EVEN_MASK: u8 = (1 << 0) | (1 << 3) | (1 << 5) | (1 << 6);
    const ODD_MASK: u8 = !EVEN_MASK;
    let mut partials: Vec<PartialXor3> = Vec::new();
    for (vs, bits) in groups3 {
        // Skip triples whose XOR3 parity is already completely enforced in either polarity,
        // so `if has @top-xor3 then xorsplit @top-xor3 recurse ...` always makes strict progress.
        if (bits & EVEN_MASK) == EVEN_MASK || (bits & ODD_MASK) == ODD_MASK {
            continue;
        }
        for (rhs, parity_bit) in [(1u8, 0u32), (0u8, 1u32)] {
            let mut present = 0usize;
            let mut missing = Vec::new();
            for m in 0u8..8u8 {
                if (m.count_ones() & 1) == parity_bit {
                    if (bits & (1u8 << m)) != 0 {
                        present += 1;
                    } else {
                        let l0 = if (m & 1) != 0 { -(vs[0] as i32) } else { vs[0] as i32 };
                        let l1 = if (m & 2) != 0 { -(vs[1] as i32) } else { vs[1] as i32 };
                        let l2 = if (m & 4) != 0 { -(vs[2] as i32) } else { vs[2] as i32 };
                        missing.push([l0, l1, l2]);
                    }
                }
            }
            if present == 2 || present == 3 {
                partials.push(PartialXor3 {
                    v1: vs[0],
                    v2: vs[1],
                    v3: vs[2],
                    rhs,
                    present,
                    missing,
                });
            }
        }
    }
    partials.sort_by(|a, b| {
        (b.present, a.v1, a.v2, a.v3, a.rhs).cmp(&(a.present, b.v1, b.v2, b.v3, b.rhs))
    });
    partials.truncate(k);

    let mut triangles = 0usize;
    let mut diamonds = 0usize;
    for u in 1..=f.num_vars {
        let nbrs: Vec<usize> = bin_adj[u].iter().copied().filter(|&v| v > u).collect();
        for i in 0..nbrs.len() {
            for j in (i + 1)..nbrs.len() {
                let v = nbrs[i];
                let w = nbrs[j];
                if bin_adj[v].contains(&w) {
                    triangles += 1;
                } else {
                    diamonds += 1;
                }
            }
        }
    }
    (partials, triangles, diamonds)
}

// Test projected work without consuming the profile's partial cache line.
// Only the final bill mutates the stream, even for an interrupted trial.
#[derive(Default, Clone, Copy)]
struct DiscoveryLimit {
    remaining: Option<u64>,
    carry: u64,
}
impl DiscoveryLimit {
    fn reached(self, mut work: Work) -> bool {
        self.remaining.is_some_and(|cap| {
            work.bytes_copied += self.carry;
            work.cache_ticks() >= cap
        })
    }
}

fn discover_wave(f: &Formula, k: usize, reach: Option<f64>, metric: FlFssMetric, cap: DiscoveryLimit, cost: &mut Work) -> Vec<WaveEntry> {
    let (sn0, _, _, def0, _, _) = formula_metrics(f, reach, metric);
    // Keep the candidate pool independent of the requested rank.
    let cand_vars = 32;
    let (vars, _, _) = top_degree_vars(f, cand_vars);
    let mut entries = Vec::with_capacity(vars.len() * 2);

    for v in vars {
        for &l in &[lit_pos(v), lit_neg(lit_pos(v))] {
            if cap.reached(*cost) { return vec![]; }
            let (status, maybe_rf, work) = run_t0_probe(f, &[l]);
            *cost += work;
            let ticks = work.cache_ticks();
            let dlit = lit_to_dimacs(l);
            match maybe_rf {
                Some(rf) => {
                    let (sn1, _, _, def1, fl_open, _) = formula_metrics(&rf, reach, metric);
                    entries.push(WaveEntry {
                        lit: dlit,
                        status: "UNDECIDED".to_string(),
                        n: sn1.vars,
                        dn: sn1.vars as isize - sn0.vars as isize,
                        m2: sn1.bins,
                        dm2: sn1.bins as isize - sn0.bins as isize,
                        fss_deficit: def1,
                        d_deficit: def1 - def0,
                        fl_open,
                        ticks,
                    });
                }
                None => {
                    entries.push(WaveEntry {
                        lit: dlit,
                        status,
                        n: 0,
                        dn: -(sn0.vars as isize),
                        m2: 0,
                        dm2: -(sn0.bins as isize),
                        fss_deficit: -9999.0,
                        d_deficit: -9999.0,
                        fl_open: true,
                        ticks,
                    });
                }
            }
        }
    }

    entries.sort_by(|a, b| {
        a.d_deficit
            .partial_cmp(&b.d_deficit)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| b.dm2.cmp(&a.dm2))
            .then_with(|| a.lit.cmp(&b.lit))
    });
    entries.truncate(k);
    entries
}

struct WaveVarEntry {
    var: usize,
    pos_status: String,
    neg_status: String,
    pos_fl_open: bool,
    neg_fl_open: bool,
    pos_def: f64,
    neg_def: f64,
    worst_def: f64,
    d_worst_def: f64,
    both_open: bool,
    ticks: u64,
}

fn discover_wave_vars(f: &Formula, k: usize, reach: Option<f64>, metric: FlFssMetric, cap: DiscoveryLimit, cost: &mut Work) -> Vec<WaveVarEntry> {
    let (_, _, _, def0, _, _) = formula_metrics(f, reach, metric);
    // Keep the candidate pool independent of the requested rank.
    let cand_vars = 32;
    let (vars, _, _) = top_degree_vars(f, cand_vars);
    let mut entries = Vec::with_capacity(vars.len());

    for v in vars {
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        if cap.reached(*cost) { return vec![]; }
        let (st_p, rf_p, tk_p) = run_t0_probe(f, &[lp]);
        *cost += tk_p;
        if cap.reached(*cost) { return vec![]; }
        let (st_n, rf_n, tk_n) = run_t0_probe(f, &[ln]);
        let mut pair_work = tk_p;
        pair_work += tk_n;
        *cost += tk_n;
        let (pos_def, pos_open) = match rf_p {
            Some(rf) => {
                let (_, _, _, d, op, _) = formula_metrics(&rf, reach, metric);
                (d, op)
            }
            None => (-9999.0, true),
        };
        let (neg_def, neg_open) = match rf_n {
            Some(rf) => {
                let (_, _, _, d, op, _) = formula_metrics(&rf, reach, metric);
                (d, op)
            }
            None => (-9999.0, true),
        };
        let worst_def = pos_def.max(neg_def);
        entries.push(WaveVarEntry {
            var: v,
            pos_status: st_p,
            neg_status: st_n,
            pos_fl_open: pos_open,
            neg_fl_open: neg_open,
            pos_def,
            neg_def,
            worst_def,
            d_worst_def: worst_def - def0,
            both_open: pos_open && neg_open,
            ticks: pair_work.cache_ticks(),
        });
    }

    entries.sort_by(|a, b| {
        b.both_open
            .cmp(&a.both_open)
            .then_with(|| {
                a.worst_def
                    .partial_cmp(&b.worst_def)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .then_with(|| {
                (a.pos_def + a.neg_def)
                    .partial_cmp(&(b.pos_def + b.neg_def))
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .then_with(|| a.var.cmp(&b.var))
    });
    entries.truncate(k);
    entries
}

struct ErPreviewEntry {
    op: String,
    args: String,
    rewritten: usize,
    dn: isize,
    dm2: isize,
    new_deficit: f64,
    d_deficit: f64,
    fl_open: bool,
}

fn discover_er_previews(f: &Formula, k: usize, reach: Option<f64>, metric: FlFssMetric) -> Vec<ErPreviewEntry> {
    let (sn0, _, _, def0, _, _) = formula_metrics(f, reach, metric);
    let (co_pairs, _) = discover_pairs(f, k);
    let mut out = Vec::new();
    for cp in co_pairs {
        let l1 = lit_from_dimacs(cp.dom_l1);
        let l2 = lit_from_dimacs(cp.dom_l2);
        if let Some((nf, _z, rew)) = define_or(f, l1, l2) {
            let (sn1, _, _, def1, fl_open, _) = formula_metrics(&nf, reach, metric);
            out.push(ErPreviewEntry {
                op: "def-or".to_string(),
                args: format!("{} {}", cp.dom_l1, cp.dom_l2),
                rewritten: rew,
                dn: sn1.vars as isize - sn0.vars as isize,
                dm2: sn1.bins as isize - sn0.bins as isize,
                new_deficit: def1,
                d_deficit: def1 - def0,
                fl_open,
            });
        }
        if let Some((nf, _z, rew)) = define_xor2(f, cp.v1, cp.v2) {
            let (sn1, _, _, def1, fl_open, _) = formula_metrics(&nf, reach, metric);
            out.push(ErPreviewEntry {
                op: "def-xor".to_string(),
                args: format!("{} {}", cp.v1, cp.v2),
                rewritten: rew,
                dn: sn1.vars as isize - sn0.vars as isize,
                dm2: sn1.bins as isize - sn0.bins as isize,
                new_deficit: def1,
                d_deficit: def1 - def0,
                fl_open,
            });
        }
    }
    out.sort_by(|a, b| {
        a.d_deficit
            .partial_cmp(&b.d_deficit)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| b.rewritten.cmp(&a.rewritten))
    });
    out
}

struct BvaPreviewEntry {
    lits: Vec<Lit>,
    matched_clauses: usize,
    rem_count: usize,
    net_clause_delta: isize,
    dn: isize,
    dm2: isize,
    new_deficit: f64,
    d_deficit: f64,
    fl_open: bool,
}

fn discover_bva_previews(
    f: &Formula,
    k: usize,
    reach: Option<f64>,
    metric: FlFssMetric,
    cap: DiscoveryLimit, cost: &mut Work,
) -> Vec<BvaPreviewEntry> {
    let (base_snap, _, _, base_def, _, _) = formula_metrics(f, reach, metric);
    let mut by_rem: BTreeMap<Vec<Lit>, Vec<Lit>> = BTreeMap::new();
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        if cl.len() < 2 || cl.len() > 6 {
            continue;
        }
        for i in 0..cl.len() {
            let l = cl[i];
            let mut rem: Vec<Lit> = Vec::with_capacity(cl.len() - 1);
            for (j, &x) in cl.iter().enumerate() {
                if j != i {
                    rem.push(x);
                }
            }
            rem.sort_unstable();
            rem.dedup();
            let entry = by_rem.entry(rem).or_default();
            if !entry.contains(&l) {
                entry.push(l);
            }
        }
    }
    let mut pair_counts: BTreeMap<(Lit, Lit), usize> = BTreeMap::new();
    for lits in by_rem.values() {
        if lits.len() < 2 {
            continue;
        }
        let mut sorted = lits.clone();
        sorted.sort_unstable();
        for i in 0..sorted.len() {
            for j in (i + 1)..sorted.len() {
                let (a, b) = (sorted[i], sorted[j]);
                if lit_var(a) != lit_var(b) {
                    *pair_counts.entry((a, b)).or_insert(0) += 1;
                }
            }
        }
    }
    let mut top_pairs: Vec<((Lit, Lit), usize)> = pair_counts
        .into_iter()
        .filter(|&(_, q)| q >= 2)
        .collect();
    top_pairs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    top_pairs.truncate(128); // Fixed shortlist for all preview sizes and selector ranks.

    let mut candidate_sets: Vec<Vec<Lit>> = Vec::new();
    let mut seen: BTreeSet<Vec<Lit>> = BTreeSet::new();
    for ((a, b), _) in &top_pairs {
        let v = vec![*a, *b];
        if seen.insert(v.clone()) {
            candidate_sets.push(v);
        }
        let mut ext_counts: BTreeMap<Lit, usize> = BTreeMap::new();
        for lits in by_rem.values() {
            if lits.contains(a) && lits.contains(b) {
                for &c in lits {
                    if lit_var(c) != lit_var(*a) && lit_var(c) != lit_var(*b) {
                        *ext_counts.entry(c).or_insert(0) += 1;
                    }
                }
            }
        }
        if let Some((best_c, cnt)) = ext_counts.into_iter().max_by_key(|&(_, c)| c) {
            if cnt >= 2 {
                let mut v3 = vec![*a, *b, best_c];
                v3.sort_unstable();
                if seen.insert(v3.clone()) {
                    candidate_sets.push(v3);
                }
            }
        }
    }

    let mut out = Vec::new();
    for lset in candidate_sets {
        if cap.reached(*cost) { return vec![]; }
        let preview = define_bva(f, &lset);
        *cost += transform_work(f, preview.as_ref().map(|entry| &entry.0));
        if let Some((nf, _z, matched, q)) = preview {
            let (ns, _, _, ndef, fl_open, _) = formula_metrics(&nf, reach, metric);
            let p = lset.len();
            let net_clause_delta = (p + q) as isize - matched as isize;
            out.push(BvaPreviewEntry {
                lits: lset,
                matched_clauses: matched,
                rem_count: q,
                net_clause_delta,
                dn: ns.vars as isize - base_snap.vars as isize,
                dm2: ns.bins as isize - base_snap.bins as isize,
                new_deficit: ndef,
                d_deficit: ndef - base_def,
                fl_open,
            });
        }
    }
    out.sort_by(|a, b| {
        a.net_clause_delta
            .cmp(&b.net_clause_delta)
            .then_with(|| b.matched_clauses.cmp(&a.matched_clauses))
            .then_with(|| a.d_deficit.total_cmp(&b.d_deficit))
    });
    out.truncate(k.max(1));
    out
}

fn parse_rup_flag(rest: &str) -> (bool, &str) {
    let trimmed = rest.trim();
    if let Some(after) = trimmed.strip_prefix("--rup") {
        if after.is_empty() || after.starts_with(char::is_whitespace) {
            return (true, after.trim());
        }
    }
    (false, trimmed)
}

fn parse_card_spec(spec: &str, num_vars: usize) -> Result<(Vec<Lit>, usize), String> {
    let idx = spec
        .find("<=")
        .ok_or_else(|| "Usage: <l1> <l2> ... <lk> <= <b>".to_string())?;
    let lhs = spec[..idx].trim();
    let rhs = spec[idx + 2..].trim();
    let lits = parse_lits_in_range(lhs, num_vars)?;
    if lits.len() < 2 {
        return Err("Cardinality constraint requires at least 2 literals".to_string());
    }
    let mut vars = BTreeSet::new();
    for &l in &lits {
        if !vars.insert(lit_var(l)) {
            return Err("Cardinality constraint requires distinct variables".to_string());
        }
    }
    let bound: usize = rhs
        .parse()
        .map_err(|_| format!("Invalid cardinality bound '{rhs}'"))?;
    if bound >= lits.len() {
        return Err(format!(
            "Cardinality bound {bound} must be strictly less than literal count {} for a nontrivial split",
            lits.len()
        ));
    }
    Ok((lits, bound))
}

fn format_components_json(rep: &ComponentsReport) -> String {
    let items: Vec<String> = rep
        .components
        .iter()
        .map(|c| {
            format!(
                "{{\"id\":{},\"vars\":{},\"clauses\":{},\"bins\":{},\"sample_vars\":{}}}",
                c.id,
                c.vars,
                c.clauses,
                c.bins,
                json_usize_slice(&c.sample_vars)
            )
        })
        .collect();
    format!(
        "{{\"active_vars\":{},\"total_clauses\":{},\"num_components\":{},\"disconnected\":{},\"largest_var_frac\":{:.4},\"components\":[{}]}}",
        rep.active_vars,
        rep.total_clauses,
        rep.num_components,
        rep.disconnected,
        rep.largest_var_frac,
        items.join(",")
    )
}

fn format_components_text(rep: &ComponentsReport) -> String {
    let mut s = format!(
        "components: {} (disconnected={}) | active_vars={} clauses={} largest_frac={:.3}",
        rep.num_components, rep.disconnected, rep.active_vars, rep.total_clauses, rep.largest_var_frac
    );
    for c in rep.components.iter().take(12) {
        s.push_str(&format!(
            "\n  c{}: vars={} clauses={} bins={} sample={:?}",
            c.id, c.vars, c.clauses, c.bins, c.sample_vars
        ));
    }
    s
}

#[derive(Clone)]
enum SelectorValue {
    Var(usize),
    Lit(i64),
    ErPair {
        v1: usize,
        v2: usize,
        dom_l1: i64,
        dom_l2: i64,
    },
    Lits(Vec<i64>),
}

// Only explicit target failures are recoverable. Parser, policy and
// internal errors default to fatal even when nested inside a try.
#[derive(Debug)]
enum StepError {
    Target(&'static str, String),
    Fatal(String),
}
impl From<String> for StepError {
    fn from(s: String) -> Self { Self::Fatal(s) }
}
impl From<&str> for StepError {
    fn from(s: &str) -> Self { Self::Fatal(s.into()) }
}
impl From<StepError> for String {
    fn from(e: StepError) -> Self {
        match e { StepError::Fatal(s) | StepError::Target(_, s) => s }
    }
}

impl SelectorValue {
    // Defer ER polarity until the consuming operation is known.
    fn operands(&self, op: &str) -> Vec<i64> {
        match self {
            Self::Var(v) => vec![*v as i64],
            Self::Lit(l) => vec![*l],
            Self::Lits(ls) => ls.clone(),
            Self::ErPair {v1,v2,dom_l1,dom_l2} =>
                if matches!(op, "def-xor" | "eqsplit" | "xorsplit" | "fl-local") {
                    vec![*v1 as i64,*v2 as i64]
                } else { vec![*dom_l1,*dom_l2] },
        }
    }
}

mod memory;
mod adaptive;
pub(crate) mod trace;
mod flight;
type SelectorCache = flight::Cache;

const SUPPORTED_SELECTORS: &str = "@top-amo-var, @top-eo-var, @smallest-eo, @tightest-eo, @top-var, @top-jw, @top-bal-var, @top-big-var, @top-bve-var, @top-bve-shrink, @top-cut-var, @top-wave, @top-wave-var, @top-er, @top-eq, @top-sim-eq, @top-xor3, @top-xor3-miss, @top-bva, @top-bridge, @split:<rule>";

fn is_single_lit_selector(sel: &str) -> bool {
    matches!(
        sel,
        "@top-var"
            | "@top-jw"
            | "@top-bal-var"
            | "@top-big-var"
            | "@top-bve-var"
            | "@top-bve-shrink"
            | "@top-amo-var" | "@top-eo-var" | "@top-cut-var"
            | "@top-wave"
            | "@top-wave-var"
    ) || sel.starts_with("@split:")
}

fn parse_selector_token(tok: &str) -> Result<(&str, usize, bool), String> {
    let negate = tok.starts_with("-@");
    let raw = if negate { &tok[1..] } else { tok };
    if !raw.starts_with('@') {
        return Err(format!("Expected a @selector (got '{tok}')"));
    }
    let (sel, rank): (&str, usize) = match raw.split_once('#') {
        Some((name, rk)) => {
            let n = rk
                .parse::<usize>()
                .map_err(|_| format!("Invalid selector rank in '{raw}'"))?;
            if n == 0 {
                return Err(format!("Selector rank is 1-based in '{raw}'"));
            }
            (name, n)
        }
        None => (raw, 1),
    };
    if let Some(rule_name) = sel.strip_prefix("@split:") {
        SplitRule::parse(rule_name).map_err(|e| format!("Unknown selector '{sel}': {e}"))?;
    } else if !matches!(
        sel,
        "@top-var"
            | "@top-jw"
            | "@top-bal-var"
            | "@top-big-var"
            | "@top-bve-var"
            | "@top-bve-shrink"
            | "@top-amo-var" | "@top-eo-var" | "@top-cut-var"
            | "@top-wave"
            | "@top-wave-var"
            | "@smallest-eo" | "@tightest-eo"
            | "@top-er"
            | "@top-eq"
            | "@top-sim-eq"
            | "@top-xor3"
            | "@top-xor3-miss"
            | "@top-bva"
            | "@top-bridge"
    ) {
        return Err(format!(
            "Unknown selector '{sel}' (supported: {SUPPORTED_SELECTORS}; append #k for 1-based rank)"
        ));
    }
    if negate && !is_single_lit_selector(sel) {
        return Err("Only single-literal selectors accept a minus sign".into());
    }
    Ok((sel, rank, negate))
}

fn discover_jw_lits(f: &Formula) -> Vec<i64> {
    let n = f.num_vars;
    let mut pos_w = vec![0u64; n + 1];
    let mut neg_w = vec![0u64; n + 1];
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let w = 1u64 << 16usize.saturating_sub(cl.len().min(16));
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                if lit_is_neg(l) {
                    neg_w[v] = neg_w[v].saturating_add(w);
                } else {
                    pos_w[v] = pos_w[v].saturating_add(w);
                }
            }
        }
    }
    for &l in &f.unit_lits {
        let v = lit_var(l);
        if v > 0 && v <= n {
            let w = 1u64 << 16;
            if lit_is_neg(l) {
                neg_w[v] = neg_w[v].saturating_add(w);
            } else {
                pos_w[v] = pos_w[v].saturating_add(w);
            }
        }
    }
    let mut cands: Vec<(u64, usize, bool, i64)> = Vec::new();
    for v in 1..=n {
        if pos_w[v] > 0 {
            cands.push((pos_w[v], v, false, v as i64));
        }
        if neg_w[v] > 0 {
            cands.push((neg_w[v], v, true, -(v as i64)));
        }
    }
    cands.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    cands.into_iter().map(|c| c.3).collect()
}

fn discover_bal_vars(f: &Formula) -> Vec<usize> {
    let n = f.num_vars;
    let mut pos_w = vec![0u64; n + 1];
    let mut neg_w = vec![0u64; n + 1];
    let mut deg = vec![0usize; n + 1];
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let w = 1u64 << 16usize.saturating_sub(cl.len().min(16));
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                deg[v] += 1;
                if lit_is_neg(l) {
                    neg_w[v] = neg_w[v].saturating_add(w);
                } else {
                    pos_w[v] = pos_w[v].saturating_add(w);
                }
            }
        }
    }
    for &l in &f.unit_lits {
        let v = lit_var(l);
        if v > 0 && v <= n {
            deg[v] += 1;
        }
    }
    let mut cands: Vec<(u128, usize, usize)> = (1..=n)
        .filter(|&v| deg[v] > 0)
        .map(|v| ((pos_w[v] as u128) * (neg_w[v] as u128), deg[v], v))
        .collect();
    cands.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.2.cmp(&b.2)));
    cands.into_iter().map(|c| c.2).collect()
}

fn discover_big_vars(f: &Formula) -> Vec<usize> {
    let n = f.num_vars;
    let mut bpos = vec![0usize; n + 1];
    let mut bneg = vec![0usize; n + 1];
    let mut deg = vec![0usize; n + 1];
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let is_bin = cl.len() == 2;
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                deg[v] += 1;
                if is_bin {
                    if lit_is_neg(l) {
                        bneg[v] += 1;
                    } else {
                        bpos[v] += 1;
                    }
                }
            }
        }
    }
    let mut cands: Vec<(usize, usize, usize, usize)> = (1..=n)
        .filter(|&v| bpos[v] + bneg[v] > 0)
        .map(|v| (bpos[v] + bneg[v], bpos[v] * bneg[v], deg[v], v))
        .collect();
    cands.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then(b.1.cmp(&a.1))
            .then(b.2.cmp(&a.2))
            .then(a.3.cmp(&b.3))
    });
    cands.into_iter().map(|c| c.3).collect()
}

fn discover_bve_vars(f: &Formula, shrink_only: bool) -> Vec<usize> {
    let n = f.num_vars;
    let mut is_unit = vec![false; n + 1];
    for &u in &f.unit_lits {
        let v = lit_var(u);
        if v > 0 && v <= n {
            is_unit[v] = true;
        }
    }
    let mut pos = vec![0usize; n + 1];
    let mut neg = vec![0usize; n + 1];
    for cid in 0..f.num_clauses() {
        for &l in f.clause(cid) {
            let v = lit_var(l);
            if v > 0 && v <= n && !is_unit[v] {
                if lit_is_neg(l) {
                    neg[v] += 1;
                } else {
                    pos[v] += 1;
                }
            }
        }
    }
    let mut cands: Vec<(usize, usize, usize)> = (1..=n)
        .filter(|&v| {
            let deg = pos[v] + neg[v];
            if deg == 0 || is_unit[v] {
                return false;
            }
            if shrink_only {
                pos[v].saturating_mul(neg[v]) <= deg
            } else {
                true
            }
        })
        .map(|v| (pos[v].saturating_mul(neg[v]), pos[v] + neg[v], v))
        .collect();
    cands.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    cands.into_iter().map(|c| c.2).collect()
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[derive(Clone, Copy)]
enum SimGate {
    And { l_out: Lit, l_a: Lit, l_b: Lit },
    Xor { v_a: usize, v_b: usize, odd_rhs: bool },
}

fn discover_sim_eq(f: &Formula, cost: &mut Work) -> Vec<(usize, usize)> {
    let n = f.num_vars;
    if n < 2 || f.num_clauses() == 0 {
        return Vec::new();
    }
    let mut is_unit = vec![false; n + 1];
    let mut unit_val = vec![false; n + 1];
    for &u in &f.unit_lits {
        let v = lit_var(u);
        if v > 0 && v <= n {
            is_unit[v] = true;
            unit_val[v] = !lit_is_neg(u);
        }
    }
    let mut deg = vec![0usize; n + 1];
    let mut bins: BTreeSet<(Lit, Lit)> = BTreeSet::new();
    let mut cl3s: Vec<[Lit; 3]> = Vec::new();
    let mut xor3_masks: BTreeMap<[usize; 3], u8> = BTreeMap::new();

    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                deg[v] += 1;
            }
        }
        if cl.len() == 2 {
            let (a, b) = (cl[0], cl[1]);
            bins.insert(if a <= b { (a, b) } else { (b, a) });
        } else if cl.len() == 3 {
            cl3s.push([cl[0], cl[1], cl[2]]);
            let mut vs = [lit_var(cl[0]), lit_var(cl[1]), lit_var(cl[2])];
            vs.sort_unstable();
            if vs[0] < vs[1] && vs[1] < vs[2] && vs[2] <= n {
                let mut mask = 0u8;
                for &l in cl {
                    let v = lit_var(l);
                    let pos = if v == vs[0] { 0 } else if v == vs[1] { 1 } else { 2 };
                    if lit_is_neg(l) {
                        mask |= 1 << pos;
                    }
                }
                *xor3_masks.entry(vs).or_insert(0) |= 1u8 << mask;
            }
        }
    }

    let has_bin = |a: Lit, b: Lit| -> bool {
        bins.contains(&if a <= b { (a, b) } else { (b, a) })
    };

    let mut gates: Vec<Option<SimGate>> = vec![None; n + 1];
    let mut num_gates = 0u64;
    for &[c0, c1, c2] in &cl3s {
        let perms = [(c2, c0, c1), (c1, c0, c2), (c0, c1, c2)];
        for (l_out, l_a, l_b) in perms {
            let v_out = lit_var(l_out);
            let va = lit_var(l_a);
            let vb = lit_var(l_b);
            if v_out == 0 || v_out > n || is_unit[v_out] || v_out == va || v_out == vb || va == vb {
                continue;
            }
            if gates[v_out].is_none()
                && has_bin(lit_neg(l_out), lit_neg(l_a))
                && has_bin(lit_neg(l_out), lit_neg(l_b))
            {
                gates[v_out] = Some(SimGate::And { l_out, l_a, l_b });
                num_gates += 1;
                break;
            }
        }
    }

    const EVEN_MASK: u8 = (1 << 0) | (1 << 3) | (1 << 5) | (1 << 6);
    const ODD_MASK: u8 = !EVEN_MASK;
    for (vs, bits) in xor3_masks {
        let odd_rhs = if (bits & EVEN_MASK) == EVEN_MASK {
            true
        } else if (bits & ODD_MASK) == ODD_MASK {
            false
        } else {
            continue;
        };
        let mut out_idx = None;
        for idx in (0..3).rev() {
            let v = vs[idx];
            if !is_unit[v] && gates[v].is_none() {
                out_idx = Some(idx);
                break;
            }
        }
        if let Some(oi) = out_idx {
            let v_out = vs[oi];
            let (v_a, v_b) = match oi {
                0 => (vs[1], vs[2]),
                1 => (vs[0], vs[2]),
                _ => (vs[0], vs[1]),
            };
            gates[v_out] = Some(SimGate::Xor { v_a, v_b, odd_rhs });
            num_gates += 1;
        }
    }

    let sim_work = Work {
        clause_visits: f.num_clauses() as u64,
        literal_reads: f.input_lits() as u64,
        word_ops: num_gates.saturating_mul(4),
        ..Work::default()
    };
    *cost += sim_work;

    if num_gates == 0 {
        return Vec::new();
    }

    let mut indeg = vec![0usize; n + 1];
    let mut fanout: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    for v in 1..=n {
        if let Some(g) = gates[v] {
            let (a, b) = match g {
                SimGate::And { l_a, l_b, .. } => (lit_var(l_a), lit_var(l_b)),
                SimGate::Xor { v_a, v_b, .. } => (v_a, v_b),
            };
            indeg[v] = 2;
            fanout[a].push(v);
            fanout[b].push(v);
        }
    }

    let mut sig: Vec<[u64; 2]> = vec![[0, 0]; n + 1];
    let mut depth = vec![0usize; n + 1];
    let mut evaluated = vec![false; n + 1];
    let mut queue = std::collections::VecDeque::new();

    for v in 1..=n {
        if is_unit[v] {
            sig[v] = if unit_val[v] { [!0u64, !0u64] } else { [0u64, 0u64] };
            evaluated[v] = true;
            queue.push_back(v);
        } else if indeg[v] == 0 {
            let s0 = splitmix64(0x51A7_E012_3456_789Au64 ^ (v as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let s1 = splitmix64(s0 ^ 0xD1B5_4A32_D192_ED03u64);
            sig[v] = [s0, s1];
            evaluated[v] = true;
            queue.push_back(v);
        }
    }

    let eval_gate = |g: SimGate, sig: &[[u64; 2]]| -> [u64; 2] {
        let lit_sig = |l: Lit| -> [u64; 2] {
            let s = sig[lit_var(l)];
            if lit_is_neg(l) { [!s[0], !s[1]] } else { s }
        };
        match g {
            SimGate::And { l_out, l_a, l_b } => {
                let sa = lit_sig(lit_neg(l_a));
                let sb = lit_sig(lit_neg(l_b));
                let out = [sa[0] & sb[0], sa[1] & sb[1]];
                if lit_is_neg(l_out) { [!out[0], !out[1]] } else { out }
            }
            SimGate::Xor { v_a, v_b, odd_rhs } => {
                let sa = sig[v_a];
                let sb = sig[v_b];
                let mask = if odd_rhs { !0u64 } else { 0u64 };
                [sa[0] ^ sb[0] ^ mask, sa[1] ^ sb[1] ^ mask]
            }
        }
    };

    while let Some(u) = queue.pop_front() {
        for &w in &fanout[u] {
            if indeg[w] > 0 {
                indeg[w] -= 1;
                if indeg[w] == 0 && !evaluated[w] {
                    if let Some(g) = gates[w] {
                        let (a, b) = match g {
                            SimGate::And { l_a, l_b, .. } => (lit_var(l_a), lit_var(l_b)),
                            SimGate::Xor { v_a, v_b, .. } => (v_a, v_b),
                        };
                        sig[w] = eval_gate(g, &sig);
                        depth[w] = 1 + depth[a].max(depth[b]);
                        evaluated[w] = true;
                        queue.push_back(w);
                    }
                }
            }
        }
    }

    let mut buckets: BTreeMap<[u64; 2], Vec<usize>> = BTreeMap::new();
    for v in 1..=n {
        if deg[v] == 0 || is_unit[v] || !evaluated[v] {
            continue;
        }
        let s = sig[v];
        let inv = [!s[0], !s[1]];
        let canon = if s <= inv { s } else { inv };
        if canon == [0, 0] {
            continue;
        }
        buckets.entry(canon).or_default().push(v);
    }

    let mut pairs: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    for (_, vs) in buckets {
        if vs.len() < 2 {
            continue;
        }
        for i in 0..vs.len() {
            for j in (i + 1)..vs.len() {
                let (v1, v2) = (vs[i], vs[j]);
                let p1 = lit_from_dimacs(v1 as i32);
                let p2 = lit_from_dimacs(v2 as i32);
                let already_eq = (has_bin(p1, lit_neg(p2)) && has_bin(lit_neg(p1), p2))
                    || (has_bin(p1, p2) && has_bin(lit_neg(p1), lit_neg(p2)));
                if already_eq {
                    continue;
                }
                let max_d = depth[v1].max(depth[v2]);
                let min_d = depth[v1].min(depth[v2]);
                pairs.push((max_d, min_d, deg[v1] + deg[v2], v1, v2));
            }
        }
    }
    pairs.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then(a.1.cmp(&b.1))
            .then(b.2.cmp(&a.2))
            .then(a.3.cmp(&b.3))
            .then(a.4.cmp(&b.4))
    });
    pairs.into_iter().map(|p| (p.3, p.4)).collect()
}

fn discover_cut_vars(f: &Formula, cost: &mut Work) -> Vec<usize> {
    let n = f.num_vars;
    let m = f.num_clauses();
    let total = n + m;
    if n < 3 || m == 0 {
        return Vec::new();
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); total];
    let mut seen_cl = Vec::new();
    for cid in 0..m {
        seen_cl.clear();
        for &l in f.clause(cid) {
            let v = lit_var(l);
            if v > 0 && v <= n {
                seen_cl.push(v - 1);
            }
        }
        seen_cl.sort_unstable();
        seen_cl.dedup();
        let cnode = n + cid;
        for &u in &seen_cl {
            adj[u].push(cnode);
            adj[cnode].push(u);
        }
    }
    let w = Work {
        scc_vertices: total as u64,
        scc_edges: (f.input_lits() as u64).saturating_mul(2),
        ..Work::default()
    };
    *cost += w;

    let mut disc = vec![0usize; total];
    let mut low = vec![0usize; total];
    let mut parent = vec![usize::MAX; total];
    let mut var_sub = vec![0usize; total];
    let mut child_pieces: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut timer = 0usize;
    let mut results: Vec<(usize, usize, usize, usize)> = Vec::new();

    for root in 0..n {
        if disc[root] != 0 || adj[root].is_empty() {
            continue;
        }
        let mut comp_var_nodes = Vec::new();
        let mut stack: Vec<(usize, usize)> = vec![(root, 0)];
        timer += 1;
        disc[root] = timer;
        low[root] = timer;
        var_sub[root] = 1;
        comp_var_nodes.push(root);

        while let Some((u, idx)) = stack.last_mut() {
            let u = *u;
            if *idx < adj[u].len() {
                let nb = adj[u][*idx];
                *idx += 1;
                if disc[nb] == 0 {
                    parent[nb] = u;
                    timer += 1;
                    disc[nb] = timer;
                    low[nb] = timer;
                    var_sub[nb] = usize::from(nb < n);
                    if nb < n {
                        comp_var_nodes.push(nb);
                    }
                    stack.push((nb, 0));
                } else if nb != parent[u] && disc[nb] < low[u] {
                    low[u] = disc[nb];
                }
            } else {
                stack.pop();
                let p = parent[u];
                if p != usize::MAX {
                    var_sub[p] += var_sub[u];
                    if low[u] < low[p] {
                        low[p] = low[u];
                    }
                    if p < n && var_sub[u] > 0 && (p == root || low[u] >= disc[p]) {
                        child_pieces[p].push(var_sub[u]);
                    }
                }
            }
        }

        let comp_vars = var_sub[root];
        for u in comp_var_nodes {
            let mut pieces = std::mem::take(&mut child_pieces[u]);
            if u != root && !pieces.is_empty() {
                let sum: usize = pieces.iter().sum();
                let rem = comp_vars.saturating_sub(1 + sum);
                if rem > 0 {
                    pieces.push(rem);
                }
            }
            if pieces.len() >= 2 {
                let min_side = *pieces.iter().min().unwrap();
                results.push((min_side, pieces.len(), adj[u].len(), u + 1));
            }
        }
    }
    results.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then(b.1.cmp(&a.1))
            .then(b.2.cmp(&a.2))
            .then(a.3.cmp(&b.3))
    });
    results.into_iter().map(|r| r.3).collect()
}

fn probe_selector(
    cur: &Formula,
    cfg: &PilotConfig,
    sel: &str,
    rank: usize,
    ticks: &mut u64,
    mut cache: Option<&mut SelectorCache>,
) -> Result<Option<SelectorValue>, String> {
    let key = format!("{sel}#{rank}");
    if let Some(c) = cache.as_deref_mut() {
        if let Some(hit) = c.values.get(&(sel.to_string(), rank)) {
            // work-v7: uniform cache-hit streaming cost across all selectors.
            let w = match hit.as_ref() {
                Some(SelectorValue::Lits(xs)) => Work {
                    word_ops: 1,
                    bytes_copied: 8 * xs.len() as u64,
                    ..Default::default()
                },
                Some(SelectorValue::ErPair { .. }) => Work {
                    word_ops: 1,
                    bytes_copied: 32,
                    ..Default::default()
                },
                Some(SelectorValue::Var(_) | SelectorValue::Lit(_)) => Work {
                    word_ops: 1,
                    bytes_copied: 8,
                    ..Default::default()
                },
                None => Work {
                    word_ops: 1,
                    ..Default::default()
                },
            };
            c.profile.bill(&key, &c.owner, w, ticks, false);
            let row = c.profile.rows.get_mut(&key).unwrap();
            row.hits += 1;
            row.misses += u64::from(hit.is_none());
            return Ok(hit.clone());
        }
    }
    let idx = rank - 1;
    if matches!(sel, "@top-amo-var" | "@top-eo-var" | "@smallest-eo" | "@tightest-eo") {
        let mut w = Work::default();
        if let Some(c) = cache {
            let hit = sel != "@top-amo-var" && c.scratch.groups.is_some();
            let value = flight::group(cur, sel, idx, &mut w, &mut c.scratch);
            if let Some(SelectorValue::Lits(xs)) = &value {
                w.bytes_copied += 8 * xs.len() as u64;
            }
            c.profile.bill(&key, &c.owner, w, ticks, hit);
            c.profile.rows.get_mut(&key).unwrap().misses += u64::from(value.is_none());
            c.values.insert((sel.to_owned(), rank), value.clone());
            return Ok(value);
        }
        let value = flight::group(cur, sel, idx, &mut w, &mut Default::default());
        *ticks += w.cache_ticks();
        return Ok(value);
    }
    let mut base_w = transform_work(cur, None);
    let cap = DiscoveryLimit {
        remaining: cache.as_ref().and_then(|c| c.ceiling.map(|v| v.saturating_sub(*ticks))),
        carry: cache.as_ref().map_or(0, |c| c.profile.carry),
    };
    let val = if cap.reached(base_w) && matches!(sel, "@top-wave" | "@top-wave-var" | "@top-bva") {
        None
    } else if let Some(rule_name) = sel.strip_prefix("@split:") {
        let rule = SplitRule::parse(rule_name).map_err(|e| format!("Unknown selector '{sel}': {e}"))?;
        let rule_w = crate::rfs::estimate_split_work(cur, rule);
        if rule_w.cache_ticks() > base_w.cache_ticks() {
            base_w = rule_w;
        }
        if cur.unsat_on_load || cur.input_lits() == 0 {
            None
        } else {
            let mut seen = BTreeSet::new();
            let mut lits = Vec::new();
            for cube in split_cubes(cur, rule).take(64) {
                if let Some(&l) = cube.first() {
                    let d = lit_to_dimacs(l) as i64;
                    if seen.insert(d) {
                        lits.push(d);
                    }
                }
            }
            lits.get(idx).copied().map(SelectorValue::Lit)
        }
    } else {
        match sel {
            "@top-var" => {
                let (vars, _, _) = top_degree_vars(cur, rank);
                vars.get(idx).copied().map(SelectorValue::Var)
            }
            "@top-jw" => {
                let lits = discover_jw_lits(cur);
                lits.get(idx).copied().map(SelectorValue::Lit)
            }
            "@top-bal-var" => {
                let vars = discover_bal_vars(cur);
                vars.get(idx).copied().map(SelectorValue::Var)
            }
            "@top-big-var" => {
                let vars = discover_big_vars(cur);
                vars.get(idx).copied().map(SelectorValue::Var)
            }
            "@top-bve-var" => {
                let vars = discover_bve_vars(cur, false);
                vars.get(idx).copied().map(SelectorValue::Var)
            }
            "@top-bve-shrink" => {
                let vars = discover_bve_vars(cur, true);
                vars.get(idx).copied().map(SelectorValue::Var)
            }

            "@top-cut-var" => {
                let vars = discover_cut_vars(cur, &mut base_w);
                vars.get(idx).copied().map(SelectorValue::Var)
            }
            "@top-wave" => {
                let entries = discover_wave(cur, rank, cfg.fl_fss_reach, cfg.fl_fss_metric, cap, &mut base_w);
                entries.get(idx).map(|e| SelectorValue::Lit(e.lit as i64))
            }
            "@top-wave-var" => {
                let entries = discover_wave_vars(cur, rank, cfg.fl_fss_reach, cfg.fl_fss_metric, cap, &mut base_w);
                entries.get(idx).map(|e| SelectorValue::Var(e.var))
            }
            "@top-er" => {
                let (co_pairs, _) = discover_pairs(cur, rank);
                co_pairs.get(idx).map(|cp| SelectorValue::ErPair {
                    v1: cp.v1,
                    v2: cp.v2,
                    dom_l1: cp.dom_l1 as i64,
                    dom_l2: cp.dom_l2 as i64,
                })
            }
            "@top-eq" => {
                let (_, bridge_pairs) = discover_pairs(cur, rank);
                bridge_pairs
                    .get(idx)
                    .map(|bp| SelectorValue::Lits(vec![bp.v1 as i64, bp.v2 as i64]))
            }
            "@top-sim-eq" => {
                let pairs = discover_sim_eq(cur, &mut base_w);
                pairs
                    .get(idx)
                    .map(|&(v1, v2)| SelectorValue::Lits(vec![v1 as i64, v2 as i64]))
            }
            "@top-xor3" => {
                let (partials, _, _) = discover_motifs(cur, rank);
                partials
                    .get(idx)
                    .map(|p| SelectorValue::Lits(vec![p.v1 as i64, p.v2 as i64, p.v3 as i64]))
            }
            "@top-xor3-miss" => {
                let (partials, _, _) = discover_motifs(cur, rank);
                partials.get(idx).and_then(|p| {
                    p.missing
                        .first()
                        .map(|m| SelectorValue::Lits(vec![m[0] as i64, m[1] as i64, m[2] as i64]))
                })
            }
            "@top-bva" => {
                let entries =
                    discover_bva_previews(cur, rank, cfg.fl_fss_reach, cfg.fl_fss_metric, cap, &mut base_w);
                entries.get(idx).map(|e| {
                    SelectorValue::Lits(e.lits.iter().map(|&l| lit_to_dimacs(l) as i64).collect())
                })
            }
            "@top-bridge" => {
                let entries = discover_bridges(cur, rank);
                entries.get(idx).map(|e| {
                    SelectorValue::Lits(vec![lit_to_dimacs(e.l1) as i64, lit_to_dimacs(e.l2) as i64])
                })
            }
            other => {
                return Err(format!(
                    "Unknown selector '{other}' (supported: {SUPPORTED_SELECTORS}; append #k for 1-based rank)"
                ));
            }
        }
    };
    if let Some(c) = cache {
        if let Some(SelectorValue::Lits(xs)) = &val {
            base_w.bytes_copied += 8 * xs.len() as u64;
        }
        c.profile.bill(&key, &c.owner, base_w, ticks, false);
        // Never reuse an incomplete ranking or report a spurious miss.
        if c.ceiling.is_some_and(|limit| *ticks >= limit) { return Ok(None); }
        c.profile.rows.get_mut(&key).unwrap().misses += u64::from(val.is_none());
        c.values.insert((sel.to_string(), rank), val.clone());
    } else {
        *ticks += base_w.cache_ticks();
    }
    Ok(val)
}

fn resolve_seq_selectors(
    cur: &Formula,
    cfg: &PilotConfig,
    op: &str,
    rest: &str,
    ticks: &mut u64,
) -> Result<String, String> {
    Ok(resolve_seq_selectors_cached(cur, cfg, op, rest, ticks, None)?)
}

fn resolve_seq_selectors_cached(
    cur: &Formula,
    cfg: &PilotConfig,
    op: &str,
    rest: &str,
    ticks: &mut u64,
    mut cache: Option<&mut SelectorCache>,
) -> Result<String, StepError> {
    if !rest.contains('@') {
        return Ok(rest.to_string());
    }
    let mut out_tokens: Vec<String> = Vec::new();
    for tok in rest.split_whitespace() {
        let raw = tok.strip_prefix('-').unwrap_or(tok);
        if !raw.starts_with('@') {
            out_tokens.push(tok.to_string());
            continue;
        }
        let (sel, rank, negate) = parse_selector_token(tok)?;
        let val = probe_selector(cur, cfg, sel, rank, ticks, cache.as_deref_mut())?;
        if cache.as_ref().and_then(|c| c.ceiling).is_some_and(|limit| *ticks >= limit) {
            // Caller checks the budget before interpreting the arguments.
            return Ok(String::new());
        }
        let val = val.ok_or_else(|| StepError::Target("missing_candidate", format!("Selector '{raw}' found no candidate")))?;
        out_tokens.extend(val.operands(op).into_iter().map(|v| v.to_string()));
        if negate {
            let last = out_tokens.last_mut().unwrap();
            *last = (-last.parse::<i64>().map_err(|_| "Invalid selector literal")?).to_string();
        }
    }
    Ok(out_tokens.join(" "))
}

enum SeqStepOutcome {
    Next(Formula, Work, String),
    Terminal(&'static str, Work, String),
}

#[derive(Clone)]
struct Checkpoint {
    summary: FrontierSummary,
    hash: String,
    depth: usize,
    flags: SubtreeFlags,
    config: PilotConfig,
    macros: program::Macros,
    body: String,
    root: Option<program::Program>,
    frontier: Option<Box<search::Search>>,
    ticks: u64,
    selectors: u64,
    solver_budget: Option<u64>,
    selector_ns: u128,
    wall_ns: u128,
}

#[derive(Default,Clone)]
struct FrontierSummary {
    completed:u64, siblings:usize, depth:usize, min_vars:usize, max_vars:usize,
    unknown:usize, coverage:f64,
}

mod symmetry;
mod params;
mod program;
mod search;


#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlLocalMode {
    Cands,
    Cone,
}

impl FlLocalMode {
    fn as_str(self) -> &'static str {
        match self {
            Self::Cands => "cands",
            Self::Cone => "cone",
        }
    }
}

#[derive(Clone, Debug)]
struct FlLocalSpec {
    mode: FlLocalMode,
    hops: usize,
    limit: usize,
    seeds: Vec<usize>,
}

#[derive(Clone, Debug, Default)]
struct FlLocalStats {
    unchanged: bool,
    mode: &'static str,
    hops: usize,
    seeds: usize,
    cone_vars: usize,
    cone_clauses: usize,
    cands_selected: usize,
    cands_probed: usize,
    polarities_probed: usize,
    failed: usize,
    units: usize,
    equivs: usize,
    transient_bins: usize,
    published_bins: usize,
    materialized_bins: usize,
}

impl FlLocalStats {
    fn observe(&mut self, res: &crate::fl_probe::FlProbeResult) {
        self.cands_probed = res.cands_probed;
        self.polarities_probed = res.polarities_probed;
        self.failed = res.failed_lits;
        self.units = res.failed_lits + res.backbone_units + res.cpr_units;
        self.equivs = res.equivs;
        self.transient_bins = res.hbr_bins + res.c3_bins;
    }
}

fn parse_fl_local_spec(rest: &str, max_var: usize) -> Result<FlLocalSpec, String> {
    let mut mode: Option<FlLocalMode> = None;
    let mut hops: usize = 1;
    let mut limit: usize = 16;
    let mut seeds: Vec<usize> = Vec::new();
    for tok in rest.split_whitespace() {
        let low = tok.to_ascii_lowercase();
        if low == "cands" {
            if mode.is_some() {
                return Err("fl-local: duplicate mode specifier (use cands or cone once)".to_string());
            }
            mode = Some(FlLocalMode::Cands);
        } else if low == "cone" {
            if mode.is_some() {
                return Err("fl-local: duplicate mode specifier (use cands or cone once)".to_string());
            }
            mode = Some(FlLocalMode::Cone);
        } else if let Some(val) = low.strip_prefix("hops=") {
            let h = val
                .parse::<usize>()
                .map_err(|_| format!("fl-local: invalid hops '{val}' (expected 0..=4)"))?;
            if h > 4 {
                return Err(format!("fl-local: hops={h} out of range 0..=4"));
            }
            hops = h;
        } else if let Some(val) = low.strip_prefix("limit=") {
            let k = val
                .parse::<usize>()
                .map_err(|_| format!("fl-local: invalid limit '{val}' (expected 1..=64)"))?;
            if k == 0 || k > 64 {
                return Err(format!("fl-local: limit={k} out of range 1..=64"));
            }
            limit = k;
        } else {
            let raw = tok
                .parse::<i32>()
                .map_err(|_| format!("fl-local: invalid seed or option '{tok}'"))?;
            if raw == 0 {
                return Err("fl-local: seed literal/var cannot be 0".to_string());
            }
            let v = raw.unsigned_abs() as usize;
            if v > max_var {
                return Err(format!("fl-local: seed var {v} out of range 1..={max_var}"));
            }
            if !seeds.contains(&v) {
                seeds.push(v);
            }
        }
    }
    if seeds.is_empty() {
        return Err(
            "Usage: fl-local [cands|cone] [hops=0..4] [limit=1..64] <var|lit|@selector> [...]"
                .to_string(),
        );
    }
    Ok(FlLocalSpec {
        mode: mode.unwrap_or(FlLocalMode::Cands),
        hops,
        limit,
        seeds,
    })
}

fn remap_local_lit(l: Lit, local_to_orig: &[usize]) -> Lit {
    let ov = local_to_orig[lit_var(l)];
    if lit_is_neg(l) {
        lit_neg(lit_pos(ov))
    } else {
        lit_pos(ov)
    }
}

// Both scopes publish to a fresh board in input variable numbering.
// Temporary HBR/C3 edges never enter this list. Count only published pairs
// still present verbatim after reduction, excluding unrelated T0 shortenings.
fn finish_fl_local(
    cur: &Formula, frame: &PilotFrame, cfg: &PilotConfig,
    bb: Arc<GlobalBlackboard>, mut work: Work, lbl: String, mut stats: FlLocalStats,
    undo: &mut crate::reduce::UndoStack, model: &mut Option<Vec<u8>>,
) -> Result<(SeqStepOutcome, FlLocalStats), String> {
    if bb.epoch() == 0 {
        stats.unchanged = true;
        work.bytes_copied += cur.payload_bytes();
        return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
    }
    let mut published = Vec::new();
    bb.read_bins_since(&mut 0, &mut published);
    stats.published_bins = published.len();
    let (outcome, rstats) = reduce_with_config(cur, &bb, make_reduce_cfg(frame, cfg, "t0")?);
    work += rstats.work;
    let step = match outcome {
        ReduceOutcome::Sat(m) => {
            if !cur.verify_model(&m) {
                return Err("fl-local: invalid T0 witness".into());
            }
            *model = Some(m);
            SeqStepOutcome::Terminal("SAT", work, format!("{lbl}:sat"))
        }
        ReduceOutcome::Unsat => SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
        ReduceOutcome::Reduced(nf, u) => {
            if !published.is_empty() {
                use crate::lit::pack_bin;
                let mut pending: BTreeSet<_> = published.into_iter().map(|(a,b)| pack_bin(a,b)).collect();
                for cid in 0..nf.num_clauses() {
                    if let [a, b] = nf.clause(cid) {
                        stats.materialized_bins += usize::from(pending.remove(&pack_bin(*a,*b)));
                    }
                }
            }
            undo.append(u);
            SeqStepOutcome::Next(nf, work, lbl)
        }
    };
    Ok((step, stats))
}

fn run_fl_local(
    cur: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    spec: &FlLocalSpec,
    cached: Option<&adaptive::Cone>,
    undo: &mut crate::reduce::UndoStack,
    model: &mut Option<Vec<u8>>,
) -> Result<(SeqStepOutcome, FlLocalStats), String> {
    let n = cur.num_vars;
    let m = cur.num_clauses();
    let mut work = Work::default();
    let mut stats = FlLocalStats {
        mode: spec.mode.as_str(),
        hops: spec.hops,
        seeds: spec.seeds.len(),
        ..FlLocalStats::default()
    };

    // DIMACS empty clauses live outside the ordinary clause slab.
    if cur.unsat_on_load {
        let label = format!("fl-local:{}:unsat", spec.mode.as_str());
        return Ok((SeqStepOutcome::Terminal("UNSAT", work, label), stats));
    }
    if n == 0 || m < 2 {
        let lbl = format!("fl-local:{}(h={},c=0)", spec.mode.as_str(), spec.hops);
        stats.unchanged = true;
        work.bytes_copied += cur.payload_bytes();
        return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
    }

    let mut is_unit = vec![false; n + 1];
    for &u in &cur.unit_lits {
        let v = lit_var(u);
        if v <= n {
            is_unit[v] = true;
        }
    }

    work.bytes_copied += (n + 1) as u64;
    match spec.mode {
        FlLocalMode::Cands => {
            let (var_dist, _, bin_deg) = flight::neighborhood(cur, spec, &mut work);
            let max_d = spec.hops as u8;
            let mut cands: Vec<usize> = Vec::new();
            let mut cone_vars = 0usize;
            for v in 1..=n {
                if var_dist[v] <= max_d {
                    cone_vars += 1;
                    if !is_unit[v] && bin_deg[v] > 0 {
                        cands.push(v);
                    }
                }
            }
            cands.sort_unstable_by(|&a, &b| {
                var_dist[a]
                    .cmp(&var_dist[b])
                    .then_with(|| bin_deg[b].cmp(&bin_deg[a]))
                    .then_with(|| a.cmp(&b))
            });
            if cands.len() > spec.limit {
                cands.truncate(spec.limit);
            }
            stats.cone_vars = cone_vars;
            stats.cone_clauses = m;
            stats.cands_selected = cands.len();
            let lbl = format!("fl-local:cands(h={},c={})", spec.hops, cands.len());
            if cands.is_empty() {
                stats.unchanged = true;
                work.bytes_copied += cur.payload_bytes();
                return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
            }

            // Bill the 2x clause-slab scan performed by `fl_probe_depth1_with_cands`
            // (degree count pass + binary/2WL watchlist populate pass).
            work.clause_visits += (m as u64).saturating_mul(2);
            work.literal_reads += (cur.lit_slab.len() as u64).saturating_mul(2);

            let bb = Arc::new(GlobalBlackboard::new(n));
            let mut scratch = FlProbeScratch::new(n);
            let res = fl_probe_depth1_with_cands(cur, &bb, &mut scratch, Some(&cands), 40_000);
            work += scratch.work;
            stats.observe(&res);

            if res.unsat || bb.is_unsat() {
                return Ok((
                    SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                    stats,
                ));
            }
            if let Some(m) = res.sat_model.filter(|m| cur.verify_model(m)) {
                *model = Some(m);
                return Ok((SeqStepOutcome::Terminal("SAT", work, format!("{lbl}:sat")), stats));
            }
            finish_fl_local(cur, frame, cfg, bb, work, lbl, stats, undo, model)
        }
        FlLocalMode::Cone => {
            let built;
            let cone = if let Some(c) = cached {
                c
            } else {
                built = adaptive::Cone::build(cur, spec, &mut work);
                &built
            };
            let (orig_in_cone, cone_clauses) = (&cone.vars, cone.clauses);
            let (var_dist, clause_in_cone) = (&cone.dist, &cone.selected);
            work.bytes_copied += 8 * (n + 1) as u64 + 12 * (cone.size + 1) as u64;
            work.word_ops += (n + m + cone.size) as u64;
            let mut orig_to_local = vec![0usize; n + 1];
            let mut local_to_orig = vec![0usize];
            for v in 1..=n {
                if orig_in_cone[v] {
                    orig_to_local[v] = local_to_orig.len();
                    local_to_orig.push(v);
                }
            }
            let k = local_to_orig.len().saturating_sub(1);
            stats.cone_vars = k;
            stats.cone_clauses = cone_clauses;

            let mut lit_slab: Vec<Lit> = Vec::new();
            let mut clause_offs: Vec<u32> = Vec::with_capacity(cone_clauses + 1);
            clause_offs.push(0);
            let mut local_bin_deg = vec![0u32; k + 1];
            for cid in 0..m {
                if !clause_in_cone[cid] {
                    continue;
                }
                // Separate the remapping scan from compact payload storage
                // and from the two FL setup scans over the finished cone.
                work.clause_visits += 1;
                let cl = cur.clause(cid);
                if cl.len() < 2 {
                    continue;
                }
                work.literal_reads += cl.len() as u64;
                work.literal_writes += cl.len() as u64;
                for &l in cl {
                    let lv = orig_to_local[lit_var(l)];
                    let ll = if lit_is_neg(l) {
                        lit_neg(lit_pos(lv))
                    } else {
                        lit_pos(lv)
                    };
                    lit_slab.push(ll);
                }
                if cl.len() == 2 {
                    let lv0 = orig_to_local[lit_var(cl[0])];
                    let lv1 = orig_to_local[lit_var(cl[1])];
                    local_bin_deg[lv0] += 1;
                    local_bin_deg[lv1] += 1;
                }
                clause_offs.push(lit_slab.len() as u32);
            }

            let f_cone = Formula {
                num_vars: k,
                lit_slab,
                clause_offs,
                unit_lits: Vec::new(),
                unsat_on_load: false,
            };
            work.bytes_copied += f_cone.payload_bytes();

            let mut local_cands: Vec<usize> = Vec::new();
            for lv in 1..=k {
                let ov = local_to_orig[lv];
                if !is_unit[ov] && local_bin_deg[lv] > 0 {
                    local_cands.push(lv);
                }
            }
            local_cands.sort_unstable_by(|&a, &b| {
                let oa = local_to_orig[a];
                let ob = local_to_orig[b];
                var_dist[oa]
                    .cmp(&var_dist[ob])
                    .then_with(|| local_bin_deg[b].cmp(&local_bin_deg[a]))
                    .then_with(|| oa.cmp(&ob))
            });
            if local_cands.len() > spec.limit {
                local_cands.truncate(spec.limit);
            }
            stats.cands_selected = local_cands.len();
            let lbl = format!(
                "fl-local:cone(h={},v={},m={},c={})",
                spec.hops,
                k,
                f_cone.num_clauses(),
                local_cands.len()
            );
            if k == 0 || f_cone.num_clauses() < 2 || local_cands.is_empty() {
                stats.unchanged = true;
                work.bytes_copied += cur.payload_bytes();
                return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
            }

            // Bill the 2x clause-slab scan performed by `fl_probe_depth1_with_cands`
            // strictly on the compact cone sub-formula.
            work.clause_visits += (f_cone.num_clauses() as u64).saturating_mul(2);
            work.literal_reads += (f_cone.lit_slab.len() as u64).saturating_mul(2);

            let bb_cone = GlobalBlackboard::new(k);
            let mut scratch = FlProbeScratch::new(k);
            let res = fl_probe_depth1_with_cands(
                &f_cone,
                &bb_cone,
                &mut scratch,
                Some(&local_cands),
                40_000,
            );
            work += scratch.work;
            stats.observe(&res);

            // Soundness: C_local \subseteq F, so UNSAT on f_cone proves F is UNSAT.
            // Conversely, SAT on f_cone does NOT prove F is SAT, so ignore res.sat_model.
            if res.unsat || bb_cone.is_unsat() {
                return Ok((
                    SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                    stats,
                ));
            }
            if bb_cone.epoch() == 0 {
                stats.unchanged = true;
                work.bytes_copied += cur.payload_bytes();
                return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
            }

            let bb_main = Arc::new(GlobalBlackboard::new(n));
            let mut u_cur = 0usize;
            let mut units_buf = Vec::new();
            bb_cone.read_units_since(&mut u_cur, &mut units_buf);
            for &lu in &units_buf {
                work.literal_writes += 1;
                work.bytes_copied += 4;
                if bb_main.publish_unit(remap_local_lit(lu, &local_to_orig))
                    == PublishRes::GlobalUnsat
                {
                    return Ok((
                        SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                        stats,
                    ));
                }
            }
            let mut e_cur = 0usize;
            let mut equivs_buf = Vec::new();
            bb_cone.read_equivs_since(&mut e_cur, &mut equivs_buf);
            for &(la, lb) in &equivs_buf {
                work.literal_writes += 2;
                work.bytes_copied += 8;
                if bb_main.publish_equiv(
                    remap_local_lit(la, &local_to_orig),
                    remap_local_lit(lb, &local_to_orig),
                ) == PublishRes::GlobalUnsat
                {
                    return Ok((
                        SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                        stats,
                    ));
                }
            }
            let mut b_cur = 0usize;
            let mut bins_buf = Vec::new();
            bb_cone.read_bins_since(&mut b_cur, &mut bins_buf);
            for &(la, lb) in &bins_buf {
                work.literal_writes += 2;
                work.bytes_copied += 8;
                if bb_main.publish_bin(
                    remap_local_lit(la, &local_to_orig),
                    remap_local_lit(lb, &local_to_orig),
                ) == PublishRes::GlobalUnsat
                {
                    return Ok((
                        SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                        stats,
                    ));
                }
            }

            finish_fl_local(cur, frame, cfg, bb_main, work, lbl, stats, undo, model)
        }
    }
}

fn apply_seq_step(
    cur: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    op: &str,
    rest: &str,
    undo: &mut crate::reduce::UndoStack,
    model: &mut Option<Vec<u8>>,
    probe: &mut Option<FlLocalStats>,
    local: Option<&FlLocalSpec>,
    cached: Option<&adaptive::Cone>,
) -> Result<SeqStepOutcome, String> {
    match op {
        "sym-break" => symmetry::apply(cur, rest),
        "def-or" | "def-and" | "def-or1" => {
            let lits = parse_lits_in_range(rest, cur.num_vars)?;
            if lits.len() != 2 || lit_var(lits[0]) == lit_var(lits[1]) {
                return Err(format!("Usage in seq: {op} <l1> <l2> (two distinct vars)"));
            }
            let res = match op {
                "def-and" => define_and(cur, lits[0], lits[1]),
                "def-or1" => define_or_onesided(cur, lits[0], lits[1]),
                _ => define_or(cur, lits[0], lits[1]),
            };
            let (nf, z, rew) = res.ok_or_else(|| format!("{op} failed on current formula"))?;
            let w = transform_work(cur, Some(&nf));
            Ok(SeqStepOutcome::Next(nf, w, format!("{op}:z{z}(rew={rew})")))
        }
        "def-xor" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.len() != 2 {
                return Err("Usage in seq: def-xor <v1> <v2>".to_string());
            }
            let v1 = toks[0].parse::<usize>().map_err(|_| "Invalid var in def-xor".to_string())?;
            let v2 = toks[1].parse::<usize>().map_err(|_| "Invalid var in def-xor".to_string())?;
            if v1 == 0 || v2 == 0 || v1 > cur.num_vars || v2 > cur.num_vars || v1 == v2 {
                return Err(format!("def-xor vars must be distinct in 1..={}", cur.num_vars));
            }
            match define_xor2(cur, v1, v2) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("def-xor({v1},{v2}):unsat"))),
                Some((nf, z, pairs)) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("def-xor:z{z}(pairs={pairs})")))
                }
            }
        }
        "def-ite" => {
            let lits = parse_lits_in_range(rest, cur.num_vars)?;
            if lits.len() != 3
                || lit_var(lits[0]) == lit_var(lits[1])
                || lit_var(lits[0]) == lit_var(lits[2])
                || lit_var(lits[1]) == lit_var(lits[2])
            {
                return Err("Usage in seq: def-ite <c> <t> <e> (three distinct vars)".to_string());
            }
            match define_ite(cur, lits[0], lits[1], lits[2]) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "def-ite:unsat".to_string())),
                Some((nf, z, pairs)) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("def-ite:z{z}(pairs={pairs})")))
                }
            }
        }
        "bva" => {
            let lits = parse_lits_in_range(rest, cur.num_vars)?;
            if lits.len() < 2 {
                return Err("Usage in seq: bva <l1> <l2> [l3 ...]".to_string());
            }
            let (nf, z, matched, q) = define_bva(cur, &lits)
                .ok_or_else(|| "bva found no complete biclique (or duplicate vars)".to_string())?;
            let w = transform_work(cur, Some(&nf));
            Ok(SeqStepOutcome::Next(nf, w, format!("bva:z{z}({matched}->{})", lits.len() + q)))
        }
        "add-clause" => {
            let (req_rup, lit_str) = parse_rup_flag(rest);
            let lits = parse_lits_in_range(lit_str, cur.num_vars)?;
            let (nf_opt, rup) = add_lemma_clause(cur, &lits, req_rup)?;
            match nf_opt {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", rup.move_work(cur, None), format!("add-clause:{}:unsat", rup.status.as_str()))),
                Some(nf) => {
                    let w = rup.move_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("add-clause{}({})", format_cube(&lits), rup.status.as_str())))
                }
            }
        }
        "res-pair" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.len() != 2 {
                return Err("Usage in seq: res-pair <cid1> <cid2>".to_string());
            }
            let c1 = toks[0].parse::<usize>().map_err(|_| "Invalid cid1 in res-pair".to_string())?;
            let c2 = toks[1].parse::<usize>().map_err(|_| "Invalid cid2 in res-pair".to_string())?;
            match resolve_clause_pair(cur, c1, c2)? {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("res-pair({c1},{c2}):unsat"))),
                Some((nf, pv, _, _)) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("res-pair({c1},{c2}:v{pv})")))
                }
            }
        }
        "hbr" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.is_empty() || toks[0].eq_ignore_ascii_case("all") {
                let limit = toks.get(1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(256);
                match apply_hbr_all(cur, limit) {
                    None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "hbr:all:unsat".to_string())),
                    Some((nf, ab, au)) => {
                        let w = transform_work(cur, Some(&nf));
                        Ok(SeqStepOutcome::Next(nf, w, format!("hbr:all(+{ab}b,+{au}u)")))
                    }
                }
            } else {
                let lits = parse_lits_in_range(rest, cur.num_vars)?;
                if lits.len() != 2 {
                    return Err("Usage in seq: hbr [<l1> <l2> | all [limit]]".to_string());
                }
                match apply_hbr_pair(cur, lits[0], lits[1])? {
                    None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "hbr:unsat".to_string())),
                    Some((nf, ab, au)) => {
                        let w = transform_work(cur, Some(&nf));
                        Ok(SeqStepOutcome::Next(nf, w, format!("hbr(+{ab}b,+{au}u)")))
                    }
                }
            }
        }
        "bridge" => {
            let lits = parse_lits_in_range(rest, cur.num_vars)?;
            if lits.len() != 2 {
                return Err("Usage in seq: bridge <l1> <l2>".to_string());
            }
            match apply_bridge(cur, lits[0], lits[1])? {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "bridge:unsat".to_string())),
                Some(BridgeResult::Hbr { formula, added_bins, added_units, .. }) => {
                    let w = transform_work(cur, Some(&formula));
                    Ok(SeqStepOutcome::Next(formula, w, format!("bridge:hbr(+{added_bins}b,+{added_units}u)")))
                }
                Some(BridgeResult::Factorized { formula, z, rewritten, .. }) => {
                    let w = transform_work(cur, Some(&formula));
                    Ok(SeqStepOutcome::Next(formula, w, format!("bridge:z{z}(rew={rewritten})")))
                }
            }
        }
        "del-clause" => {
            let (req_rup, cid_str) = parse_rup_flag(rest);
            let cid = cid_str.parse::<usize>().map_err(|_| "Usage in seq: del-clause [--rup] <cid>".to_string())?;
            let (nf, _, rup) = delete_clause(cur, cid, req_rup)?;
            let w = rup.move_work(cur, Some(&nf));
            Ok(SeqStepOutcome::Next(nf, w, format!("del-clause({cid}:{})", rup.status.as_str())))
        }
        "assume" => {
            let lits = parse_assumptions(rest, cur)?;
            for &l in &lits { undo.push(crate::reduce::UndoOp::SetLit(l)); }
            match restrict_formula_lits(cur, &lits) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("assume{}:unsat", format_cube(&lits)))),
                Some(nf) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("assume{}", format_cube(&lits))))
                }
            }
        }
        "subst" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.len() != 2 {
                return Err("Usage in seq: subst <v> <lit>".to_string());
            }
            let v = toks[0].parse::<usize>().map_err(|_| "Invalid var in subst".to_string())?;
            let dlit = toks[1].parse::<i32>().map_err(|_| "Invalid lit in subst".to_string())?;
            if dlit == 0 {
                return Err("subst literal cannot be 0".to_string());
            }
            let lit = lit_from_dimacs(dlit);
            if v == 0 || v > cur.num_vars || lit_var(lit) == 0 || lit_var(lit) > cur.num_vars {
                return Err(format!("subst args out of range 1..={}", cur.num_vars));
            }
            if v == lit_var(lit) {
                return Err("subst requires distinct variables".to_string());
            }
            undo.push(crate::reduce::UndoOp::CopyEquiv { var: v, rep: lit });
            match substitute_equiv(cur, lit_var(lit), v, lit_is_neg(lit)) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("subst({v}:={dlit}):unsat"))),
                Some(nf) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("subst({v}:={dlit})")))
                }
            }
        }
        "resolve" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.is_empty() || toks.len() > 2 {
                return Err("Usage in seq: resolve <v> [max_res]".to_string());
            }
            let v = toks[0].parse::<usize>().map_err(|_| "Invalid var in resolve".to_string())?;
            let max_res = if toks.len() == 2 {
                toks[1].parse::<usize>().map_err(|_| "Invalid max_res in resolve".to_string())?
            } else {
                2048
            };
            if v == 0 || v > cur.num_vars {
                return Err(format!("resolve var must be in 1..={}", cur.num_vars));
            }
            match resolve_var(cur, v, max_res) {
                Err(e) => Err(e),
                Ok(None) => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("resolve({v}):unsat"))),
                Ok(Some((nf, res_cnt, _))) => {
                    let w = transform_work(cur, Some(&nf));
                    let pos_clauses = (0..cur.num_clauses()).map(|i| cur.clause(i))
                        .filter(|c| c.contains(&lit_pos(v)))
                        .map(|c| c.iter().copied().filter(|&l| l != lit_pos(v)).collect()).collect();
                    undo.push(crate::reduce::UndoOp::ElimVar { var: v, pos_clauses });
                    Ok(SeqStepOutcome::Next(nf, w, format!("resolve({v},res={res_cnt})")))
                }
            }
        }
        "pass" => {
            let pass_name = rest.to_ascii_lowercase();
            let rcfg = make_reduce_cfg(frame, cfg, &pass_name)?;
            let bb = Arc::new(GlobalBlackboard::new(cur.num_vars));
            let _native = trace::native_scope(pass_name=="t0");
            let (out_res, rstats) = reduce_with_config(cur, &bb, rcfg);
            let work = rstats.work;
            match out_res {
                ReduceOutcome::Sat(m) => { *model = Some(m); Ok(SeqStepOutcome::Terminal("SAT", work, format!("pass:{pass_name}"))) },
                ReduceOutcome::Unsat => Ok(SeqStepOutcome::Terminal("UNSAT", work, format!("pass:{pass_name}"))),
                ReduceOutcome::Reduced(nf, u) => { undo.append(u); Ok(SeqStepOutcome::Next(nf, work, format!("pass:{pass_name}"))) },
            }
        }
        "fl-local" => {
            let spec = local.ok_or("Missing probe specification")?;
            let (outcome, stats) = run_fl_local(cur, frame, cfg, spec, cached, undo, model)?;
            *probe = Some(stats);
            Ok(outcome)
        }
        other => Err(format!(
            "Unsupported step '{other}' in seq (supported: sym-break, def-or, def-or1, def-and, def-xor, def-ite, bva, add-clause, res-pair, hbr, bridge, del-clause, assume, subst, resolve, pass, fl-local)"
        )),
    }
}

fn write_status<W: Write>(out: &mut W, frame: &PilotFrame, depth: usize, cfg: &PilotConfig) {
    let f = &frame.formula;
    let (snap, a_tot, a2, deficit, fl_open, m2_eff) =
        formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
    let fh = formula_fingerprint(f);
    let m_long = f.num_clauses().saturating_sub(snap.bins);
    let p_ratio = if snap.clauses > 0 {
        m_long as f64 / snap.clauses as f64
    } else {
        0.0
    };
    let prof = active_profile_label(frame, cfg);
    if cfg.json_mode {
        let _ = writeln!(
            out,
            "{{\"event\":\"status\",\"step\":{},\"depth\":{},\"profile\":\"{}\",\"label\":\"{}\",\"hash\":\"{}\",\"n\":{},\"m\":{},\"m2\":{},\"m3\":{},\"lits\":{},\"a_tot\":{:.4},\"a2\":{:.4},\"p\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\",\"cum_ticks\":{},\"siblings\":{},\"fl_metric\":\"{}\",\"m2_eff\":{:.2}}}",
            depth,
            frame.depth,
            prof,
            json_escape(&frame.label),
            &fh[..12],
            snap.vars,
            snap.clauses,
            snap.bins,
            m_long,
            snap.lits,
            a_tot,
            a2,
            p_ratio,
            deficit,
            if fl_open { "OPEN" } else { "CLOSED" },
            frame.work.cache_ticks(),
            frame.siblings.len(),
            cfg.fl_fss_metric.as_str(),
            m2_eff
        );
    } else {
        let eff_note = if cfg.fl_fss_metric == FlFssMetric::Effective {
            format!(" m2_eff={m2_eff:.1}")
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "[step {} | {} | prof={} | hash={}] n={} m={} (m2={}, m3={}){} | a_tot={:.3} a2={:.3} p={:.3} | fss_deficit={:.1} (fl={}) | cum_ticks={} | siblings={}",
            depth,
            frame.label,
            prof,
            &fh[..12],
            snap.vars,
            snap.clauses,
            snap.bins,
            m_long,
            eff_note,
            a_tot,
            a2,
            p_ratio,
            deficit,
            if fl_open { "OPEN" } else { "CLOSED" },
            frame.work.cache_ticks(),
            frame.siblings.len()
        );
    }
}


struct DiffMetrics {
    n: usize,
    m: usize,
    m2: usize,
    m3: usize,
    fss_deficit: f64,
    fl_open: bool,
}

fn compute_diff_metrics(f: &Formula, reach: Option<f64>, metric: FlFssMetric) -> DiffMetrics {
    let (snap, _, _, fss_deficit, fl_open, _) = formula_metrics(f, reach, metric);
    let m3 = snap.clauses.saturating_sub(snap.bins).saturating_sub(f.unit_lits.len());
    DiffMetrics { n: snap.vars, m: snap.clauses, m2: snap.bins, m3, fss_deficit, fl_open }
}

struct FormulaDiff {
    m_base: DiffMetrics,
    m_cur: DiffMetrics,
    eliminated_vars: Vec<usize>,
    new_vars: Vec<usize>,
    added_bins: Vec<(i32, i32)>,
    removed_bins: Vec<(i32, i32)>,
    new_equivs: Vec<(usize, usize, bool)>, // (u, v, same_sign)
    added_long: Vec<Vec<i32>>,
    removed_long: Vec<Vec<i32>>,
    shortened: Vec<(Vec<i32>, Vec<i32>)>, // (old_clause, new_shorter_clause)
    tri_base: usize,
    tri_cur: usize,
    dia_base: usize,
    dia_cur: usize,
    new_xor3_complete: Vec<(usize, usize, usize, u8)>,
    new_xor3_partial: Vec<(usize, usize, usize, u8)>,
}

fn formula_active_vars(f: &Formula) -> BTreeSet<usize> {
    let mut vars = BTreeSet::new();
    for &l in &f.unit_lits {
        vars.insert(lit_var(l));
    }
    for ci in 0..f.num_clauses() {
        for &l in f.clause(ci) {
            vars.insert(lit_var(l));
        }
    }
    vars
}

fn canonical_bins(f: &Formula) -> BTreeSet<(i32, i32)> {
    let mut out = BTreeSet::new();
    for ci in 0..f.num_clauses() {
        let cl = f.clause(ci);
        if cl.len() == 2 {
            let da = lit_to_dimacs(cl[0]);
            let db = lit_to_dimacs(cl[1]);
            if da <= db { out.insert((da, db)); } else { out.insert((db, da)); }
        }
    }
    out
}

fn canonical_longs(f: &Formula) -> BTreeSet<Vec<i32>> {
    let mut out = BTreeSet::new();
    for ci in 0..f.num_clauses() {
        let mut c: Vec<i32> = f.clause(ci).iter().map(|&l| lit_to_dimacs(l)).collect();
        c.sort_unstable();
        c.dedup();
        if c.len() >= 3 {
            out.insert(c);
        }
    }
    out
}

fn binary_equivs(bins: &BTreeSet<(i32, i32)>) -> BTreeSet<(usize, usize, bool)> {
    let mut out = BTreeSet::new();
    for &(a, b) in bins {
        let ua = a.unsigned_abs() as usize;
        let ub = b.unsigned_abs() as usize;
        if ua == ub { continue; }
        let (u, v) = if ua < ub { (ua, ub) } else { (ub, ua) };
        let ui = u as i32;
        let vi = v as i32;
        // u == v  <=>  (-u, v) and (-v, u)
        let p1 = if -ui <= vi { (-ui, vi) } else { (vi, -ui) };
        let p2 = if -vi <= ui { (-vi, ui) } else { (ui, -vi) };
        if bins.contains(&p1) && bins.contains(&p2) {
            out.insert((u, v, true));
        }
        // u != v  <=>  (u, v) and (-u, -v)
        let q1 = (ui, vi);
        let q2 = (-vi, -ui);
        if bins.contains(&q1) && bins.contains(&q2) {
            out.insert((u, v, false));
        }
    }
    out
}

fn xor3_blocks(f: &Formula) -> (BTreeSet<(usize, usize, usize, u8)>, BTreeSet<(usize, usize, usize, u8)>) {
    let mut triples: BTreeMap<(usize, usize, usize), u8> = BTreeMap::new();
    for ci in 0..f.num_clauses() {
        let cl = f.clause(ci);
        if cl.len() != 3 { continue; }
        let mut items = [
            (lit_var(cl[0]), lit_is_neg(cl[0])),
            (lit_var(cl[1]), lit_is_neg(cl[1])),
            (lit_var(cl[2]), lit_is_neg(cl[2])),
        ];
        items.sort_by_key(|x| x.0);
        if items[0].0 == items[1].0 || items[1].0 == items[2].0 { continue; }
        let mask_bit = (usize::from(items[0].1) << 2)
            | (usize::from(items[1].1) << 1)
            | usize::from(items[2].1);
        *triples.entry((items[0].0, items[1].0, items[2].0)).or_insert(0) |= 1u8 << mask_bit;
    }
    // Even parity (x1^x2^x3 == 0) forbids odd-negation patterns: 0b001, 0b010, 0b100, 0b111 => mask 0b1001_0110 = 0x96
    // Odd  parity (x1^x2^x3 == 1) forbids even-negation patterns: 0b000, 0b011, 0b101, 0b110 => mask 0b0110_1001 = 0x69
    let mut complete = BTreeSet::new();
    let mut partial3 = BTreeSet::new();
    for ((v1, v2, v3), m) in triples {
        for (rhs, target) in [(0u8, 0x96u8), (1u8, 0x69u8)] {
            let cnt = (m & target).count_ones();
            if cnt == 4 {
                complete.insert((v1, v2, v3, rhs));
            } else if cnt == 3 {
                partial3.insert((v1, v2, v3, rhs));
            }
        }
    }
    (complete, partial3)
}

fn is_strict_subset_sorted(small: &[i32], big: &[i32]) -> bool {
    if small.len() >= big.len() { return false; }
    small.iter().all(|x| big.binary_search(x).is_ok())
}

fn compute_formula_diff(
    base: &Formula,
    cur: &Formula,
    fl_reach: Option<f64>,
    metric: FlFssMetric,
) -> FormulaDiff {
    let m_base = compute_diff_metrics(base, fl_reach, metric);
    let m_cur = compute_diff_metrics(cur, fl_reach, metric);
    let v_base = formula_active_vars(base);
    let v_cur = formula_active_vars(cur);
    let eliminated_vars: Vec<usize> = v_base.difference(&v_cur).copied().collect();
    let new_vars: Vec<usize> = v_cur.difference(&v_base).copied().collect();

    let b_base = canonical_bins(base);
    let b_cur = canonical_bins(cur);
    let added_bins: Vec<(i32, i32)> = b_cur.difference(&b_base).copied().collect();
    let removed_bins: Vec<(i32, i32)> = b_base.difference(&b_cur).copied().collect();

    let eq_base = binary_equivs(&b_base);
    let eq_cur = binary_equivs(&b_cur);
    let new_equivs: Vec<(usize, usize, bool)> = eq_cur.difference(&eq_base).copied().collect();

    let l_base = canonical_longs(base);
    let l_cur = canonical_longs(cur);
    let added_long: Vec<Vec<i32>> = l_cur.difference(&l_base).cloned().collect();
    let removed_long: Vec<Vec<i32>> = l_base.difference(&l_cur).cloned().collect();

    // Detect shortened clauses: any newly added binary or long clause that is a strict subset of a removed long clause
    let mut shortened: Vec<(Vec<i32>, Vec<i32>)> = Vec::new();
    let mut new_candidates: Vec<Vec<i32>> = added_bins.iter().map(|&(a, b)| vec![a, b]).collect();
    new_candidates.extend(added_long.iter().cloned());
    for nc in &new_candidates {
        if let Some(old_cl) = removed_long.iter().find(|rc| is_strict_subset_sorted(nc, rc)) {
            shortened.push((old_cl.clone(), nc.clone()));
        }
    }

    let (_, tri_base, dia_base) = discover_motifs(base, 0);
    let (_, tri_cur, dia_cur) = discover_motifs(cur, 0);
    let (xc_base, xp_base) = xor3_blocks(base);
    let (xc_cur, xp_cur) = xor3_blocks(cur);
    let new_xor3_complete: Vec<(usize, usize, usize, u8)> = xc_cur.difference(&xc_base).copied().collect();
    let new_xor3_partial: Vec<(usize, usize, usize, u8)> = xp_cur.difference(&xp_base).copied().collect();

    FormulaDiff {
        m_base,
        m_cur,
        eliminated_vars,
        new_vars,
        added_bins,
        removed_bins,
        new_equivs,
        added_long,
        removed_long,
        shortened,
        tri_base,
        tri_cur,
        dia_base,
        dia_cur,
        new_xor3_complete,
        new_xor3_partial,
    }
}

fn json_int_slice(xs: &[i32]) -> String {
    let inner = xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
    format!("[{inner}]")
}

fn json_usize_slice(xs: &[usize]) -> String {
    let inner = xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
    format!("[{inner}]")
}

fn json_str_slice(xs: &[String]) -> String {
    let inner = xs.iter().map(|s| format!("\"{}\"", json_escape(s))).collect::<Vec<_>>().join(",");
    format!("[{inner}]")
}

fn write_help<W: Write>(out: &mut W) {
    let _ = writeln!(
        out,
        "Pilot commands:\n  \
         status                       Show wavefront metrics (n, m, m2, m2_eff, a2, FSS deficit, fl gate)\n  \
         cands [K]                    Show built-in splitter choices + top-K vars with +/- T0 previews\n  \
         inspect <var>                Show binary neighbors, clause IDs, and long clauses touching +<var> / -<var>\n  \
         clauses [var|lit|--len L|--limit K] List clauses with cid indices for res-pair / del-clause\n  \
         components                   Report connected components of the clause-variable primal graph\n  \
         cut-check [--t0] <v|l ...>   Analyze whether removing vars (or restricting+T0) disconnects the graph\n  \
         pairs [K]                    Discover top-K 3-clause co-occurring pairs & binary-bridge (Zykov) pairs\n  \
         motifs [K]                   Discover partial XOR3 triples (with missing clauses) & BIG triangles/diamonds\n  \
         wave [--balanced] [K]        Rank top literals (or balanced vars with --balanced) by T0 fss_deficit drop\n  \
         wave-vars [K]                Balanced cliff-crosser ranking: min max(def(+v), def(-v)) + both_open\n  \
         preview-er [K]               Dry-run ER preview (def-or/def-xor): rewritten clauses, dm2, d_fss_deficit\n  \
         preview-bva [K]              Dry-run one-sided BVA biclique preview: matched clauses, net clause delta\n  \
         preview-bridge [K]           Dry-run bipolar bridge/HBR preview ranked by Delta m2_eff (alias: preview-hbr)\n  \
         probe <lit1> [lit2 ...]      Dry-run restricting by literals + T0 (no state change)\n  \
         pass <name>                  Apply one pass or comma ladder (t0|oneway_fl|fl|fl1|dl|fl1,dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full)\n  \
         fl-local [cands|cone] [hops=H] [limit=K] <v|lit|@sel> [...]  Locally-scoped depth-1 FL (candidate or compact cone)\n  \
         add-clause [--rup] <l1 ...>  Commit single clause/lemma with strict RUP check and T0 fallback\n  \
         del-clause [--rup] <cid>     Delete clause cid with automatic RUP redundancy check\n  \
         res-pair <cid1> <cid2>       Resolve two clauses on their unique complementary pivot\n  \
         hbr [<l1> <l2>|all [limit]]  Apply targeted or global Hyper-Binary Resolution\n  \
         bridge <l1> <l2>             Apply bipolar bridge compression (HBR if c+*c-<=c++c-, else factorized z)\n  \
         assume <l1> [l2 ...]         Commit single-branch literal restriction (reports autarky=true/false)\n  \
         subst <v> <lit>              Commit single-branch variable substitution x_v := lit\n  \
         def-or <l1> <l2>             Commit ER Tseitin def z <-> (l1 v l2) and rewrite clauses\n  \
         def-or1 <l1> <l2>            Commit one-sided ER OR (omits redundant binaries so m2/fss_deficit is unspoofed)\n  \
         def-and <l1> <l2>            Commit ER Tseitin def z <-> (l1 /\\ l2) and rewrite (~l1 v ~l2) clauses\n  \
         def-xor <v1> <v2>            Commit ER Tseitin def z <-> (v1 ^ v2) and compress XOR-pair clauses\n  \
         def-ite <c> <t> <e>          Commit 3-input ER ITE def z <-> ITE(c,t,e) and compress ITE-pair clauses\n  \
         bva <l1> <l2> [l3 ...]       Commit one-sided Bounded Variable Addition on complete biclique L x R\n  \
         resolve <v> [max_res]        Commit manual single-variable Davis-Putnam / BVE elimination of <v>\n  \
         split <rule> [idx]           Commit a built-in SplitRule (sp-cube4|sp-tau4|up-big|big-ms|...) and enter branch idx\n  \
         branch <c1> | <c2> ...       Commit manual cubes (e.g. 'branch 12 17 | 12 -17 | -12')\n  \
         eqsplit <v1> <v2>            Commit manual equivalence/parity cut (v2 := +v1 | v2 := -v1)\n  \
         xorsplit <v1> <v2> [v3 ...]  Commit generalized k-XOR parity partition (even | odd; k>=2)\n  \
         card-split <l1..lk> <= <b>   Commit cardinality partition (sum<=b | sum>=b+1)\n  \
         clausesplit <l1> [l2 ...]    Commit semantic clause cut (F /\\ (l1 v ... v lk) | F[~l1 ... ~lk])\n  \
         split LIT recurse NAME       End a policy with a recursive two-way literal split (inside eval-seq)\n  \
         eqsplit/xorsplit/clausesplit ... recurse NAME  Recursive structural split (parity, k-XOR, or clause cut)\n  \
         solve-leaf | solve           Finish with the bit solver (up to 22 variables) or native solver\n  \
         solo [on|off]                Disable native search and expose open branches\n  \
         macro NAME = STEPS | macros  Define or list session programs\n  \
         expand-seq STEPS             Preview concrete steps without committing or searching\n  \
         repeat N STEP                Commit up to N iterations, stopping on convergence\n  \
         while [N] EXPR do STEP       Repeat STEP while EXPR holds (default bound 256, stops on fixpoint)\n  \
         noop                         Zero-cost no-op step inside conditional or loop bodies\n  \
         if EXPR then A [else if ... else B] Compound predicates: and, or, not/!, (...), [!]has @SEL, METRIC OP X\n  \
         seq <c1> ; <c2> [; ...]      Commit multi-step rewrite/pass macro (@top-var|jw|bal-var|big-var|bve-var|bve-shrink|cut-var|wave|wave-var|er|bva|bridge|eq|sim-eq|xor3|xor3-miss, @split:<rule>)\n  \
         next                         Switch to next saved sibling branch on current frame\n  \
         ascend                       Walk up to nearest ancestor with remaining siblings and enter its next sibling\n  \
         path                         Show full ancestry stack from root to current frame\n  \
         siblings                     Show explored and remaining sibling branches on current frame\n  \
         diff [bookmark]              Structural diff vs bookmark (or previous step): bins, vars, equivs, shortened, XOR3\n  \
         eval-pass <name>             Counterfactual: pass <name> + autopilot (reports pass + downstream CacheTicks)\n  \
         eval-add-clause [--rup] ...  Counterfactual: single clause/lemma + autopilot\n  \
         eval-del-clause [--rup] cid  Counterfactual: clause deletion + autopilot\n  \
         eval-res-pair <c1> <c2>      Counterfactual: single-pair resolution + autopilot\n  \
         eval-hbr [<l1> <l2>|all [N]] Counterfactual: Hyper-Binary Resolution + autopilot\n  \
         eval-bridge <l1> <l2>        Counterfactual: bipolar bridge compression + autopilot\n  \
         eval-assume <l1> [l2 ...]    Counterfactual: single-branch restriction + autopilot\n  \
         eval-subst <v> <lit>         Counterfactual: single-branch equivalence subst + autopilot\n  \
         eval-def-or <l1> <l2>        Counterfactual: ER Tseitin z <-> (l1 v l2) + autopilot\n  \
         eval-def-or1 <l1> <l2>       Counterfactual: one-sided ER OR + autopilot\n  \
         eval-def-and <l1> <l2>       Counterfactual: ER Tseitin z <-> (l1 /\\ l2) + autopilot\n  \
         eval-def-xor <v1> <v2>       Counterfactual: ER Tseitin z <-> (v1 ^ v2) + autopilot\n  \
         eval-def-ite <c> <t> <e>     Counterfactual: 3-input ER ITE + autopilot\n  \
         eval-bva <l1> <l2> [l3 ...]  Counterfactual: one-sided BVA biclique + autopilot\n  \
         model / verify-model / save-model FILE   Inspect the last verified policy witness\n  \
         sample-total N|off           Sample cumulative work at DFS boundaries\n  \
         sym-break A:B [C:D ...]      Verify permutation and break symmetry in seq\n  \
         portfolio --stats --keep=I:NAME ...   Retain one Solo cutoff\n  \
         int NAME = EXPR              Bind a checked integer in a sequence\n  \
         for I = A..B do STEP         Loop over inclusive bounds, up to 256 iterations\n  \
         registers                     Last evaluation banks and child feedback\n  \
         set path.NAME = EXPR / set search.NAME = EXPR (in seq)\n  \
         diff-policy A B [count=N] [align=dfs|path|residual]\n  \
         inspect-learning NAME [arm=path.arm register=search.NAME tail=N]\n  \
         trace-policy [N] NAME [from=I count=N only=FILTER tail=N]\n  \
         compare-policy NAME NAME ...   Independent matched searches\n  \
         compare-normalize [plain compact full]   Compare isolated reductions\n  \
         normalize STEP               Shared-board compact, scc and fixpoint macros\n  \
         sym-chain blocks=RxS A..B    Verify compact cycles and run t0 after each stage\n  \
         fallbacks                    Last policy fallback reasons\n  \
         audit-work                   Reconcile the last individual policy score\n  \
         portfolio [--stats] CALL:TICKS ...    Restart policies under combined budgets\n  \
         portfolio NAME P=1..5 budget=1000,5000   Restart a grid for each budget\n  \
         choicesplit @smallest-eo [order=natural|reverse|degree|least-constraining] recurse NAME (in eval-seq)\n  \
         sweep-param NAME P=1..10:1   Evaluate numeric macro arguments\n  \
         cutoff-selector / cutoff-total TICKS|off, set-max-depth N\n  \
         checkpoints / checkpoint-info NAME / drop-checkpoint NAME\n  \
         save-checkpoint / load-checkpoint NAME FILE, resume-latest TICKS\n  \
         checkpoint NAME / resume NAME TICKS      Save or continue a Solo cutoff\n  \
         eval-seq <c1> ; <c2> [; ..]  Counterfactual: multi-step macro (supports @top-* selectors) + autopilot\n  \
         eval-resolve <v> [max_res]   Counterfactual: manual BVE resolve <v> + autopilot\n  \
         eval-split <rule>            Counterfactual: autopilot branches of <rule> and report total CacheTicks\n  \
         eval-var <v>                 Counterfactual: autopilot 2-way split (+v | -v)\n  \
         eval-eq <v1> <v2>            Counterfactual: autopilot 2-var parity cut (v2 := +v1 | v2 := -v1)\n  \
         eval-xor3 <v1> <v2> <v3>     Counterfactual: autopilot 3-var XOR parity cut (even | odd)\n  \
         eval-xor <v1> <v2> [v3 ...]  Counterfactual: autopilot generalized k-XOR parity cut (even | odd)\n  \
         eval-card <l1..lk> <= <b>    Counterfactual: autopilot cardinality split (sum<=b | sum>=b+1)\n  \
         eval-clause <l1> [l2 ...]    Counterfactual: autopilot semantic clause cut (F /\\ C | F[~C])\n  \
         eval-branch <c1> | <c2>..    Counterfactual: autopilot manual disjoint cubes\n  \
         eval-all [on|off]            Toggle evaluating ALL branches on SAT (disables short-circuit bias)\n  \
         profile [auto|full|in-tree|low] Show/set reduction profile (auto=faithful root/in-tree)\n  \
         set-split [rule]             Show/set active SplitRule (sp-cube4|up-big|sp-tau4|big-ms|...)\n  \
         set-fl-reach [R|off|default] Show/set active FSS fl gate reach (default 75.0)\n  \
         set-fl-metric [raw|effective] Show/set FSS fl gate metric (raw=m2 | effective=Molloy-Reed m2_eff)\n  \
         set-ladder [spec|default]    Show/set active reduction ladder\n  \
         set-root-leaf [on|off]       Try the configured leaf limit before root reduction\n  \
         set-leaf-limit [N]           Show/set active bit_leaf_solve limit (0..={MAX_LEAF_LIMIT})\n  \
         cutoff [off|<ticks>|<R>x]    Show/set CacheTicks cutoff for eval-*/sweep counterfactuals\n  \
         sweep [K]                    Batch counterfactual: rank autopilot, built-in splitters & top-K vars\n  \
         sweep-ops [K]                Broad operator discovery sweep: vars + eq/clause/xor3/def-or/def-xor\n  \
         explain [auto|<rank>|<op>]   Pass-cost & decisive-pass breakdown (compare sweep rank #<N> vs autopilot)\n  \
         apply <rank> [branch_idx]    Commit ranked move #<N> from last sweep/sweep-ops directly\n  \
         autopilot                    Finish current formula with configured v37-u solver and report CacheTicks\n  \
         undo [N|all]                 Pop N frames (default 1, or all back to step 0)\n  \
         mark <name> | goto <name>    Save or restore a named formula snapshot (list with marks)\n  \
         save <path.cnf>              Write current formula to DIMACS file\n  \
         help | quit"
    );
}

pub fn parse_cube_specs(spec: &str) -> Result<Vec<Vec<Lit>>, String> {
    let mut cubes = Vec::new();
    for part in spec.split('|') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut cube = Vec::new();
        for tok in trimmed.split_whitespace() {
            let d: i32 = tok
                .parse()
                .map_err(|_| format!("Invalid literal '{tok}' in cube"))?;
            if d == 0 {
                return Err("Literal cannot be 0".to_string());
            }
            cube.push(lit_from_dimacs(d));
        }
        if !cube.is_empty() {
            cubes.push(cube);
        }
    }
    if cubes.is_empty() {
        return Err("No cubes parsed".to_string());
    }
    Ok(cubes)
}

pub fn run_pilot(initial: Formula, cfg: PilotConfig) {
    let stdin = io::stdin();
    let stdout = io::stdout();
    run_pilot_io(initial, cfg, stdin.lock(), stdout.lock());
}

pub fn run_pilot_io<R: BufRead, W: Write>(
    initial: Formula,
    mut cfg: PilotConfig,
    reader: R,
    mut out: W,
) {
    let mut stack: Vec<PilotFrame> = vec![PilotFrame {
        formula: initial,
        label: cfg.start_label.clone(),
        work: Work::default(),
        depth: cfg.start_depth,
        subtree_flags: cfg.start_flags,
        siblings: Siblings::Empty,
        explored_siblings: Vec::new(),
    }];

    let mut cutoff = match cfg.cutoff_ticks {
        Some(t) => PilotCutoff::Ticks(t),
        None => PilotCutoff::Off,
    };
    let mut baselines: BTreeMap<String, u64> = BTreeMap::new();
    let mut last_sweep: Option<(String, Vec<(String, ExplainMove)>)> = None;

    let mut last_fallbacks = None;
    let mut last_registers:Option<String>=None;
    let mut last_audit: Option<String> = None;
    let mut pending: Option<Arc<Checkpoint>> = None;
    let mut checkpoints = BTreeMap::<String, Arc<Checkpoint>>::new();
    let mut witness: Option<(String, Vec<u8>)> = None;
    let signed_model = |m: &[u8]| -> Vec<i64> {
        (1..m.len()).map(|v| if m[v] == 0 { -(v as i64) } else { v as i64 }).collect()
    };
    let mut macros = program::Macros::new();
    let mut bookmarks: BTreeMap<String, PilotFrame> = BTreeMap::new();

    if !cfg.json_mode {
        let _ = writeln!(out, "Blackboard-SAT Interactive Pilot (type 'help' for commands)");
    }
    write_status(&mut out, stack.last().unwrap(), 0, &cfg);
    if cfg.json_mode {
        let _ = writeln!(out, "{{\"event\":\"ready\",\"step\":0}}");
    }

    'repl: for line_res in reader.lines() {
        let _ = out.flush();
        let Ok(raw) = line_res else {
            break;
        };
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.splitn(2, char::is_whitespace);
        let cmd = parts.next().unwrap().to_ascii_lowercase();
        let rest = parts.next().unwrap_or("").trim();

        // A standalone Solo decision uses exactly the same boundary as a macro.
        let solo_var = cfg.solo && cmd == "eval-var";
        let solo_body = solo_var.then(|| format!("eval-var {rest}"));
        let (cmd, rest) = if let Some(body) = &solo_body {
            (String::from("eval-seq"), body.as_str())
        } else { (cmd, rest) };

        let cmd_start = Instant::now();
        'cmd: {
        let frame = stack.last().unwrap();
        let hash = formula_fingerprint(&frame.formula);
        let state_key = format!("{}:{:?}:{:?}", hash,
            active_in_tree_flags(frame, &cfg, false), active_in_tree_flags(frame, &cfg, true));
        if cfg.solo && ((cmd.starts_with("eval-") && !matches!(cmd.as_str(), "eval-seq" | "eval-all"))
            || matches!(cmd.as_str(), "sweep" | "sweep-ops" | "explain")) {
            emit_error(&mut out, cfg.json_mode, &cmd,
                "Native scoring is disabled in solo mode. Use eval-seq for partial evaluation.");
            break 'cmd;
        }
        let active_baseline_ticks = baselines.get(&state_key).copied();
        if matches!(
            cmd.as_str(),
            "eval-pass"
                | "eval-resolve"
                | "eval-def-xor"
                | "eval-def-and"
                | "eval-def-or"
                | "eval-def-or1"
                | "eval-def-ite"
                | "eval-bva"
                | "eval-add-clause"
                | "eval-del-clause"
                | "eval-res-pair"
                | "eval-hbr"
                | "eval-bridge"
                | "eval-assume"
                | "eval-subst"
                | "eval-xor"
                | "eval-card"
        ) && cutoff.resolve(active_baseline_ticks) == Some(0)
        {
            if cfg.json_mode {
                let event = cmd.replace('-', "_");
                let _ = writeln!(out, r#"{{"event":"{event}","verdict":"CUTOFF","nodes":0,"splits":0,"cache_ticks":0,"move_ticks":0,"downstream_ticks":0,"complete":false,"logical_verdict":"UNKNOWN","wall_ms":0}}"#);
            } else {
                let _ = writeln!(out, "{cmd} -> CUTOFF (0 ticks)");
            }
            break 'cmd;
        }
        match cmd.as_str() {
            "quit" | "exit" | "q" => break 'repl,
            "help" | "?" => {
                if cfg.json_mode {
                    emit_info(
                        &mut out,
                        true,
                        "help",
                        "commands: inspect-learning, registers, diff-policy, trace-policy, compare-policy, compare-normalize, sample-total, sym-break, sym-chain, normalize, int, for (in seq), fallbacks, audit-work, portfolio, sweep-param, set-max-depth, cutoff-selector, cutoff-total, checkpoints, checkpoint-info, drop-checkpoint, save-checkpoint, load-checkpoint, resume-latest, checkpoint, resume, model, verify-model, save-model, solo, macro, macros, repeat, expand-seq, solve-leaf and solve inside eval-seq, split LIT recurse NAME [after HOOK] inside eval-seq, status, cands, inspect, clauses, components, cut-check, pairs, motifs, wave, wave-vars, preview-er, preview-bva, preview-bridge, preview-hbr, probe, pass, fl-local, add-clause, del-clause, res-pair, hbr, bridge, assume, subst, def-or, def-or1, def-and, def-xor, def-ite, bva, resolve, split, branch, eqsplit, xorsplit, card-split, clausesplit, seq, next, ascend, path, siblings, diff, eval-pass, eval-add-clause, eval-del-clause, eval-res-pair, eval-hbr, eval-bridge, eval-assume, eval-subst, eval-def-or, eval-def-or1, eval-def-and, eval-def-xor, eval-def-ite, eval-bva, eval-seq, eval-resolve, eval-split, eval-var, eval-eq, eval-xor3, eval-xor, eval-card, eval-clause, eval-branch, eval-all, profile, set-split, set-fl-reach, set-fl-metric, set-ladder, set-root-leaf, set-leaf-limit, cutoff, sweep, sweep-ops, explain, apply, autopilot, undo, mark, goto, marks, save, help, quit",
                    );
                } else {
                    write_help(&mut out);
                }
            }
            "status" | "s" => {
                write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
            }
            "undo" | "u" => {
                if stack.len() <= 1 {
                    emit_info(&mut out, cfg.json_mode, "undo", "Already at initial state.");
                } else {
                    let pops = if rest.is_empty() {
                        1usize
                    } else if rest.eq_ignore_ascii_case("all") || rest.eq_ignore_ascii_case("root") {
                        stack.len() - 1
                    } else {
                        match rest.parse::<usize>() {
                            Ok(n) if n > 0 => n.min(stack.len() - 1),
                            _ => {
                                emit_error(&mut out, cfg.json_mode, "undo", "Usage: undo [N|all]");
                                break 'cmd;
                            }
                        }
                    };
                    for _ in 0..pops {
                        stack.pop();
                    }
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                }
            }
            "mark" => {
                if rest.is_empty() || rest.contains(char::is_whitespace) {
                    emit_error(&mut out, cfg.json_mode, "mark", "Usage: mark <name>");
                    break 'cmd;
                }
                let top = stack.last().unwrap();
                bookmarks.insert(
                    rest.to_string(),
                    top.clone(),
                );
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"mark\",\"name\":\"{}\",\"step\":{},\"hash\":\"{}\"}}",
                        json_escape(rest),
                        stack.len() - 1,
                        &formula_fingerprint(&top.formula)[..12]
                    );
                } else {
                    let _ = writeln!(out, "Saved bookmark '{rest}' at step {} (hash={})", stack.len() - 1, &formula_fingerprint(&top.formula)[..12]);
                }
            }
            "goto" => {
                if rest.is_empty() {
                    emit_error(&mut out, cfg.json_mode, "goto", "Usage: goto <name>");
                    break 'cmd;
                }
                let Some(mut frame) = bookmarks.get(rest).cloned() else {
                    emit_error(&mut out, cfg.json_mode, "goto", &format!("Unknown bookmark '{rest}'"));
                    break 'cmd;
                };
                frame.label = format!("goto:{rest}({})", frame.label);
                stack.push(frame);
                write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
            }
            "marks" => {
                let names: Vec<String> = bookmarks.keys().cloned().collect();
                if cfg.json_mode {
                    let mut arr = String::from("[");
                    for (i, n) in names.iter().enumerate() {
                        if i > 0 {
                            arr.push(',');
                        }
                        arr.push_str(&format!("\"{}\"", json_escape(n)));
                    }
                    arr.push(']');
                    let _ = writeln!(out, "{{\"event\":\"marks\",\"names\":{}}}", arr);
                } else if names.is_empty() {
                    let _ = writeln!(out, "No saved bookmarks.");
                } else {
                    let _ = writeln!(out, "Bookmarks: {}", names.join(", "));
                }
            }
            "next" => {
                let top = stack.last().unwrap();
                let mut next_siblings = top.siblings.clone();
                if let Some((sib_label, sib_f, work)) = next_siblings.pop() {
                    let d = top.depth;
                    let fl = top.subtree_flags;
                    let mut explored = top.explored_siblings.clone();
                    explored.push(sib_label.clone());
                    stack.push(PilotFrame {
                        formula: sib_f,
                        label: sib_label,
                        work,
                        depth: d,
                        subtree_flags: fl,
                        siblings: next_siblings,
                        explored_siblings: explored,
                    });
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                } else {
                    emit_info(
                        &mut out,
                        cfg.json_mode,
                        "next",
                        "No saved siblings on current frame.",
                    );
                }
            }
            "ascend" => {
                let from_step = stack.len() - 1;
                let anc_idx = (0..from_step).rev().find(|&i| stack[i].siblings.len() > 0);
                let Some(ai) = anc_idx else {
                    emit_info(
                        &mut out,
                        cfg.json_mode,
                        "ascend",
                        "No remaining siblings on any ancestor frame.",
                    );
                    break 'cmd;
                };
                let anc_label = stack[ai].label.clone();
                let d = stack[ai].depth;
                let fl = stack[ai].subtree_flags;
                let mut next_siblings = stack[ai].siblings.clone();
                let mut explored = stack[ai].explored_siblings.clone();
                let Some((sib_label, sib_f, work)) = next_siblings.pop() else {
                    emit_info(
                        &mut out,
                        cfg.json_mode,
                        "ascend",
                        "No remaining non-UNSAT siblings on ancestor frame.",
                    );
                    break 'cmd;
                };
                explored.push(sib_label.clone());
                stack.truncate(ai + 1);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"ascend\",\"from_step\":{},\"ancestor_step\":{},\"ancestor_label\":\"{}\",\"entered\":\"{}\",\"remaining_siblings\":{}}}",
                        from_step,
                        ai,
                        json_escape(&anc_label),
                        json_escape(&sib_label),
                        next_siblings.len()
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "ascend step {from_step} -> ancestor step {ai} ({anc_label}) | entering {sib_label} (remaining={})",
                        next_siblings.len()
                    );
                }
                stack.push(PilotFrame {
                    formula: sib_f,
                    label: sib_label,
                    work,
                    depth: d,
                    subtree_flags: fl,
                    siblings: next_siblings,
                    explored_siblings: explored,
                });
                write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
            }
            "path" => {
                if cfg.json_mode {
                    let mut arr = String::from("[");
                    for (i, fr) in stack.iter().enumerate() {
                        if i > 0 { arr.push(','); }
                        let m = compute_diff_metrics(&fr.formula, cfg.fl_fss_reach, cfg.fl_fss_metric);
                        let h = formula_fingerprint(&fr.formula);
                        let gate = if m.fl_open { "OPEN" } else { "CLOSED" };
                        arr.push_str(&format!(
                            "{{\"step\":{},\"depth\":{},\"label\":\"{}\",\"hash\":\"{}\",\"n\":{},\"m\":{},\"m2\":{},\"fl_gate\":\"{}\",\"cum_ticks\":{},\"siblings\":{}}}",
                            i, fr.depth, json_escape(&fr.label), &h[..12],
                            m.n, m.m, m.m2, gate, fr.work.cache_ticks(), fr.siblings.len()
                        ));
                    }
                    arr.push(']');
                    let _ = writeln!(out, "{{\"event\":\"path\",\"len\":{},\"frames\":{}}}", stack.len(), arr);
                } else {
                    let _ = writeln!(out, "Ancestry path ({} frame{}):", stack.len(), if stack.len() == 1 { "" } else { "s" });
                    for (i, fr) in stack.iter().enumerate() {
                        let m = compute_diff_metrics(&fr.formula, cfg.fl_fss_reach, cfg.fl_fss_metric);
                        let h = formula_fingerprint(&fr.formula);
                        let gate = if m.fl_open { "OPEN" } else { "CLOSED" };
                        let marker = if i + 1 == stack.len() { "->" } else { "  " };
                        let _ = writeln!(
                            out,
                            "  {marker} step {:2} | d={:2} | {:24} | hash={} | n={:4} m={:5} m2={:4} fl={:<6} | ticks={:9} | sib={}",
                            i, fr.depth, fr.label, &h[..12], m.n, m.m, m.m2, gate, fr.work.cache_ticks(), fr.siblings.len()
                        );
                    }
                }
            }
            "siblings" => {
                let top = stack.last().unwrap();
                let rem = top.siblings.peek_labels();
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"siblings\",\"step\":{},\"current\":\"{}\",\"explored\":{},\"remaining\":{}}}",
                        stack.len() - 1,
                        json_escape(&top.label),
                        json_str_slice(&top.explored_siblings),
                        json_str_slice(&rem)
                    );
                } else {
                    let _ = writeln!(out, "Siblings at step {} (current: {}):", stack.len() - 1, top.label);
                    if top.explored_siblings.is_empty() {
                        let _ = writeln!(out, "  explored : (none)");
                    } else {
                        let _ = writeln!(out, "  explored : {}", top.explored_siblings.join(" | "));
                    }
                    if rem.is_empty() {
                        let _ = writeln!(out, "  remaining: (none)");
                    } else {
                        let _ = writeln!(out, "  remaining ({}): {}", rem.len(), rem.join(" | "));
                    }
                }
            }
            "diff" => {
                let (base_name, base_frame): (String, &PilotFrame) = if rest.is_empty() {
                    if stack.len() < 2 {
                        emit_error(&mut out, cfg.json_mode, "diff", "At initial state; specify a bookmark (Usage: diff [bookmark])");
                        break 'cmd;
                    }
                    let prev_idx = stack.len() - 2;
                    (format!("step:{prev_idx}({})", stack[prev_idx].label), &stack[prev_idx])
                } else {
                    let Some(bm) = bookmarks.get(rest) else {
                        emit_error(&mut out, cfg.json_mode, "diff", &format!("Unknown bookmark '{rest}'"));
                        break 'cmd;
                    };
                    (rest.to_string(), bm)
                };
                let cur_frame = stack.last().unwrap();
                let d = compute_formula_diff(
                    &base_frame.formula,
                    &cur_frame.formula,
                    cfg.fl_fss_reach,
                    cfg.fl_fss_metric,
                );
                let bh = formula_fingerprint(&base_frame.formula);
                let ch = formula_fingerprint(&cur_frame.formula);
                let g_base = if d.m_base.fl_open { "OPEN" } else { "CLOSED" };
                let g_cur = if d.m_cur.fl_open { "OPEN" } else { "CLOSED" };
                if cfg.json_mode {
                    let bins_add = d.added_bins.iter().map(|(a, b)| format!("[{a},{b}]")).collect::<Vec<_>>().join(",");
                    let bins_rem = d.removed_bins.iter().map(|(a, b)| format!("[{a},{b}]")).collect::<Vec<_>>().join(",");
                    let eqs = d.new_equivs.iter().map(|(u, v, same)| {
                        format!("{{\"u\":{u},\"v\":{v},\"same_sign\":{same}}}")
                    }).collect::<Vec<_>>().join(",");
                    let sh = d.shortened.iter().map(|(o, n)| {
                        format!("{{\"from\":{},\"to\":{}}}", json_int_slice(o), json_int_slice(n))
                    }).collect::<Vec<_>>().join(",");
                    let xc = d.new_xor3_complete.iter().map(|(a, b, c, r)| {
                        format!("{{\"vars\":[{a},{b},{c}],\"rhs\":{r}}}")
                    }).collect::<Vec<_>>().join(",");
                    let xp = d.new_xor3_partial.iter().map(|(a, b, c, r)| {
                        format!("{{\"vars\":[{a},{b},{c}],\"rhs\":{r}}}")
                    }).collect::<Vec<_>>().join(",");
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"diff\",\"from\":\"{}\",\"from_hash\":\"{}\",\"to_hash\":\"{}\",\"dn\":{},\"dm\":{},\"dm2\":{},\"dm3\":{},\"d_fss_deficit\":{:.2},\"fl_gate_from\":\"{}\",\"fl_gate_to\":\"{}\",\"eliminated_vars\":{},\"new_vars\":{},\"added_bins\":[{}],\"removed_bins\":[{}],\"added_long_count\":{},\"removed_long_count\":{},\"shortened_clauses\":[{}],\"new_equivs\":[{}],\"triangles_from\":{},\"triangles_to\":{},\"diamonds_from\":{},\"diamonds_to\":{},\"new_xor3_complete\":[{}],\"new_xor3_partial\":[{}]}}",
                        json_escape(&base_name),
                        &bh[..12],
                        &ch[..12],
                        d.m_cur.n as isize - d.m_base.n as isize,
                        d.m_cur.m as isize - d.m_base.m as isize,
                        d.m_cur.m2 as isize - d.m_base.m2 as isize,
                        d.m_cur.m3 as isize - d.m_base.m3 as isize,
                        d.m_cur.fss_deficit - d.m_base.fss_deficit,
                        g_base,
                        g_cur,
                        json_usize_slice(&d.eliminated_vars),
                        json_usize_slice(&d.new_vars),
                        bins_add,
                        bins_rem,
                        d.added_long.len(),
                        d.removed_long.len(),
                        sh,
                        eqs,
                        d.tri_base,
                        d.tri_cur,
                        d.dia_base,
                        d.dia_cur,
                        xc,
                        xp
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "diff {} ({}) -> current ({}):",
                        base_name, &bh[..12], &ch[..12]
                    );
                    let _ = writeln!(
                        out,
                        "  metrics   : n {}->{} ({:+}) | m {}->{} ({:+}) | m2 {}->{} ({:+}) | m3 {}->{} ({:+}) | fss_def {:.1}->{:.1} ({:+.1}) | fl {}->{}",
                        d.m_base.n, d.m_cur.n, d.m_cur.n as isize - d.m_base.n as isize,
                        d.m_base.m, d.m_cur.m, d.m_cur.m as isize - d.m_base.m as isize,
                        d.m_base.m2, d.m_cur.m2, d.m_cur.m2 as isize - d.m_base.m2 as isize,
                        d.m_base.m3, d.m_cur.m3, d.m_cur.m3 as isize - d.m_base.m3 as isize,
                        d.m_base.fss_deficit, d.m_cur.fss_deficit, d.m_cur.fss_deficit - d.m_base.fss_deficit,
                        g_base, g_cur
                    );
                    if !d.eliminated_vars.is_empty() || !d.new_vars.is_empty() {
                        let _ = writeln!(
                            out,
                            "  vars      : eliminated={} {:?} | new={} {:?}",
                            d.eliminated_vars.len(),
                            &d.eliminated_vars[..d.eliminated_vars.len().min(12)],
                            d.new_vars.len(),
                            &d.new_vars[..d.new_vars.len().min(12)]
                        );
                    }
                    if !d.added_bins.is_empty() || !d.removed_bins.is_empty() {
                        let add_s: Vec<String> = d.added_bins.iter().take(12).map(|(a, b)| format!("[{a},{b}]")).collect();
                        let rem_s: Vec<String> = d.removed_bins.iter().take(12).map(|(a, b)| format!("[{a},{b}]")).collect();
                        let _ = writeln!(
                            out,
                            "  binaries  : +{} [{}]{} | -{} [{}]{}",
                            d.added_bins.len(),
                            add_s.join(" "),
                            if d.added_bins.len() > 12 { " ..." } else { "" },
                            d.removed_bins.len(),
                            rem_s.join(" "),
                            if d.removed_bins.len() > 12 { " ..." } else { "" }
                        );
                    }
                    if !d.new_equivs.is_empty() {
                        let eq_s: Vec<String> = d.new_equivs.iter().take(12).map(|(u, v, same)| {
                            format!("{u}{}{v}", if *same { "==" } else { "!=" })
                        }).collect();
                        let _ = writeln!(out, "  new equivs: {} ({})", d.new_equivs.len(), eq_s.join(", "));
                    }
                    let _ = writeln!(
                        out,
                        "  long cls  : +{} / -{} | shortened={}",
                        d.added_long.len(),
                        d.removed_long.len(),
                        d.shortened.len()
                    );
                    for (old_c, new_c) in d.shortened.iter().take(8) {
                        let _ = writeln!(out, "    {:?} -> {:?}", old_c, new_c);
                    }
                    let _ = writeln!(
                        out,
                        "  structures: BIG triangles {}->{} | diamonds {}->{} | new XOR3 complete={} partial(3/4)={}",
                        d.tri_base, d.tri_cur, d.dia_base, d.dia_cur,
                        d.new_xor3_complete.len(), d.new_xor3_partial.len()
                    );
                    for &(a, b, c, r) in d.new_xor3_complete.iter().take(6) {
                        let _ = writeln!(out, "    +XOR3(4/4): ({a}^{b}^{c}=={r})");
                    }
                    for &(a, b, c, r) in d.new_xor3_partial.iter().take(6) {
                        let _ = writeln!(out, "    +XOR3(3/4): ({a}^{b}^{c}=={r})");
                    }
                }
            }
            "apply" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.is_empty() || toks.len() > 2 {
                    emit_error(&mut out, cfg.json_mode, "apply", "Usage: apply <rank> [branch_idx]");
                    break 'cmd;
                }
                let Ok(rank) = toks[0].parse::<usize>() else {
                    emit_error(&mut out, cfg.json_mode, "apply", "Usage: apply <rank> [branch_idx]");
                    break 'cmd;
                };
                if rank == 0 {
                    emit_error(&mut out, cfg.json_mode, "apply", "Rank is 1-based (e.g. 'apply 1')");
                    break 'cmd;
                }
                let branch_idx: usize = if let Some(bi) = toks.get(1) {
                    match bi.parse::<usize>() {
                        Ok(v) => v,
                        Err(_) => {
                            emit_error(&mut out, cfg.json_mode, "apply", &format!("Invalid branch index '{bi}'"));
                            break 'cmd;
                        }
                    }
                } else {
                    0
                };
                let Some((ref shash, ref entries)) = last_sweep else {
                    emit_error(&mut out, cfg.json_mode, "apply", "No sweep results yet. Run 'sweep' or 'sweep-ops' first.");
                    break 'cmd;
                };
                if shash != &state_key {
                    emit_error(&mut out, cfg.json_mode, "apply", "Last sweep belongs to a different formula state. Re-run 'sweep' or 'sweep-ops' here.");
                    break 'cmd;
                }
                let Some((mname, mv)) = entries.get(rank - 1).cloned() else {
                    emit_error(&mut out, cfg.json_mode, "apply", &format!("Rank {rank} out of range (last sweep had {} ranked moves)", entries.len()));
                    break 'cmd;
                };
                let prev = stack.last().unwrap().clone();
                let f = &prev.formula;
                match mv {
                    ExplainMove::Autopilot => {
                        emit_error(&mut out, cfg.json_mode, "apply", "Selected rank is autopilot (not a single commit move); use 'split' or 'pass'.");
                        break 'cmd;
                    }
                    ExplainMove::Split(rule) => {
                        let plan = split_cubes(f, rule);
                        if plan.len() == 0 {
                            emit_error(&mut out, cfg.json_mode, "apply", &format!("No split plan for '{}'", rule.name()));
                            break 'cmd;
                        }
                        if branch_idx >= plan.len() {
                            emit_error(&mut out, cfg.json_mode, "apply", &format!("Branch index {branch_idx} out of range 0..{}", plan.len()));
                            break 'cmd;
                        }
                        let mut cubes = plan.enumerate();
                        let cube = cubes.clone().nth(branch_idx).map(|(_, c)| c).unwrap();
                        let mut work = prev.work;
                        work += estimate_split_work(f, rule);
                        let base = work;
                        let Some(cf) = restrict_formula_lits(f, &cube) else {
                            emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                            break 'cmd;
                        };
                        work += transform_work(f, Some(&cf));
                        let lbl = format!("{}:b{branch_idx}{}", rule.name(), format_cube(&cube));
                        let siblings = Siblings::Planned {
                            parent: Arc::new(f.clone()),
                            rule,
                            cubes: { let _ = &mut cubes; cubes },
                            skip: Some(branch_idx),
                            base,
                        };
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                        } else {
                            let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                        }
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: prev.depth + 1,
                            subtree_flags: prev.subtree_flags,
                            work,
                            siblings,
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    ExplainMove::Var(v) => {
                        if branch_idx >= 2 {
                            emit_error(&mut out, cfg.json_mode, "apply", &format!("Branch index {branch_idx} out of range 0..2"));
                            break 'cmd;
                        }
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        let branches = [
                            (format!("var:+{v}"), restrict_formula_lits(f, &[lp])),
                            (format!("var:-{v}"), restrict_formula_lits(f, &[ln])),
                        ];
                        let other_idx = 1 - branch_idx;
                        let Some(cf) = branches[branch_idx].1.clone() else {
                            emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                            break 'cmd;
                        };
                        let mut sibs = Vec::new();
                        if let Some(sf) = branches[other_idx].1.clone() {
                            let mut sw = prev.work;
                            sw += transform_work(f, Some(&sf));
                            sibs.push((branches[other_idx].0.clone(), sf, sw));
                        }
                        let mut work = prev.work;
                        work += transform_work(f, Some(&cf));
                        let lbl = branches[branch_idx].0.clone();
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                        } else {
                            let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                        }
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: prev.depth + 1,
                            subtree_flags: prev.subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    ExplainMove::Eq(v1, v2) => {
                        if branch_idx >= 2 {
                            emit_error(&mut out, cfg.json_mode, "apply", &format!("Branch index {branch_idx} out of range 0..2"));
                            break 'cmd;
                        }
                        let branches = [
                            (format!("eq({v1}=={v2})"), substitute_equiv(f, v1, v2, false)),
                            (format!("eq({v1}!={v2})"), substitute_equiv(f, v1, v2, true)),
                        ];
                        let other_idx = 1 - branch_idx;
                        let Some(cf) = branches[branch_idx].1.clone() else {
                            emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                            break 'cmd;
                        };
                        let mut sibs = Vec::new();
                        if let Some(sf) = branches[other_idx].1.clone() {
                            let mut sw = prev.work;
                            sw += transform_work(f, Some(&sf));
                            sibs.push((branches[other_idx].0.clone(), sf, sw));
                        }
                        let mut work = prev.work;
                        work += transform_work(f, Some(&cf));
                        let lbl = branches[branch_idx].0.clone();
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                        } else {
                            let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                        }
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: prev.depth + 1,
                            subtree_flags: prev.subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    ExplainMove::Xor3(v1, v2, v3) => {
                        if branch_idx >= 2 {
                            emit_error(&mut out, cfg.json_mode, "apply", &format!("Branch index {branch_idx} out of range 0..2"));
                            break 'cmd;
                        }
                        let branches = [
                            (format!("xor3({v1}^{v2}^{v3}==0)"), add_xor3_parity(f, v1, v2, v3, false)),
                            (format!("xor3({v1}^{v2}^{v3}==1)"), add_xor3_parity(f, v1, v2, v3, true)),
                        ];
                        let other_idx = 1 - branch_idx;
                        let Some(cf) = branches[branch_idx].1.clone() else {
                            emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                            break 'cmd;
                        };
                        let mut sibs = Vec::new();
                        if let Some(sf) = branches[other_idx].1.clone() {
                            let mut sw = prev.work;
                            sw += transform_work(f, Some(&sf));
                            sibs.push((branches[other_idx].0.clone(), sf, sw));
                        }
                        let mut work = prev.work;
                        work += transform_work(f, Some(&cf));
                        let lbl = branches[branch_idx].0.clone();
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                        } else {
                            let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                        }
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: prev.depth + 1,
                            subtree_flags: prev.subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    ExplainMove::Clause(lits) => {
                        if branch_idx >= 2 {
                            emit_error(&mut out, cfg.json_mode, "apply", &format!("Branch index {branch_idx} out of range 0..2"));
                            break 'cmd;
                        }
                        let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                        let branches = [
                            (format!("clause{}", format_cube(&lits)), add_clause_to_formula(f, &lits)),
                            (format!("~clause{}", format_cube(&neg)), restrict_formula_lits(f, &neg)),
                        ];
                        let other_idx = 1 - branch_idx;
                        let Some(cf) = branches[branch_idx].1.clone() else {
                            emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                            break 'cmd;
                        };
                        let mut sibs = Vec::new();
                        if let Some(sf) = branches[other_idx].1.clone() {
                            let mut sw = prev.work;
                            sw += transform_work(f, Some(&sf));
                            sibs.push((branches[other_idx].0.clone(), sf, sw));
                        }
                        let mut work = prev.work;
                        work += transform_work(f, Some(&cf));
                        let lbl = branches[branch_idx].0.clone();
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                        } else {
                            let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                        }
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: prev.depth + 1,
                            subtree_flags: prev.subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    ExplainMove::DefOr(l1, l2) | ExplainMove::DefAnd(l1, l2) => {
                        let is_and = matches!(mv, ExplainMove::DefAnd(..));
                        let res = if is_and { define_and(f, l1, l2) } else { define_or(f, l1, l2) };
                        let Some((nf, z, rew)) = res else {
                            emit_error(&mut out, cfg.json_mode, "apply", "Formula already UNSAT or invalid literals");
                            break 'cmd;
                        };
                        let op = if is_and { "def-and" } else { "def-or" };
                        let lbl = format!("{op}:z{z}");
                        let mut work = prev.work;
                        work += transform_work(f, Some(&nf));
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"label\":\"{}\",\"new_var\":{z},\"rewritten\":{rew}}}", json_escape(&mname), json_escape(&lbl));
                        } else {
                            let _ = writeln!(out, "apply #{rank} ({mname}) -> {lbl} (rewrote {rew} clauses)");
                        }
                        stack.push(PilotFrame {
                            formula: nf,
                            label: lbl,
                            depth: prev.depth,
                            subtree_flags: prev.subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    ExplainMove::DefXor(v1, v2) => {
                        let Some((nf, z, comp)) = define_xor2(f, v1, v2) else {
                            emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) -> immediately UNSAT!"));
                            break 'cmd;
                        };
                        let lbl = format!("def-xor:z{z}");
                        let mut work = prev.work;
                        work += transform_work(f, Some(&nf));
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"label\":\"{}\",\"new_var\":{z},\"compressed_pairs\":{comp}}}", json_escape(&mname), json_escape(&lbl));
                        } else {
                            let _ = writeln!(out, "apply #{rank} ({mname}) -> {lbl} (compressed {comp} pairs)");
                        }
                        stack.push(PilotFrame {
                            formula: nf,
                            label: lbl,
                            depth: prev.depth,
                            subtree_flags: prev.subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    ExplainMove::Resolve(v, max_res) => {
                        match resolve_var(f, v, max_res) {
                            Err(e) => emit_error(&mut out, cfg.json_mode, "apply", &e),
                            Ok(None) => emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) -> UNSAT!")),
                            Ok(Some((nf, rem, add))) => {
                                let lbl = format!("resolve:{v}");
                                let mut work = prev.work;
                                work += transform_work(f, Some(&nf));
                                if cfg.json_mode {
                                    let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"label\":\"{}\",\"removed\":{rem},\"added\":{add}}}", json_escape(&mname), json_escape(&lbl));
                                } else {
                                    let _ = writeln!(out, "apply #{rank} ({mname}) -> {lbl} (-{rem}/+{add})");
                                }
                                stack.push(PilotFrame {
                                    formula: nf,
                                    label: lbl,
                                    depth: prev.depth,
                                    subtree_flags: prev.subtree_flags,
                                    work,
                                    siblings: Siblings::Empty,
                                    explored_siblings: Vec::new(),
                                });
                                write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                            }
                        }
                    }
                    ExplainMove::DefOr1(..)
                    | ExplainMove::DefIte(..)
                    | ExplainMove::Bva(..)
                    | ExplainMove::AddClause(..)
                    | ExplainMove::ResPair(..)
                    | ExplainMove::HbrPair(..)
                    | ExplainMove::HbrAll(..)
                    | ExplainMove::Bridge(..)
                    | ExplainMove::DelClause(..)
                    | ExplainMove::Assume(..)
                    | ExplainMove::Subst(..)
                    | ExplainMove::XorK(..)
                    | ExplainMove::Card(..) => {
                        emit_error(&mut out, cfg.json_mode, "apply", "Selected move variant is not produced by sweep; run its command directly.");
                    }
                }
            }

            "save" => {
                if rest.is_empty() {
                    emit_error(&mut out, cfg.json_mode, "save", "Usage: save <path.cnf>");
                } else {
                    let f = &stack.last().unwrap().formula;
                    match std::fs::write(rest, f.to_dimacs()) {
                        Ok(_) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                    out,
                                    "{{\"event\":\"save\",\"path\":\"{}\"}}",
                                    json_escape(rest)
                                );
                            } else {
                                let _ = writeln!(out, "Wrote current formula to {rest}");
                            }
                        }
                        Err(e) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "save",
                                &format!("Error writing {rest}: {e}"),
                            );
                        }
                    }
                }
            }
            "inspect" => {
                let Ok(v) = rest.parse::<usize>() else {
                    emit_error(&mut out, cfg.json_mode, "inspect", "Usage: inspect <var>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v == 0 || v > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "inspect",
                        &format!("Variable {v} out of range 1..={}", f.num_vars),
                    );
                    break 'cmd;
                }
                let mut pos_bins = Vec::new();
                let mut neg_bins = Vec::new();
                let mut pos_bin_cids = Vec::new();
                let mut neg_bin_cids = Vec::new();
                let mut pos_long_cls: Vec<Vec<i32>> = Vec::new();
                let mut neg_long_cls: Vec<Vec<i32>> = Vec::new();
                let mut pos_long_cids: Vec<usize> = Vec::new();
                let mut neg_long_cids: Vec<usize> = Vec::new();
                for cid in 0..f.num_clauses() {
                    let cl = f.clause(cid);
                    for &l in cl {
                        if lit_var(l) == v {
                            if cl.len() == 2 {
                                let other = if cl[0] == l { cl[1] } else { cl[0] };
                                if lit_is_neg(l) {
                                    neg_bins.push(lit_to_dimacs(other));
                                    neg_bin_cids.push(cid);
                                } else {
                                    pos_bins.push(lit_to_dimacs(other));
                                    pos_bin_cids.push(cid);
                                }
                            } else {
                                let dcl: Vec<i32> = cl.iter().map(|&x| lit_to_dimacs(x)).collect();
                                if lit_is_neg(l) {
                                    neg_long_cls.push(dcl);
                                    neg_long_cids.push(cid);
                                } else {
                                    pos_long_cls.push(dcl);
                                    pos_long_cids.push(cid);
                                }
                            }
                            break;
                        }
                    }
                }
                if cfg.json_mode {
                    let fmt_cls = |cls: &[Vec<i32>]| -> String {
                        let mut s = String::from("[");
                        for (i, c) in cls.iter().enumerate() {
                            if i > 0 {
                                s.push(',');
                            }
                            s.push_str(&json_i32s(c));
                        }
                        s.push(']');
                        s
                    };
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"inspect\",\"var\":{},\"pos_bins\":{},\"pos_bin_cids\":{},\"pos_long\":{},\"pos_long_cids\":{},\"pos_clauses\":{},\"neg_bins\":{},\"neg_bin_cids\":{},\"neg_long\":{},\"neg_long_cids\":{},\"neg_clauses\":{}}}",
                        v,
                        json_i32s(&pos_bins),
                        json_usize_slice(&pos_bin_cids),
                        pos_long_cls.len(),
                        json_usize_slice(&pos_long_cids),
                        fmt_cls(&pos_long_cls),
                        json_i32s(&neg_bins),
                        json_usize_slice(&neg_bin_cids),
                        neg_long_cls.len(),
                        json_usize_slice(&neg_long_cids),
                        fmt_cls(&neg_long_cls)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "var {v}: +{v} has {} bins {:?} + {} long | -{v} has {} bins {:?} + {} long",
                        pos_bins.len(),
                        pos_bins,
                        pos_long_cls.len(),
                        neg_bins.len(),
                        neg_bins,
                        neg_long_cls.len()
                    );
                    if !pos_long_cls.is_empty() {
                        let show = pos_long_cls.len().min(16);
                        let items: Vec<String> = (0..show)
                            .map(|i| format!("[{}]{:?}", pos_long_cids[i], pos_long_cls[i]))
                            .collect();
                        let _ = writeln!(out, "  +{v} long ({}/{}): {}", show, pos_long_cls.len(), items.join(" "));
                    }
                    if !neg_long_cls.is_empty() {
                        let show = neg_long_cls.len().min(16);
                        let items: Vec<String> = (0..show)
                            .map(|i| format!("[{}]{:?}", neg_long_cids[i], neg_long_cls[i]))
                            .collect();
                        let _ = writeln!(out, "  -{v} long ({}/{}): {}", show, neg_long_cls.len(), items.join(" "));
                    }
                }
            }
            "cands" => {
                let k: usize = rest.parse().unwrap_or(8).clamp(1, 30);
                let f = &stack.last().unwrap().formula;
                let rules = [
                    SplitRule::SpCube4,
                    SplitRule::SpTau4,
                    SplitRule::UpBig,
                    SplitRule::BigMs,
                ];
                let (vars, deg, bdeg) = top_degree_vars(f, k);
                if cfg.json_mode {
                    let mut props_json = String::from("[");
                    for (i, rule) in rules.iter().enumerate() {
                        if i > 0 {
                            props_json.push(',');
                        }
                        let plan = split_cubes(f, *rule);
                        let count = plan.len();
                        let cubes: Vec<_> = plan.take(64).collect();
                        props_json.push_str(&format!(
                            "{{\"rule\":\"{}\",\"num_branches\":{count},\"cubes\":{}}}",
                            json_escape(rule.name()),
                            json_cubes(&cubes)
                        ));
                    }
                    props_json.push(']');
                    let mut vars_json = String::from("[");
                    for (i, &v) in vars.iter().enumerate() {
                        if i > 0 {
                            vars_json.push(',');
                        }
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        let (sp, fp, _) = run_t0_probe(f, &[lp]);
                        let (sn, fn_, _) = run_t0_probe(f, &[ln]);
                        let fmt_side = |status: &str, opt: Option<&Formula>| -> String {
                            match opt {
                                Some(rf) => {
                                    let (s, _, a2, def, fl_o, _) =
                                        formula_metrics(rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                                    format!(
                                        "{{\"status\":\"OPEN\",\"n\":{},\"m2\":{},\"a2\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                                        s.vars,
                                        s.bins,
                                        a2,
                                        def,
                                        if fl_o { "OPEN" } else { "CLOSED" }
                                    )
                                }
                                None => format!("{{\"status\":\"{}\"}}", json_escape(status)),
                            }
                        };
                        vars_json.push_str(&format!(
                            "{{\"var\":{},\"deg\":{},\"bdeg\":{},\"pos\":{},\"neg\":{}}}",
                            v,
                            deg[v],
                            bdeg[v],
                            fmt_side(&sp, fp.as_ref()),
                            fmt_side(&sn, fn_.as_ref())
                        ));
                    }
                    vars_json.push(']');
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"cands\",\"proposals\":{},\"top_vars\":{}}}",
                        props_json, vars_json
                    );
                } else {
                    let _ = writeln!(out, "Built-in splitter proposals:");
                    for rule in rules {
                        let plan = split_cubes(f, rule);
                        let count = plan.len();
                        let cubes: Vec<_> = plan.take(64).collect();
                        let _ = writeln!(out, "  {:10} ({count} branches) -> {}", rule.name(), format_cubes(&cubes));
                    }
                    let _ = writeln!(out, "Top-{k} degree vars (1-step T0 dry-run preview):");
                    for v in vars {
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        let (sp, fp, _) = run_t0_probe(f, &[lp]);
                        let (sn, fn_, _) = run_t0_probe(f, &[ln]);
                        let p_desc = match fp {
                            Some(ref rf) => {
                                let (sn_p, _, a2_p, def_p, _, _) =
                                    formula_metrics(rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                                format!("n={} m2={} a2={:.3} def={:.1}", sn_p.vars, sn_p.bins, a2_p, def_p)
                            }
                            None => sp,
                        };
                        let n_desc = match fn_ {
                            Some(ref rf) => {
                                let (sn_n, _, a2_n, def_n, _, _) =
                                    formula_metrics(rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                                format!("n={} m2={} a2={:.3} def={:.1}", sn_n.vars, sn_n.bins, a2_n, def_n)
                            }
                            None => sn,
                        };
                        let _ = writeln!(
                            out,
                            "  v={:4} (deg={:2}, bdeg={:2}) | +v: {:32} | -v: {}",
                            v, deg[v], bdeg[v], p_desc, n_desc
                        );
                    }
                }
            }
            "probe" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_assumptions(rest, f) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "probe", &e);
                        break 'cmd;
                    }
                };
                let (sn0, _, a2_0, _, _, _) =
                    formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                let (status, maybe_rf, work) = run_t0_probe(f, &lits);
                let ticks = work.cache_ticks();
                match maybe_rf {
                    Some(rf) => {
                        let (sn1, _, a2_1, def1, fl_open, _) =
                            formula_metrics(&rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                        let dn = sn1.vars as isize - sn0.vars as isize;
                        let dm2 = sn1.bins as isize - sn0.bins as isize;
                        let da2 = a2_1 - a2_0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"probe\",\"lits\":{},\"status\":\"UNDECIDED\",\"n\":{},\"dn\":{},\"m2\":{},\"dm2\":{},\"a2\":{:.4},\"da2\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\",\"ticks\":{}}}",
                                json_lits(&lits),
                                sn1.vars,
                                dn,
                                sn1.bins,
                                dm2,
                                a2_1,
                                da2,
                                def1,
                                if fl_open { "OPEN" } else { "CLOSED" },
                                ticks
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "probe {} -> UNDECIDED: n={} ({:+}) m2={} ({:+}) a2={:.3} ({:+.3}) fss_def={:.1} (fl={}) ticks={}",
                                format_cube(&lits),
                                sn1.vars,
                                dn,
                                sn1.bins,
                                dm2,
                                a2_1,
                                da2,
                                def1,
                                if fl_open { "OPEN" } else { "CLOSED" },
                                ticks
                            );
                        }
                    }
                    None => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"probe\",\"lits\":{},\"status\":\"{}\",\"ticks\":{}}}",
                                json_lits(&lits),
                                json_escape(&status),
                                ticks
                            );
                        } else {
                            let _ = writeln!(out, "probe {} -> {} (ticks={})", format_cube(&lits), status, ticks);
                        }
                    }
                }
            }
            "fl-local" => {
                if rest.is_empty() {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "fl-local",
                        "Usage: fl-local [cands|cone] [hops=0..4] [limit=1..64] <var|lit|@selector> [...]",
                    );
                    break 'cmd;
                }
                let cur_frame = stack.last().unwrap();
                let f = &cur_frame.formula;
                let mut selector_ticks = 0u64;
                let expanded = match resolve_seq_selectors(f, &cfg, "fl-local", rest, &mut selector_ticks) {
                    Ok(s) => s,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "fl-local", &e);
                        break 'cmd;
                    }
                };
                let spec = match parse_fl_local_spec(&expanded, f.num_vars) {
                    Ok(sp) => sp,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "fl-local", &e);
                        break 'cmd;
                    }
                };
                let mut undo = crate::reduce::UndoStack::default();
                let mut model = None;
                let (outcome, fls) = match run_fl_local(f, cur_frame, &cfg, &spec, None, &mut undo, &mut model) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "fl-local", &e);
                        break 'cmd;
                    }
                };
                let mut work = cur_frame.work;
                let (step_work, label, terminal_status, next_formula) = match outcome {
                    SeqStepOutcome::Terminal(st, w, lbl) => (w, lbl, Some(st), None),
                    SeqStepOutcome::Next(nf, w, lbl) => (w, lbl, None, Some(nf)),
                };
                work += step_work;
                let ticks = step_work.cache_ticks();
                let cum = work.cache_ticks();
                if let Some(st) = terminal_status {
                    stack.push(PilotFrame {
                        formula: f.clone(),
                        label,
                        work,
                        depth: cur_frame.depth,
                        subtree_flags: cur_frame.subtree_flags,
                        siblings: Siblings::Empty,
                        explored_siblings: Vec::new(),
                    });
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"fl_local\",\"mode\":\"{}\",\"hops\":{},\"seeds\":{},\"cone_vars\":{},\"cone_clauses\":{},\"cands_selected\":{},\"cands_probed\":{},\"polarities_probed\":{},\"units\":{},\"equivs\":{},\"transient_bins\":{},\"published_bins\":{},\"materialized_bins\":{},\"bins\":{},\"outcome\":\"{}\",\"ticks\":{},\"selector_ticks\":{},\"cum_ticks\":{}}}",
                            fls.mode, fls.hops, fls.seeds, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed, fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, fls.materialized_bins, st, ticks, selector_ticks, cum
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "fl-local {} (hops={}, cone={}v/{}c, selected={}, probed={}, polarities={}) -> {}! (u={}, eq={}, transient={}, published={}, retained={}, ticks={}, sel_ticks={}, cum_ticks={})",
                            fls.mode, fls.hops, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed, st, fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, ticks, selector_ticks, cum
                        );
                    }
                } else if let Some(nf) = next_formula {
                    let (sn0, _, _, _, _, _) = formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                    let (sn1, _, _, _, _, _) = formula_metrics(&nf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                    stack.push(PilotFrame {
                        formula: nf,
                        label,
                        work,
                        depth: cur_frame.depth,
                        subtree_flags: cur_frame.subtree_flags,
                        siblings: Siblings::Empty,
                        explored_siblings: Vec::new(),
                    });
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"fl_local\",\"mode\":\"{}\",\"hops\":{},\"seeds\":{},\"cone_vars\":{},\"cone_clauses\":{},\"cands_selected\":{},\"cands_probed\":{},\"polarities_probed\":{},\"units\":{},\"equivs\":{},\"transient_bins\":{},\"published_bins\":{},\"materialized_bins\":{},\"bins\":{},\"outcome\":\"REDUCED\",\"n\":{},\"dn\":{},\"m\":{},\"dm\":{},\"ticks\":{},\"selector_ticks\":{},\"cum_ticks\":{}}}",
                            fls.mode, fls.hops, fls.seeds, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed, fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, fls.materialized_bins,
                            sn1.vars, sn1.vars as i64 - sn0.vars as i64, sn1.clauses, sn1.clauses as i64 - sn0.clauses as i64,
                            ticks, selector_ticks, cum
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "fl-local {} (hops={}, cone={}v/{}c, selected={}, probed={}, polarities={}) -> REDUCED: n={} ({:+}) m={} ({:+}) | u={} eq={} transient={} published={} retained={} | ticks={} sel_ticks={} cum_ticks={}",
                            fls.mode, fls.hops, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed,
                            sn1.vars, sn1.vars as i64 - sn0.vars as i64, sn1.clauses, sn1.clauses as i64 - sn0.clauses as i64,
                            fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, ticks, selector_ticks, cum
                        );
                    }
                }
            }
            "pass" => {
                if rest.is_empty() {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "pass",
                        "Usage: pass <t0|oneway_fl|fl|fl1|dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full>",
                    );
                    break 'cmd;
                }
                let cur_frame = stack.last().unwrap();
                let f = &cur_frame.formula;
                let (sn0, _, a2_0, _, _, _) =
                    formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
                let rcfg = match make_reduce_cfg(cur_frame, &cfg, rest) {
                    Ok(rc) => rc,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "pass", &e);
                        break 'cmd;
                    }
                };
                let (outcome, rstats) = reduce_with_config(f, &bb, rcfg);
                let mut work = cur_frame.work;
                work += rstats.work;
                let cum = work.cache_ticks();
                let ticks = cum.saturating_sub(cur_frame.work.cache_ticks());
                // Retain the input as an inspectable, undoable terminal checkpoint.
                if !matches!(outcome, ReduceOutcome::Reduced(..)) {
                    let result = if matches!(outcome, ReduceOutcome::Unsat) { "UNSAT" } else { "SAT" };
                    stack.push(PilotFrame {
                        formula: f.clone(), label: format!("pass:{rest}:{result}"), work,
                        depth: cur_frame.depth, subtree_flags: cur_frame.subtree_flags,
                        siblings: Siblings::Empty,
                        explored_siblings: Vec::new(),
                    });
                }
                match outcome {
                    ReduceOutcome::Unsat => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"UNSAT\",\"ticks\":{},\"cum_ticks\":{}}}",
                                json_escape(rest),
                                ticks,
                                cum
                            );
                        } else {
                            let _ = writeln!(out, "pass {rest} -> UNSAT! (ticks={ticks}, cum_ticks={cum})");
                        }
                    }
                    ReduceOutcome::Sat(_) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"SAT\",\"ticks\":{},\"cum_ticks\":{}}}",
                                json_escape(rest),
                                ticks,
                                cum
                            );
                        } else {
                            let _ = writeln!(out, "pass {rest} -> SAT! (ticks={ticks}, cum_ticks={cum})");
                        }
                    }
                    ReduceOutcome::Reduced(rf, _) => {
                        let (sn1, _, a2_1, _, _, _) =
                            formula_metrics(&rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"REDUCED\",\"n_before\":{},\"n_after\":{},\"m2_before\":{},\"m2_after\":{},\"a2_before\":{:.4},\"a2_after\":{:.4},\"ticks\":{},\"cum_ticks\":{}}}",
                                json_escape(rest),
                                sn0.vars,
                                sn1.vars,
                                sn0.bins,
                                sn1.bins,
                                a2_0,
                                a2_1,
                                ticks,
                                cum
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "pass {rest} -> n: {}->{} ({:+}) m2: {}->{} ({:+}) a2: {:.3}->{:.3} | ticks={}",
                                sn0.vars,
                                sn1.vars,
                                sn1.vars as isize - sn0.vars as isize,
                                sn0.bins,
                                sn1.bins,
                                sn1.bins as isize - sn0.bins as isize,
                                a2_0,
                                a2_1,
                                ticks
                            );
                        }
                        let prev = stack.last().unwrap();
                        let next_flags = if rest == "full" && prev.depth == 0 {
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
                            let low_structure = !has_algebra
                                && rf.num_clauses() >= 64
                                && t3_struct_hits * 20 <= rf.num_clauses();
                            SubtreeFlags {
                                has_xor: rstats.final_has_xor,
                                has_amo: rstats.final_has_amo,
                                low_structure,
                            }
                        } else {
                            prev.subtree_flags
                        };
                        let next_depth = prev.depth;
                        stack.push(PilotFrame {
                            formula: rf,
                            label: format!("pass:{rest}"),
                            work,
                            depth: next_depth,
                            subtree_flags: next_flags,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "split" => {
                let mut toks = rest.split_whitespace();
                let Some(rule_str) = toks.next() else {
                    emit_error(&mut out, cfg.json_mode, "split", "Usage: split <rule> [branch_idx]");
                    break 'cmd;
                };
                let idx: usize = match toks.next() {
                    None => 0,
                    Some(s) => match s.parse::<usize>() {
                        Ok(v) => v,
                        Err(_) => {
                            emit_error(&mut out, cfg.json_mode, "split", &format!("Invalid branch index '{s}'"));
                            break 'cmd;
                        }
                    },
                };
                if let Some(extra) = toks.next() {
                    emit_error(&mut out, cfg.json_mode, "split", &format!("Unexpected argument '{extra}'"));
                    break 'cmd;
                }
                let rule = match SplitRule::parse(rule_str) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "split", &format!("Invalid split rule: {e}"));
                        break 'cmd;
                    }
                };
                let f = &stack.last().unwrap().formula;
                let cubes = split_cubes(f, rule);
                if idx >= cubes.len() {
                    emit_error(&mut out, cfg.json_mode, "split",
                        &format!("Branch index {idx} out of range (rule produced {} cubes)", cubes.len()));
                    break 'cmd;
                }
                let cube = cubes.clone().nth(idx).unwrap();
                let Some(cf) = restrict_formula_lits(f, &cube) else {
                    emit_info(&mut out, cfg.json_mode, "split", &format!("Chosen branch {idx} immediately UNSAT!"));
                    break 'cmd;
                };
                let prev = stack.last().unwrap();
                let mut base = prev.work;
                base += estimate_split_work(f, rule);
                let mut work = base;
                work += transform_work(f, Some(&cf));
                let siblings = Siblings::Planned {
                    parent: Arc::new(f.clone()), rule, cubes: cubes.enumerate(), skip: Some(idx), base,
                };
                let lbl = format!("{}:b{idx}{}", rule.name(), format_cube(&cube));
                stack.push(PilotFrame {
                    formula: cf, label: lbl.clone(),
                    depth: prev.depth + 1, subtree_flags: prev.subtree_flags, work, siblings,
                    explored_siblings: vec![lbl],
                });
                write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
            }
            "branch" => {
                let cubes = match parse_cube_specs(rest) {
                    Ok(c) => c,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "branch", &e);
                        break 'cmd;
                    }
                };
                let f = &stack.last().unwrap().formula;
                if let Some(&bad) = cubes
                    .iter()
                    .flatten()
                    .find(|&&l| lit_var(l) == 0 || lit_var(l) > f.num_vars)
                {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "branch",
                        &format!("Literal {} out of range 1..={}", lit_to_dimacs(bad), f.num_vars),
                    );
                    break 'cmd;
                }
                let cov = check_cube_partition_cover(&cubes);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"branch\",\"cover\":\"{}\",\"cubes\":{}}}",
                        json_escape(&format_cover(cov)),
                        json_cubes(&cubes)
                    );
                } else {
                    let _ = writeln!(out, "branch cover={} | cubes={}", format_cover(cov), format_cubes(&cubes));
                }
                let mut sibs = Vec::new();
                let mut chosen: Option<Formula> = None;
                for (bi, cube) in cubes.iter().enumerate() {
                    let restricted = restrict_formula_lits(f, cube);
                    if bi == 0 {
                        chosen = restricted;
                    } else if let Some(sf) = restricted {
                        let mut sib_work = stack.last().unwrap().work;
                        sib_work += transform_work(f, Some(&sf));
                        sibs.push((format!("manual:b{bi}{}", format_cube(cube)), sf, sib_work));
                    }
                }
                sibs.reverse();
                match chosen {
                    None => {
                        emit_info(&mut out, cfg.json_mode, "branch", "Branch 0 immediately UNSAT!");
                    }
                    Some(cf) => {
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&cf));
                        let lbl = format!("manual:b0{}", format_cube(&cubes[0]));
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: stack.last().unwrap().depth + 1,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eqsplit" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "eqsplit", "Usage: eqsplit <v1> <v2>");
                    break 'cmd;
                }
                let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "eqsplit", "Usage: eqsplit <v1> <v2>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eqsplit",
                        &format!("Variables ({v1}, {v2}) out of range 1..={}", f.num_vars),
                    );
                    break 'cmd;
                }
                if v1 == v2 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eqsplit",
                        &format!("eqsplit requires two distinct variables (got {v1} and {v2})"),
                    );
                    break 'cmd;
                }
                let f_eq = substitute_equiv(f, v1, v2, false);
                let f_neq = substitute_equiv(f, v1, v2, true);
                let mut sibs = Vec::new();
                if let Some(sf) = f_neq {
                    let mut sib_work = stack.last().unwrap().work;
                    sib_work += transform_work(f, Some(&sf));
                    sibs.push((format!("eq({v1}!={v2})"), sf, sib_work));
                }
                match f_eq {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "eqsplit",
                            &format!("Branch eq({v1}=={v2}) immediately UNSAT!"),
                        );
                    }
                    Some(cf) => {
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&cf));
                        let lbl = format!("eq({v1}=={v2})");
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: stack.last().unwrap().depth + 1,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "xorsplit" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() < 2 {
                    emit_error(&mut out, cfg.json_mode, "xorsplit", "Usage: xorsplit <v1> <v2> [v3 ...]");
                    break 'cmd;
                }
                let mut vars: Vec<usize> = Vec::with_capacity(toks.len());
                for t in &toks {
                    match t.parse::<usize>() {
                        Ok(v) => vars.push(v),
                        Err(_) => {
                            emit_error(&mut out, cfg.json_mode, "xorsplit", "Usage: xorsplit <v1> <v2> [v3 ...]");
                            break 'cmd;
                        }
                    }
                }
                let f = &stack.last().unwrap().formula;
                let mut seen: BTreeSet<usize> = BTreeSet::new();
                for &v in &vars {
                    if v == 0 || v > f.num_vars {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "xorsplit",
                            &format!("Variable {v} out of range 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    if !seen.insert(v) {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "xorsplit",
                            &format!("xorsplit requires distinct variables (duplicate {v})"),
                        );
                        break 'cmd;
                    }
                }
                let (lbl_even, lbl_odd, f_even, f_odd, aux_count) = if vars.len() == 3 {
                    let (v1, v2, v3) = (vars[0], vars[1], vars[2]);
                    (
                        format!("xor3({v1}^{v2}^{v3}==0)"),
                        format!("xor3({v1}^{v2}^{v3}==1)"),
                        add_xor3_parity(f, v1, v2, v3, false),
                        add_xor3_parity(f, v1, v2, v3, true),
                        0usize,
                    )
                } else {
                    let vstr = vars.iter().map(|v| v.to_string()).collect::<Vec<_>>().join("^");
                    let e = match add_xor_parity(f, &vars, false) {
                        Ok(res) => res,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "xorsplit", &e);
                            break 'cmd;
                        }
                    };
                    let o = match add_xor_parity(f, &vars, true) {
                        Ok(res) => res,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "xorsplit", &e);
                            break 'cmd;
                        }
                    };
                    let ac = e.as_ref().map(|(_, av, _)| av.len()).unwrap_or(0);
                    (
                        format!("xor({vstr}==0)"),
                        format!("xor({vstr}==1)"),
                        e.map(|(nf, _, _)| nf),
                        o.map(|(nf, _, _)| nf),
                        ac,
                    )
                };
                if vars.len() != 3 {
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"xorsplit\",\"vars\":{},\"aux_vars\":{aux_count}}}",
                            json_usize_slice(&vars)
                        );
                    } else {
                        let _ = writeln!(out, "xorsplit k={} ({lbl_even} | {lbl_odd}) aux_vars={aux_count}", vars.len());
                    }
                }
                let mut sibs = Vec::new();
                if let Some(sf) = f_odd {
                    let mut sib_work = stack.last().unwrap().work;
                    sib_work += transform_work(f, Some(&sf));
                    sibs.push((lbl_odd.clone(), sf, sib_work));
                }
                match f_even {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "xorsplit",
                            &format!("Branch {lbl_even} immediately UNSAT!"),
                        );
                    }
                    Some(cf) => {
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&cf));
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl_even.clone(),
                            depth: stack.last().unwrap().depth + 1,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl_even],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "clausesplit" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "clausesplit", &e);
                        break 'cmd;
                    }
                };
                let neg_cube: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                let f_pos = add_clause_to_formula(f, &lits);
                let f_neg = restrict_formula_lits(f, &neg_cube);
                let mut sibs = Vec::new();
                if let Some(sf) = f_neg {
                    let mut sib_work = stack.last().unwrap().work;
                    sib_work += transform_work(f, Some(&sf));
                    sibs.push((format!("clause_neg{}", format_cube(&neg_cube)), sf, sib_work));
                }
                match f_pos {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "clausesplit",
                            &format!("Branch +clause{} immediately UNSAT!", format_cube(&lits)),
                        );
                    }
                    Some(cf) => {
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&cf));
                        let lbl = format!("clause{}", format_cube(&lits));
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl.clone(),
                            depth: stack.last().unwrap().depth + 1,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-split" => {
                let rule = match SplitRule::parse(rest) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-split", &format!("Invalid split rule: {e}"));
                        break 'cmd;
                    }
                };
                let f = &stack.last().unwrap().formula;
                let plan = split_cubes(f, rule);
                let count = plan.len();
                if count == 0 {
                    emit_error(&mut out, cfg.json_mode, "eval-split", "No split plan for this formula");
                    break 'cmd;
                }
                // Bound display only. Every planned branch remains executable.
                let cubes: Vec<_> = plan.clone().take(64).collect();
                let branches = plan.enumerate().map(|(i, c)| {
                    (format!("b{i}"), restrict_formula_lits(f, &c))
                });
                let score = eval_branches(f, branches, estimate_split_work(f, rule),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches);
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let details = score.details();
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_split\",\"rule\":\"{}\",\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3},\"num_branches\":{count},\"cubes\":{},\"branches\":{}}}",
                        json_escape(rule.name()),
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_cubes(&cubes),
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-split {:10} -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms | {count} branches, preview={}",
                        rule.name(), verdict, nodes, splits, ticks, wall, format_cubes(&cubes)
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-var" => {
                let mut selector_ticks = 0;
                let expanded = match resolve_seq_selectors(&frame.formula, &cfg, "eval-var", rest, &mut selector_ticks) {
                    Ok(s) => s,
                    Err(e) => { emit_error(&mut out, cfg.json_mode, "eval-var", &e); break 'cmd; }
                };
                let f = &frame.formula;
                if let Ok(v) = expanded.parse::<usize>() {
                    if v == 0 || v > f.num_vars {
                        emit_error(&mut out, cfg.json_mode, "eval-var",
                            &format!("Variable {v} out of range 1..={}", f.num_vars));
                        break 'cmd;
                    }
                }
                let first = match parse_assumptions(&expanded, f) {
                    Ok(lits) if lits.len() == 1 => lits[0],
                    Ok(_) => { emit_error(&mut out, cfg.json_mode, "eval-var", "Expected one literal"); break 'cmd; }
                    Err(e) => { emit_error(&mut out, cfg.json_mode, "eval-var", &e); break 'cmd; }
                };
                let v = lit_var(first);
                let branches = [first, lit_neg(first)].into_iter().map(|lit| {
                    (format!("[{:+}]", lit_to_dimacs(lit)), restrict_formula_lits(f, &[lit]))
                });
                let score = eval_branches(f, branches, Work::default(),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches);
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let details = score.details();
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_var\",\"var\":{},\"selector_ticks\":{selector_ticks},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3},\"branches\":{}}}",
                        v,
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-var   v={:<8} -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        v, verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-eq" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "eval-eq", "Usage: eval-eq <v1> <v2>");
                    break 'cmd;
                }
                let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "eval-eq", "Usage: eval-eq <v1> <v2>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-eq",
                        &format!("Variables ({v1}, {v2}) out of range 1..={}", f.num_vars),
                    );
                    break 'cmd;
                }
                if v1 == v2 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-eq",
                        &format!("eval-eq requires two distinct variables (got {v1} and {v2})"),
                    );
                    break 'cmd;
                }
                let branches = [true, false].into_iter().map(|first| if first {
                    (format!("({v1}=={v2})"), substitute_equiv(f, v1, v2, false))
                } else {
                    (format!("({v1}!={v2})"), substitute_equiv(f, v1, v2, true))
                });
                let score = eval_branches(f, branches, Work::default(),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches);
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let details = score.details();
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_eq\",\"v1\":{},\"v2\":{},\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"wall_ms\":{:.3},\"branches\":{}}}",
                        v1,
                        v2,
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-eq    ({},{:<4}) -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        v1, v2, verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-xor3" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 3 {
                    emit_error(&mut out, cfg.json_mode, "eval-xor3", "Usage: eval-xor3 <v1> <v2> <v3>");
                    break 'cmd;
                }
                let (Ok(v1), Ok(v2), Ok(v3)) = (
                    toks[0].parse::<usize>(),
                    toks[1].parse::<usize>(),
                    toks[2].parse::<usize>(),
                ) else {
                    emit_error(&mut out, cfg.json_mode, "eval-xor3", "Usage: eval-xor3 <v1> <v2> <v3>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v3 == 0 || v1 > f.num_vars || v2 > f.num_vars || v3 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-xor3",
                        &format!("Variables ({v1}, {v2}, {v3}) out of range 1..={}", f.num_vars),
                    );
                    break 'cmd;
                }
                if v1 == v2 || v1 == v3 || v2 == v3 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-xor3",
                        &format!("eval-xor3 requires three distinct variables (got {v1}, {v2}, {v3})"),
                    );
                    break 'cmd;
                }
                let branches = [true, false].into_iter().map(|first| if first {
                    (format!("({v1}^{v2}^{v3}==0)"), add_xor3_parity(f, v1, v2, v3, false))
                } else {
                    (format!("({v1}^{v2}^{v3}==1)"), add_xor3_parity(f, v1, v2, v3, true))
                });
                let score = eval_branches(f, branches, Work::default(),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches);
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let details = score.details();
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_xor3\",\"v1\":{},\"v2\":{},\"v3\":{},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3},\"branches\":{}}}",
                        v1,
                        v2,
                        v3,
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-xor3  ({},{},{}) -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        v1, v2, v3, verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-clause" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-clause", &e);
                        break 'cmd;
                    }
                };
                let neg_cube: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                let branches = [true, false].into_iter().map(|first| if first {
                    (format!("+clause{}", format_cube(&lits)), add_clause_to_formula(f, &lits))
                } else {
                    (format!("~clause{}", format_cube(&neg_cube)), restrict_formula_lits(f, &neg_cube))
                });
                let score = eval_branches(f, branches, Work::default(),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches);
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let details = score.details();
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_clause\",\"clause\":{},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3},\"branches\":{}}}",
                        json_lits(&lits),
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-clause {} -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        format_cube(&lits), verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-branch" => {
                let cubes = match parse_cube_specs(rest) {
                    Ok(c) => c,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-branch", &e);
                        break 'cmd;
                    }
                };
                let f = &stack.last().unwrap().formula;
                if let Some(&bad) = cubes
                    .iter()
                    .flatten()
                    .find(|&&l| lit_var(l) == 0 || lit_var(l) > f.num_vars)
                {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-branch",
                        &format!("Literal {} out of range 1..={}", lit_to_dimacs(bad), f.num_vars),
                    );
                    break 'cmd;
                }
                let cov = check_cube_partition_cover(&cubes);
                let branches = cubes
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (format!("b{i}{}", format_cube(c)), restrict_formula_lits(f, c)));
                let mut score = eval_branches(f, branches, Work::default(),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches);
                score.partial_cover |= !matches!(cov, CubeCover::Exact | CubeCover::Imperfect { missing: 0, .. });
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let details = score.details();
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_branch\",\"cover\":\"{}\",\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3},\"cubes\":{},\"branches\":{}}}",
                        json_escape(&format_cover(cov)),
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_cubes(&cubes),
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-branch [cover={}] -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms | cubes={}",
                        format_cover(cov), verdict, nodes, splits, ticks, wall, format_cubes(&cubes)
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "sweep" => {
                let k: usize = rest.parse().unwrap_or(6).clamp(1, 20);
                let cur_frame = stack.last().unwrap();
                let f = &cur_frame.formula;
                let lim = match cutoff { PilotCutoff::Ticks(t) => Some(t), _ => None };
                let auto = eval_single_formula(f, make_rfs_cfg(cur_frame, &cfg, false, lim), Work::default());
                let cur_base = if !auto.stopped {
                    let t = auto.ticks();
                    baselines.insert(state_key.clone(), t);
                    Some(t)
                } else {
                    active_baseline_ticks
                };
                let child_cfg = make_rfs_cfg(cur_frame, &cfg, true, cutoff.resolve(cur_base));
                let bprof = effective_profile_label(cur_frame, &cfg, false);
                let cprof = effective_profile_label(cur_frame, &cfg, true);
                let mut rows = vec![(format!("autopilot({})", cfg.split_rule.name()), auto, ExplainMove::Autopilot)];
                for rule in [SplitRule::SpCube4, SplitRule::SpTau4, SplitRule::UpBig, SplitRule::BigMs] {
                    if rule == cfg.split_rule { continue; }
                    let plan = split_cubes(f, rule);
                    if plan.len() == 0 { continue; }
                    let branches = plan.enumerate().map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, &c)));
                    let score = eval_branches(f, branches, estimate_split_work(f, rule), child_cfg.clone(), cfg.eval_all_branches);
                    rows.push((format!("split:{}", rule.name()), score, ExplainMove::Split(rule)));
                }

                let (vars, _, _) = top_degree_vars(f, k);
                for v in vars {
                    let lp = lit_pos(v);
                    let ln = lit_neg(lp);
                    let branches = [true, false].into_iter().map(|first| if first {
                        (format!("+{v}"), restrict_formula_lits(f, &[lp]))
                    } else {
                        (format!("-{v}"), restrict_formula_lits(f, &[ln]))
                    });
                    let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                    rows.push((format!("var:{v}"), score, ExplainMove::Var(v)));
                }

                let ranked_moves = write_sweep(&mut out, "sweep", k, cfg.json_mode, bprof, cprof, rows,
                    cmd_start.elapsed().as_secs_f64() * 1000.0);
                last_sweep = Some((state_key.clone(), ranked_moves));
            }
            "eval-all" => {
                match rest.to_ascii_lowercase().as_str() {
                    "" => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "eval_all",
                            &format!("eval_all_branches={}", cfg.eval_all_branches),
                        );
                    }
                    "on" | "true" | "1" => {
                        cfg.eval_all_branches = true;
                        emit_info(&mut out, cfg.json_mode, "eval_all", "eval_all_branches=true");
                    }
                    "off" | "false" | "0" => {
                        cfg.eval_all_branches = false;
                        emit_info(&mut out, cfg.json_mode, "eval_all", "eval_all_branches=false");
                    }
                    _ => {
                        emit_error(&mut out, cfg.json_mode, "eval-all", "Usage: eval-all [on|off]");
                    }
                }
            }
            "pairs" => {
                let k: usize = rest.parse().unwrap_or(8).clamp(1, 30);
                let f = &stack.last().unwrap().formula;
                let (co_pairs, bridge_pairs) = discover_pairs(f, k);
                if cfg.json_mode {
                    let mut co_json = String::from("[");
                    for (i, p) in co_pairs.iter().enumerate() {
                        if i > 0 {
                            co_json.push(',');
                        }
                        co_json.push_str(&format!(
                            "{{\"v1\":{},\"v2\":{},\"co_clauses\":{},\"weight\":{},\"dom_lits\":[{},{}],\"dom_count\":{}}}",
                            p.v1, p.v2, p.count, p.weight, p.dom_l1, p.dom_l2, p.dom_count
                        ));
                    }
                    co_json.push(']');
                    let mut br_json = String::from("[");
                    for (i, p) in bridge_pairs.iter().enumerate() {
                        if i > 0 {
                            br_json.push(',');
                        }
                        br_json.push_str(&format!(
                            "{{\"v1\":{},\"v2\":{},\"shared_bins\":{}}}",
                            p.v1, p.v2, p.shared_bins
                        ));
                    }
                    br_json.push(']');
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"pairs\",\"k\":{},\"co_occurring\":{},\"binary_bridges\":{}}}",
                        k, co_json, br_json
                    );
                } else {
                    let _ = writeln!(out, "Top-{k} co-occurring pairs in 3..6-clauses (eqsplit / def-or / def-xor targets):");
                    for p in &co_pairs {
                        let _ = writeln!(
                            out,
                            "  ({}, {:4}) co_3cls={:2} | dom_lits=({}, {}) x{}",
                            p.v1, p.v2, p.count, p.dom_l1, p.dom_l2, p.dom_count
                        );
                    }
                    let _ = writeln!(out, "Top-{k} non-adjacent binary-bridge pairs (Zykov eqsplit / clausesplit targets):");
                    if bridge_pairs.is_empty() {
                        let _ = writeln!(out, "  (none)");
                    } else {
                        for p in &bridge_pairs {
                            let _ = writeln!(out, "  ({}, {:4}) shared_bin_neighbors={}", p.v1, p.v2, p.shared_bins);
                        }
                    }
                }
            }
            "motifs" | "xors" => {
                let k: usize = rest.parse().unwrap_or(8).clamp(1, 30);
                let f = &stack.last().unwrap().formula;
                let (partials, triangles, diamonds) = discover_motifs(f, k);
                if cfg.json_mode {
                    let mut px_json = String::from("[");
                    for (i, p) in partials.iter().enumerate() {
                        if i > 0 {
                            px_json.push(',');
                        }
                        let mut m_json = String::from("[");
                        for (j, cl) in p.missing.iter().enumerate() {
                            if j > 0 {
                                m_json.push(',');
                            }
                            m_json.push_str(&format!("[{},{},{}]", cl[0], cl[1], cl[2]));
                        }
                        m_json.push(']');
                        px_json.push_str(&format!(
                            "{{\"vars\":[{},{},{}],\"rhs\":{},\"present\":{},\"missing\":{}}}",
                            p.v1, p.v2, p.v3, p.rhs, p.present, m_json
                        ));
                    }
                    px_json.push(']');
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"motifs\",\"k\":{},\"big_triangles\":{},\"big_diamonds\":{},\"partial_xor3\":{}}}",
                        k, triangles, diamonds, px_json
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "BIG motifs: triangles={} diamonds={} | Top-{k} partial XOR3 blocks:",
                        triangles, diamonds
                    );
                    if partials.is_empty() {
                        let _ = writeln!(out, "  (no 2/4 or 3/4 partial XOR3 triples)");
                    } else {
                        for p in &partials {
                            let _ = writeln!(
                                out,
                                "  ({},{},{}) rhs={} [{}/4 present] missing={:?}",
                                p.v1, p.v2, p.v3, p.rhs, p.present, p.missing
                            );
                        }
                    }
                }
            }
            "wave" if rest.starts_with("--balanced") || rest.starts_with("-b") => {
                let k: usize = rest
                    .split_whitespace()
                    .nth(1)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(10)
                    .clamp(1, 30);
                let f = &stack.last().unwrap().formula;
                let entries = discover_wave_vars(f, k, cfg.fl_fss_reach, cfg.fl_fss_metric, DiscoveryLimit::default(), &mut Work::default());
                if cfg.json_mode {
                    let mut arr = String::from("[");
                    for (i, e) in entries.iter().enumerate() {
                        if i > 0 { arr.push(','); }
                        arr.push_str(&format!(
                            "{{\"var\":{},\"pos_status\":\"{}\",\"neg_status\":\"{}\",\"pos_fl_gate\":\"{}\",\"neg_fl_gate\":\"{}\",\"pos_deficit\":{:.2},\"neg_deficit\":{:.2},\"worst_deficit\":{:.2},\"d_worst_deficit\":{:.2},\"both_open\":{},\"ticks\":{}}}",
                            e.var, json_escape(&e.pos_status), json_escape(&e.neg_status),
                            if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.pos_def, e.neg_def, e.worst_def, e.d_worst_def, e.both_open, e.ticks
                        ));
                    }
                    arr.push(']');
                    let _ = writeln!(out, "{{\"event\":\"wave_vars\",\"k\":{},\"vars\":{}}}", k, arr);
                } else {
                    let _ = writeln!(out, "Top-{k} balanced cliff-crossing variables (ranked by both_open, worst_deficit):");
                    for e in &entries {
                        let _ = writeln!(
                            out,
                            "  var={:4} -> +def={:6.1} ({}, fl={}) | -def={:6.1} ({}, fl={}) | worst={:6.1} ({:+6.1}) both_open={}",
                            e.var, e.pos_def, e.pos_status, if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            e.neg_def, e.neg_status, if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.worst_def, e.d_worst_def, e.both_open
                        );
                    }
                }
            }
            "wave-vars" => {
                let k: usize = rest.parse().unwrap_or(10).clamp(1, 30);
                let f = &stack.last().unwrap().formula;
                let entries = discover_wave_vars(f, k, cfg.fl_fss_reach, cfg.fl_fss_metric, DiscoveryLimit::default(), &mut Work::default());
                if cfg.json_mode {
                    let mut arr = String::from("[");
                    for (i, e) in entries.iter().enumerate() {
                        if i > 0 { arr.push(','); }
                        arr.push_str(&format!(
                            "{{\"var\":{},\"pos_status\":\"{}\",\"neg_status\":\"{}\",\"pos_fl_gate\":\"{}\",\"neg_fl_gate\":\"{}\",\"pos_deficit\":{:.2},\"neg_deficit\":{:.2},\"worst_deficit\":{:.2},\"d_worst_deficit\":{:.2},\"both_open\":{},\"ticks\":{}}}",
                            e.var, json_escape(&e.pos_status), json_escape(&e.neg_status),
                            if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.pos_def, e.neg_def, e.worst_def, e.d_worst_def, e.both_open, e.ticks
                        ));
                    }
                    arr.push(']');
                    let _ = writeln!(out, "{{\"event\":\"wave_vars\",\"k\":{},\"vars\":{}}}", k, arr);
                } else {
                    let _ = writeln!(out, "Top-{k} balanced cliff-crossing variables (ranked by both_open, worst_deficit):");
                    for e in &entries {
                        let _ = writeln!(
                            out,
                            "  var={:4} -> +def={:6.1} ({}, fl={}) | -def={:6.1} ({}, fl={}) | worst={:6.1} ({:+6.1}) both_open={}",
                            e.var, e.pos_def, e.pos_status, if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            e.neg_def, e.neg_status, if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.worst_def, e.d_worst_def, e.both_open
                        );
                    }
                }
            }
            "preview-er" => {
                let k: usize = rest.parse().unwrap_or(6).clamp(1, 20);
                let f = &stack.last().unwrap().formula;
                let entries = discover_er_previews(f, k, cfg.fl_fss_reach, cfg.fl_fss_metric);
                if cfg.json_mode {
                    let mut arr = String::from("[");
                    for (i, e) in entries.iter().enumerate() {
                        if i > 0 { arr.push(','); }
                        arr.push_str(&format!(
                            "{{\"op\":\"{}\",\"args\":\"{}\",\"rewritten_clauses\":{},\"dn\":{},\"dm2\":{},\"fss_deficit\":{:.2},\"d_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                            json_escape(&e.op), json_escape(&e.args), e.rewritten, e.dn, e.dm2, e.new_deficit, e.d_deficit, if e.fl_open { "OPEN" } else { "CLOSED" }
                        ));
                    }
                    arr.push(']');
                    let _ = writeln!(out, "{{\"event\":\"preview_er\",\"k\":{},\"candidates\":{}}}", k, arr);
                } else {
                    let _ = writeln!(out, "Dry-run ER preview (top-{k} pairs, ranked by fss_deficit drop):");
                    for e in &entries {
                        let _ = writeln!(
                            out,
                            "  {:7} {:10} -> rewritten={:3} dn={:+2} dm2={:+3} def={:6.1} ({:+6.1}) fl={}",
                            e.op, e.args, e.rewritten, e.dn, e.dm2, e.new_deficit, e.d_deficit, if e.fl_open { "OPEN" } else { "CLOSED" }
                        );
                    }
                }
            }
            "preview-bva" => {
                let k = rest.parse::<usize>().unwrap_or(6).clamp(1, 32);
                let f = &stack.last().unwrap().formula;
                let entries = discover_bva_previews(f, k, cfg.fl_fss_reach, cfg.fl_fss_metric, DiscoveryLimit::default(), &mut Work::default());
                if cfg.json_mode {
                    let items: Vec<String> = entries
                        .iter()
                        .map(|e| {
                            format!(
                                "{{\"lits\":{},\"matched_clauses\":{},\"rem_count\":{},\"net_clause_delta\":{},\"dn\":{},\"dm2\":{},\"fss_deficit\":{:.2},\"d_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                                json_lits(&e.lits),
                                e.matched_clauses,
                                e.rem_count,
                                e.net_clause_delta,
                                e.dn,
                                e.dm2,
                                e.new_deficit,
                                e.d_deficit,
                                if e.fl_open { "OPEN" } else { "CLOSED" }
                            )
                        })
                        .collect();
                    let _ = writeln!(out, "{{\"event\":\"preview_bva\",\"k\":{k},\"candidates\":[{}]}}", items.join(","));
                } else if entries.is_empty() {
                    let _ = writeln!(out, "preview-bva: no complete bicliques (q >= 2) found in 2..6-clauses.");
                } else {
                    let _ = writeln!(out, "Top-{} one-sided BVA bicliques:", entries.len());
                    for e in &entries {
                        let lstr: Vec<String> = e.lits.iter().map(|&l| lit_to_dimacs(l).to_string()).collect();
                        let _ = writeln!(
                            out,
                            "  bva {:14} -> matched={:3} (q={:2}) d_cl={:+3} dn={:+2} dm2={:+3} def={:6.1} ({:+6.1}) fl={}",
                            lstr.join(" "),
                            e.matched_clauses,
                            e.rem_count,
                            e.net_clause_delta,
                            e.dn,
                            e.dm2,
                            e.new_deficit,
                            e.d_deficit,
                            if e.fl_open { "OPEN" } else { "CLOSED" }
                        );
                    }
                }
            }
            "preview-bridge" | "preview-hbr" => {
                let k = rest.parse::<usize>().unwrap_or(6).clamp(1, 32);
                let f = &stack.last().unwrap().formula;
                let entries = discover_bridges(f, k);
                let event = if cmd == "preview-hbr" { "preview_hbr" } else { "preview_bridge" };
                if cfg.json_mode {
                    let items: Vec<String> = entries
                        .iter()
                        .map(|e| {
                            format!(
                                "{{\"lits\":[{},{}],\"c_pos\":{},\"c_neg\":{},\"mode\":\"{}\",\"hbr_pairs\":{},\"factor_bins\":{},\"d_m2_eff\":{:.3}}}",
                                lit_to_dimacs(e.l1),
                                lit_to_dimacs(e.l2),
                                e.c_pos,
                                e.c_neg,
                                if e.use_factorize { "factorize" } else { "hbr" },
                                e.hbr_pairs,
                                e.factor_bins,
                                e.d_m2_eff
                            )
                        })
                        .collect();
                    let _ = writeln!(out, "{{\"event\":\"{event}\",\"k\":{k},\"candidates\":[{}]}}", items.join(","));
                } else if entries.is_empty() {
                    let _ = writeln!(out, "{cmd}: no bipolar bridges (c_+ >= 1 && c_- >= 1) found.");
                } else {
                    let _ = writeln!(out, "Top-{} bipolar bridges (ranked by Delta m2_eff):", entries.len());
                    for e in &entries {
                        let mode = if e.use_factorize { "factorize" } else { "hbr" };
                        let _ = writeln!(
                            out,
                            "  ({:4},{:4}) c+={:2} c-={:2} mode={:9} hbr={:3} fac={:2} d_m2_eff={:+.3}",
                            lit_to_dimacs(e.l1),
                            lit_to_dimacs(e.l2),
                            e.c_pos,
                            e.c_neg,
                            mode,
                            e.hbr_pairs,
                            e.factor_bins,
                            e.d_m2_eff
                        );
                    }
                }
            }
            "clauses" => {
                let f = &stack.last().unwrap().formula;
                let mut filter_lit: Option<Lit> = None;
                let mut filter_var: Option<usize> = None;
                let mut filter_len: Option<usize> = None;
                let mut limit: usize = 32;
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let mut idx = 0usize;
                while idx < toks.len() {
                    match toks[idx] {
                        "--len" => {
                            idx += 1;
                            if let Some(Ok(l)) = toks.get(idx).map(|s| s.parse::<usize>()) {
                                filter_len = Some(l);
                            } else {
                                emit_error(&mut out, cfg.json_mode, "clauses", "Usage: clauses [var|lit|--len L|--limit K]");
                                break 'cmd;
                            }
                        }
                        "--limit" => {
                            idx += 1;
                            if let Some(Ok(l)) = toks.get(idx).map(|s| s.parse::<usize>()) {
                                limit = l.clamp(1, 2000);
                            } else {
                                emit_error(&mut out, cfg.json_mode, "clauses", "Usage: clauses [var|lit|--len L|--limit K]");
                                break 'cmd;
                            }
                        }
                        tok => {
                            if let Ok(d) = tok.parse::<i32>() {
                                if d == 0 {
                                    emit_error(&mut out, cfg.json_mode, "clauses", "Variable/literal filter cannot be 0");
                                    break 'cmd;
                                }
                                if tok.starts_with('-') || tok.starts_with('+') {
                                    filter_lit = Some(lit_from_dimacs(d));
                                } else {
                                    filter_var = Some(d.unsigned_abs() as usize);
                                }
                            } else {
                                emit_error(&mut out, cfg.json_mode, "clauses", "Usage: clauses [var|lit|--len L|--limit K]");
                                break 'cmd;
                            }
                        }
                    }
                    idx += 1;
                }
                let mut rows: Vec<(usize, Vec<i32>)> = Vec::new();
                let mut total_matched = 0usize;
                for cid in 0..f.num_clauses() {
                    let cl = f.clause(cid);
                    if let Some(fl) = filter_len {
                        if cl.len() != fl { continue; }
                    }
                    if let Some(lit) = filter_lit {
                        if !cl.contains(&lit) { continue; }
                    }
                    if let Some(v) = filter_var {
                        if !cl.iter().any(|&l| lit_var(l) == v) { continue; }
                    }
                    total_matched += 1;
                    if rows.len() < limit {
                        rows.push((cid, cl.iter().map(|&l| lit_to_dimacs(l)).collect()));
                    }
                }
                if cfg.json_mode {
                    let items: Vec<String> = rows
                        .iter()
                        .map(|(cid, lits)| format!("{{\"cid\":{cid},\"lits\":{}}}", json_i32s(lits)))
                        .collect();
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"clauses\",\"total\":{total_matched},\"shown\":{},\"clauses\":[{}]}}",
                        rows.len(),
                        items.join(",")
                    );
                } else {
                    let _ = writeln!(out, "clauses (showing {}/{total_matched}):", rows.len());
                    for (cid, lits) in &rows {
                        let _ = writeln!(out, "  [{cid:4}] {:?}", lits);
                    }
                }
            }
            "components" => {
                let f = &stack.last().unwrap().formula;
                let rep = analyze_components(f);
                if cfg.json_mode {
                    let _ = writeln!(out, "{{\"event\":\"components\",\"graph\":{}}}", format_components_json(&rep));
                } else {
                    let _ = writeln!(out, "{}", format_components_text(&rep));
                }
            }
            "cut-check" => {
                let f = &stack.last().unwrap().formula;
                let trimmed = rest.trim();
                let (use_t0, arg_str) = if let Some(after) = trimmed.strip_prefix("--t0") {
                    if after.is_empty() || after.starts_with(char::is_whitespace) {
                        (true, after.trim())
                    } else {
                        (false, trimmed)
                    }
                } else {
                    (false, trimmed)
                };
                if use_t0 {
                    let lits = match parse_lits_in_range(arg_str, f.num_vars) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "cut-check", &e);
                            break 'cmd;
                        }
                    };
                    let before = analyze_components(f);
                    let (status, maybe_rf, work) = run_t0_probe(f, &lits);
                let ticks = work.cache_ticks();
                    match maybe_rf {
                        None => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                    out,
                                    "{{\"event\":\"cut_check\",\"mode\":\"t0\",\"lits\":{},\"status\":\"{}\",\"before_components\":{},\"after_components\":0,\"splits_graph\":true,\"ticks\":{ticks}}}",
                                    json_lits(&lits), json_escape(&status), before.num_components
                                );
                            } else {
                                let _ = writeln!(out, "cut-check --t0 {} -> {status} (ticks={ticks})", format_cube(&lits));
                            }
                        }
                        Some(rf) => {
                            let after = analyze_components(&rf);
                            let splits = after.num_components > before.num_components;
                            let sizes: Vec<usize> = after.components.iter().map(|c| c.vars).collect();
                            if cfg.json_mode {
                                let _ = writeln!(
                                    out,
                                    "{{\"event\":\"cut_check\",\"mode\":\"t0\",\"lits\":{},\"status\":\"UNDECIDED\",\"before_components\":{},\"after_components\":{},\"splits_graph\":{splits},\"largest_var_frac_before\":{:.4},\"largest_var_frac_after\":{:.4},\"component_sizes\":{},\"ticks\":{ticks}}}",
                                    json_lits(&lits), before.num_components, after.num_components,
                                    before.largest_var_frac, after.largest_var_frac, json_usize_slice(&sizes)
                                );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "cut-check --t0 {} -> components {}->{} (splits={splits}) | largest_frac {:.3}->{:.3} | sizes={:?} | ticks={ticks}",
                                    format_cube(&lits), before.num_components, after.num_components,
                                    before.largest_var_frac, after.largest_var_frac, sizes
                                );
                            }
                        }
                    }
                } else {
                    let lits = match parse_lits_in_range(arg_str, f.num_vars) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "cut-check", &e);
                            break 'cmd;
                        }
                    };
                    let cut_vars: Vec<usize> = lits.iter().map(|&l| lit_var(l)).collect();
                    let (before, after) = analyze_structural_cut(f, &cut_vars);
                    let splits = after.num_components > before.num_components;
                    let sizes: Vec<usize> = after.components.iter().map(|c| c.vars).collect();
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"cut_check\",\"mode\":\"structural\",\"cut_vars\":{},\"before_components\":{},\"after_components\":{},\"splits_graph\":{splits},\"largest_var_frac_before\":{:.4},\"largest_var_frac_after\":{:.4},\"component_sizes\":{}}}",
                            json_usize_slice(&cut_vars), before.num_components, after.num_components,
                            before.largest_var_frac, after.largest_var_frac, json_usize_slice(&sizes)
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "cut-check {:?} -> components {}->{} (splits={splits}) | largest_frac {:.3}->{:.3} | sizes={:?}",
                            cut_vars, before.num_components, after.num_components,
                            before.largest_var_frac, after.largest_var_frac, sizes
                        );
                    }
                }
            }
            "set-split" => {
                if !rest.is_empty() {
                    match SplitRule::parse(rest) {
                        Ok(r) => {
                            if r != cfg.split_rule {
                                cfg.split_rule = r;
                                baselines.clear();
                                last_sweep = None;
                            }
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "set-split", &e);
                            break 'cmd;
                        }
                    }
                }
                if cfg.json_mode {
                    let _ = writeln!(out, "{{\"event\":\"set_split\",\"split\":\"{}\"}}", json_escape(cfg.split_rule.name()));
                } else {
                    let _ = writeln!(out, "split_rule={}", cfg.split_rule.name());
                }
            }
            "set-fl-reach" => {
                if !rest.is_empty() {
                    let low = rest.to_ascii_lowercase();
                    let new_reach = if low == "off" || low == "none" {
                        None
                    } else if low == "default" {
                        Some(DEFAULT_FL_FSS_REACH)
                    } else {
                        match rest.parse::<f64>() {
                            Ok(v) if v.is_finite() && v >= 0.0 => Some(v),
                            _ => {
                                emit_error(&mut out, cfg.json_mode, "set-fl-reach", "Usage: set-fl-reach [R>=0 | off | default]");
                                break 'cmd;
                            }
                        }
                    };
                    if new_reach != cfg.fl_fss_reach {
                        cfg.fl_fss_reach = new_reach;
                        baselines.clear();
                        last_sweep = None;
                    }
                }
                let (_, _, _, cur_def, fl_open, _) =
                    formula_metrics(&stack.last().unwrap().formula, cfg.fl_fss_reach, cfg.fl_fss_metric);
                if cfg.json_mode {
                    let r_json = match cfg.fl_fss_reach {
                        Some(v) => format!("{:.2}", v),
                        None => "null".to_string(),
                    };
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"set_fl_reach\",\"fl_reach\":{r_json},\"fl_metric\":\"{}\",\"fss_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                        cfg.fl_fss_metric.as_str(),
                        cur_def,
                        if fl_open { "OPEN" } else { "CLOSED" }
                    );
                } else {
                    let r_str = match cfg.fl_fss_reach {
                        Some(v) => format!("{:.2}", v),
                        None => "off".to_string(),
                    };
                    let _ = writeln!(
                        out,
                        "fl_reach={r_str} metric={} (current fss_deficit={:.2}, fl={})",
                        cfg.fl_fss_metric.as_str(),
                        cur_def,
                        if fl_open { "OPEN" } else { "CLOSED" }
                    );
                }
            }
            "set-fl-metric" => {
                if !rest.is_empty() {
                    match FlFssMetric::parse(rest) {
                        Ok(fm) => {
                            if fm != cfg.fl_fss_metric {
                                cfg.fl_fss_metric = fm;
                                baselines.clear();
                                last_sweep = None;
                            }
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "set-fl-metric", &e);
                            break 'cmd;
                        }
                    }
                }
                let f = &stack.last().unwrap().formula;
                let (snap, _, _, raw_def, _, m2_eff) =
                    formula_metrics(f, cfg.fl_fss_reach, FlFssMetric::Raw);
                let eff_def = FL_FSS_CRITICAL_ALPHA2 * (snap.vars as f64) - m2_eff;
                let fl_open = fl_passes_fss_gate_with_metric(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"set_fl_metric\",\"fl_metric\":\"{}\",\"m2\":{},\"m2_eff\":{:.2},\"fss_deficit\":{:.2},\"eff_fss_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                        cfg.fl_fss_metric.as_str(),
                        snap.bins,
                        m2_eff,
                        raw_def,
                        eff_def,
                        if fl_open { "OPEN" } else { "CLOSED" }
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "fl_metric={} | m2={} m2_eff={:.2} | raw_def={:.2} eff_def={:.2} | fl={}",
                        cfg.fl_fss_metric.as_str(),
                        snap.bins,
                        m2_eff,
                        raw_def,
                        eff_def,
                        if fl_open { "OPEN" } else { "CLOSED" }
                    );
                }
            }
            "set-ladder" => {
                if !rest.is_empty() {
                    match LadderSpec::parse(rest) {
                        Ok(spec) => {
                            let new_ladder = if spec == LadderSpec::default_ladder() {
                                None
                            } else {
                                Some(spec)
                            };
                            if new_ladder != cfg.ladder {
                                cfg.ladder = new_ladder;
                                baselines.clear();
                                last_sweep = None;
                            }
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "set-ladder", &e);
                            break 'cmd;
                        }
                    }
                }
                let spec_str = cfg
                    .ladder
                    .as_ref()
                    .map(|l| l.to_spec_string())
                    .unwrap_or_else(|| "default".to_string());
                if cfg.json_mode {
                    let _ = writeln!(out, "{{\"event\":\"set_ladder\",\"ladder\":\"{}\"}}", json_escape(&spec_str));
                } else {
                    let _ = writeln!(out, "ladder={spec_str}");
                }
            }
            "set-root-leaf" => {
                match rest {
                    "on" | "off" => {
                        cfg.root_leaf = rest == "on";
                        baselines.clear();
                        last_sweep = None;
                    }
                    "" => {}
                    _ => { emit_error(&mut out, cfg.json_mode, &cmd, "Expected on or off"); break 'cmd; }
                }
                emit_info(&mut out, cfg.json_mode, "set_root_leaf", &format!("root_leaf={}", cfg.root_leaf));
            }
            "set-leaf-limit" => {
                if !rest.is_empty() {
                    match rest.parse::<usize>() {
                        Ok(n) if n <= MAX_LEAF_LIMIT => {
                            if n != cfg.leaf_limit {
                                cfg.leaf_limit = n;
                                baselines.clear();
                                last_sweep = None;
                            }
                        }
                        _ => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "set-leaf-limit",
                                &format!("Usage: set-leaf-limit [0..={MAX_LEAF_LIMIT}]"),
                            );
                            break 'cmd;
                        }
                    }
                }
                if cfg.json_mode {
                    let _ = writeln!(out, "{{\"event\":\"set_leaf_limit\",\"leaf_limit\":{}}}", cfg.leaf_limit);
                } else {
                    let _ = writeln!(out, "leaf_limit={}", cfg.leaf_limit);
                }
            }
            "def-or1" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "def-or1", "Usage: def-or1 <l1> <l2> (two distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "def-or1", &e);
                        break 'cmd;
                    }
                };
                match define_or_onesided(f, lits[0], lits[1]) {
                    None => emit_error(&mut out, cfg.json_mode, "def-or1", "Formula already UNSAT or invalid literals"),
                    Some((nf, z, rew)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"def_or1\",\"lits\":{},\"new_var\":{},\"rewritten\":{}}}",
                                json_lits(&lits), z, rew
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "def-or1 z={z} => ({} \\/ {}) [one-sided] | rewrote {rew} clauses",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1])
                            );
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("def-or1:z{z}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-def-or1" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "eval-def-or1", "Usage: eval-def-or1 <l1> <l2> (two distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-def-or1", &e);
                        break 'cmd;
                    }
                };
                match define_or_onesided(f, lits[0], lits[1]) {
                    None => emit_error(&mut out, cfg.json_mode, "eval-def-or1", "Formula already UNSAT or invalid literals"),
                    Some((nf, z, rew)) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_or1\",\"lits\":{},\"new_var\":{},\"rewritten\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), z, rew
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-def-or1 ({},{}) z={z} (rew={rew}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1])
                            );
                        }
                    }
                }
            }
            "bva" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() >= 2 => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "bva", "Usage: bva <l1> <l2> [l3 ...] (at least 2 distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "bva", &e);
                        break 'cmd;
                    }
                };
                match define_bva(f, &lits) {
                    None => emit_error(&mut out, cfg.json_mode, "bva", "No complete biclique matched (or duplicate variables / UNSAT)"),
                    Some((nf, z, matched, q)) => {
                        let added = lits.len() + q;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"bva\",\"lits\":{},\"new_var\":{},\"matched_clauses\":{},\"rem_count\":{},\"added_clauses\":{}}}",
                                json_lits(&lits), z, matched, q, added
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "bva z={z} on {} | replaced {matched} clauses with {added} (q={q} remainders)",
                                format_cube(&lits)
                            );
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("bva:z{z}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-bva" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() >= 2 => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "eval-bva", "Usage: eval-bva <l1> <l2> [l3 ...] (at least 2 distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-bva", &e);
                        break 'cmd;
                    }
                };
                match define_bva(f, &lits) {
                    None => emit_error(&mut out, cfg.json_mode, "eval-bva", "No complete biclique matched (or duplicate variables / UNSAT)"),
                    Some((nf, z, matched, q)) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_bva\",\"lits\":{},\"new_var\":{},\"matched_clauses\":{},\"rem_count\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), z, matched, q
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-bva [{}] z={z} ({matched}->{}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                                format_cube(&lits), lits.len() + q
                            );
                        }
                    }
                }
            }
            "def-ite" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 3
                        && lit_var(v[0]) != lit_var(v[1])
                        && lit_var(v[0]) != lit_var(v[2])
                        && lit_var(v[1]) != lit_var(v[2]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "def-ite", "Usage: def-ite <c> <t> <e> (three distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "def-ite", &e);
                        break 'cmd;
                    }
                };
                match define_ite(f, lits[0], lits[1], lits[2]) {
                    None => emit_info(&mut out, cfg.json_mode, "def_ite", "def-ite -> immediately UNSAT!"),
                    Some((nf, z, pairs)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"def_ite\",\"lits\":{},\"new_var\":{},\"compressed_pairs\":{}}}",
                                json_lits(&lits), z, pairs
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "def-ite z={z} <-> ITE({}, {}, {}) | compressed {pairs} pairs",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1]), lit_to_dimacs(lits[2])
                            );
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("def-ite:z{z}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-def-ite" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 3
                        && lit_var(v[0]) != lit_var(v[1])
                        && lit_var(v[0]) != lit_var(v[2])
                        && lit_var(v[1]) != lit_var(v[2]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "eval-def-ite", "Usage: eval-def-ite <c> <t> <e> (three distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-def-ite", &e);
                        break 'cmd;
                    }
                };
                match define_ite(f, lits[0], lits[1], lits[2]) {
                    None => {
                        let ow = transform_work(f, None);
                        let tk = ow.cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_ite\",\"lits\":{},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{tk},\"move_ticks\":{tk},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                        } else {
                            let _ = writeln!(out, "eval-def-ite ({},{},{}) -> UNSAT (immediate) | CacheTicks={tk:11} Wall={wall:.1}ms", lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1]), lit_to_dimacs(lits[2]));
                        }
                    }
                    Some((nf, z, pairs)) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_ite\",\"lits\":{},\"new_var\":{},\"compressed_pairs\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), z, pairs
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-def-ite ({},{},{}) z={z} (pairs={pairs}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1]), lit_to_dimacs(lits[2])
                            );
                        }
                    }
                }
            }
            "add-clause" => {
                let f = &stack.last().unwrap().formula;
                let (req_rup, lit_str) = parse_rup_flag(rest);
                let lits = match parse_lits_in_range(lit_str, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "add-clause", &e);
                        break 'cmd;
                    }
                };
                match add_lemma_clause(f, &lits, req_rup) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "add-clause", &e),
                    Ok((None, rup)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_ticks\":{},\"outcome\":\"UNSAT\"}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.ticks
                            );
                        } else {
                            let _ = writeln!(out, "add-clause {} [proof={}] -> immediately UNSAT!", format_cube(&lits), rup.status.as_str());
                        }
                    }
                    Ok((Some(nf), rup)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_ticks\":{}}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.ticks
                            );
                        } else {
                            let _ = writeln!(out, "add-clause {} | proof={} ({}, rup_ticks={})", format_cube(&lits), rup.status.as_str(), rup.probe_status, rup.ticks);
                        }
                        let mut work = stack.last().unwrap().work;
                        work += rup.move_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("add-clause:{}", rup.status.as_str()),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-add-clause" => {
                let f = &stack.last().unwrap().formula;
                let (req_rup, lit_str) = parse_rup_flag(rest);
                let lits = match parse_lits_in_range(lit_str, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-add-clause", &e);
                        break 'cmd;
                    }
                };
                match add_lemma_clause(f, &lits, req_rup) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "eval-add-clause", &e),
                    Ok((None, rup)) => {
                        let ow = rup.move_work(f, None);
                        let tk = ow.cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_ticks\":{},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{tk},\"move_ticks\":{tk},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.ticks
                            );
                        } else {
                            let _ = writeln!(out, "eval-add-clause {} [proof={}] -> UNSAT(imm) | CacheTicks={tk}", format_cube(&lits), rup.status.as_str());
                        }
                    }
                    Ok((Some(nf), rup)) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            rup.move_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_ticks\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.ticks
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-add-clause {} [proof={}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                                format_cube(&lits), rup.status.as_str()
                            );
                        }
                    }
                }
            }
            "res-pair" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "res-pair", "Usage: res-pair <cid1> <cid2>");
                    break 'cmd;
                }
                let (Ok(c1), Ok(c2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "res-pair", "Usage: res-pair <cid1> <cid2>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                match resolve_clause_pair(f, c1, c2) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "res-pair", &e),
                    Ok(None) => emit_info(&mut out, cfg.json_mode, "res_pair", &format!("res-pair ({c1},{c2}) -> immediately UNSAT!")),
                    Ok(Some((nf, pv, res_cl, already))) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"res_pair\",\"cid1\":{c1},\"cid2\":{c2},\"pivot_var\":{pv},\"resolvent\":{},\"already_present\":{already}}}",
                                json_lits(&res_cl)
                            );
                        } else {
                            let _ = writeln!(out, "res-pair ({c1},{c2}) pivot={pv} -> {} (already={already})", format_cube(&res_cl));
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("res-pair:{c1},{c2}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-res-pair" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "eval-res-pair", "Usage: eval-res-pair <cid1> <cid2>");
                    break 'cmd;
                }
                let (Ok(c1), Ok(c2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "eval-res-pair", "Usage: eval-res-pair <cid1> <cid2>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                match resolve_clause_pair(f, c1, c2) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "eval-res-pair", &e),
                    Ok(None) => {
                        let tk = transform_work(f, None).cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_res_pair\",\"cid1\":{c1},\"cid2\":{c2},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{tk},\"move_ticks\":{tk},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}"
                            );
                        } else {
                            let _ = writeln!(out, "eval-res-pair ({c1},{c2}) -> UNSAT(imm) | CacheTicks={tk}");
                        }
                    }
                    Ok(Some((nf, pv, res_cl, already))) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_res_pair\",\"cid1\":{c1},\"cid2\":{c2},\"pivot_var\":{pv},\"resolvent\":{},\"already_present\":{already},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&res_cl)
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-res-pair ({c1},{c2}) pivot={pv} -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms"
                            );
                        }
                    }
                }
            }
            "hbr" => {
                let f = &stack.last().unwrap().formula;
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let res = if toks.is_empty() || toks[0].eq_ignore_ascii_case("all") {
                    let limit = toks.get(1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(256);
                    Ok(apply_hbr_all(f, limit))
                } else {
                    match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() == 2 => apply_hbr_pair(f, v[0], v[1]),
                        Ok(_) => Err("Usage: hbr [<l1> <l2> | all [limit]]".to_string()),
                        Err(e) => Err(e),
                    }
                };
                match res {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "hbr", &e),
                    Ok(None) => emit_info(&mut out, cfg.json_mode, "hbr", "hbr -> immediately UNSAT!"),
                    Ok(Some((nf, ab, au))) => {
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"hbr\",\"added_bins\":{ab},\"added_units\":{au}}}");
                        } else {
                            let _ = writeln!(out, "hbr | added {ab} binaries, {au} units");
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("hbr:+{ab}b+{au}u"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-hbr" => {
                let f = &stack.last().unwrap().formula;
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let res = if toks.is_empty() || toks[0].eq_ignore_ascii_case("all") {
                    let limit = toks.get(1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(256);
                    Ok(apply_hbr_all(f, limit))
                } else {
                    match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() == 2 => apply_hbr_pair(f, v[0], v[1]),
                        Ok(_) => Err("Usage: eval-hbr [<l1> <l2> | all [limit]]".to_string()),
                        Err(e) => Err(e),
                    }
                };
                match res {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "eval-hbr", &e),
                    Ok(None) => {
                        let tk = transform_work(f, None).cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"eval_hbr\",\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{tk},\"move_ticks\":{tk},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}");
                        } else {
                            let _ = writeln!(out, "eval-hbr -> UNSAT(imm) | CacheTicks={tk}");
                        }
                    }
                    Ok(Some((nf, ab, au))) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_hbr\",\"added_bins\":{ab},\"added_units\":{au},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}"
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-hbr (+{ab}b,+{au}u) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms"
                            );
                        }
                    }
                }
            }
            "bridge" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "bridge", "Usage: bridge <l1> <l2> (two distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "bridge", &e);
                        break 'cmd;
                    }
                };
                match apply_bridge(f, lits[0], lits[1]) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "bridge", &e),
                    Ok(None) => emit_info(&mut out, cfg.json_mode, "bridge", "bridge -> immediately UNSAT!"),
                    Ok(Some(BridgeResult::Hbr { formula: nf, added_bins, added_units, c_pos, c_neg })) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"bridge\",\"lits\":{},\"mode\":\"hbr\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"added_bins\":{added_bins},\"added_units\":{added_units}}}",
                                json_lits(&lits)
                            );
                        } else {
                            let _ = writeln!(out, "bridge {} [hbr c+={c_pos} c-={c_neg}] | +{added_bins}b +{added_units}u", format_cube(&lits));
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: "bridge:hbr".to_string(),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                    Ok(Some(BridgeResult::Factorized { formula: nf, z, rewritten, c_pos, c_neg })) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"bridge\",\"lits\":{},\"mode\":\"factorize\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"new_var\":{z},\"rewritten\":{rewritten}}}",
                                json_lits(&lits)
                            );
                        } else {
                            let _ = writeln!(out, "bridge {} [factorize z={z} c+={c_pos} c-={c_neg}] | rewrote {rewritten} clauses", format_cube(&lits));
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("bridge:z{z}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-bridge" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, "eval-bridge", "Usage: eval-bridge <l1> <l2> (two distinct vars)");
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-bridge", &e);
                        break 'cmd;
                    }
                };
                match apply_bridge(f, lits[0], lits[1]) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "eval-bridge", &e),
                    Ok(None) => {
                        let tk = transform_work(f, None).cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"eval_bridge\",\"lits\":{},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{tk},\"move_ticks\":{tk},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}", json_lits(&lits));
                        } else {
                            let _ = writeln!(out, "eval-bridge {} -> UNSAT(imm) | CacheTicks={tk}", format_cube(&lits));
                        }
                    }
                    Ok(Some(br)) => {
                        let (nf, extra_json, mode_lbl) = match br {
                            BridgeResult::Hbr { formula, added_bins, added_units, c_pos, c_neg } => (
                                formula,
                                format!("\"mode\":\"hbr\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"added_bins\":{added_bins},\"added_units\":{added_units}"),
                                "hbr",
                            ),
                            BridgeResult::Factorized { formula, z, rewritten, c_pos, c_neg } => (
                                formula,
                                format!("\"mode\":\"factorize\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"new_var\":{z},\"rewritten\":{rewritten}"),
                                "factorize",
                            ),
                        };
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_bridge\",\"lits\":{},{extra_json},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-bridge {} [{mode_lbl}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                                format_cube(&lits)
                            );
                        }
                    }
                }
            }
            "del-clause" => {
                let f = &stack.last().unwrap().formula;
                let (req_rup, cid_str) = parse_rup_flag(rest);
                let Ok(cid) = cid_str.parse::<usize>() else {
                    emit_error(&mut out, cfg.json_mode, "del-clause", "Usage: del-clause [--rup] <cid>");
                    break 'cmd;
                };
                match delete_clause(f, cid, req_rup) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "del-clause", &e),
                    Ok((nf, removed, rup)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"del_clause\",\"cid\":{cid},\"removed\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_ticks\":{}}}",
                                json_lits(&removed), rup.status.as_str(), json_escape(&rup.probe_status), rup.ticks
                            );
                        } else {
                            let _ = writeln!(out, "del-clause [{cid}] {} | proof={} ({})", format_cube(&removed), rup.status.as_str(), rup.probe_status);
                        }
                        let mut work = stack.last().unwrap().work;
                        work += rup.move_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("del-clause:{cid}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-del-clause" => {
                let f = &stack.last().unwrap().formula;
                let (req_rup, cid_str) = parse_rup_flag(rest);
                let Ok(cid) = cid_str.parse::<usize>() else {
                    emit_error(&mut out, cfg.json_mode, "eval-del-clause", "Usage: eval-del-clause [--rup] <cid>");
                    break 'cmd;
                };
                match delete_clause(f, cid, req_rup) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "eval-del-clause", &e),
                    Ok((nf, removed, rup)) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            rup.move_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_del_clause\",\"cid\":{cid},\"removed\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_ticks\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&removed), rup.status.as_str(), json_escape(&rup.probe_status), rup.ticks
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-del-clause [{cid}] [proof={}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                                rup.status.as_str()
                            );
                        }
                    }
                }
            }
            "assume" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_assumptions(rest, f) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "assume", &e);
                        break 'cmd;
                    }
                };
                let autarky = is_autarky(f, &lits);
                match restrict_formula_lits(f, &lits) {
                    None => emit_info(&mut out, cfg.json_mode, "assume", &format!("assume {} -> immediately UNSAT!", format_cube(&lits))),
                    Some(nf) => {
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"assume\",\"lits\":{},\"autarky\":{autarky}}}", json_lits(&lits));
                        } else {
                            let _ = writeln!(out, "assume {} | autarky={autarky}", format_cube(&lits));
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("assume{}", format_cube(&lits)),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-assume" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_assumptions(rest, f) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-assume", &e);
                        break 'cmd;
                    }
                };
                let autarky = is_autarky(f, &lits);
                match restrict_formula_lits(f, &lits) {
                    None => {
                        let tk = transform_work(f, None).cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_assume\",\"lits\":{},\"autarky\":{autarky},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{tk},\"move_ticks\":{tk},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                        } else {
                            let _ = writeln!(out, "eval-assume {} -> UNSAT(imm) | CacheTicks={tk}", format_cube(&lits));
                        }
                    }
                    Some(nf) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_assume\",\"lits\":{},\"autarky\":{autarky},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-assume {} (autarky={autarky}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                                format_cube(&lits)
                            );
                        }
                    }
                }
            }
            "subst" => {
                let f = &stack.last().unwrap().formula;
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "subst", "Usage: subst <var> <lit>");
                    break 'cmd;
                }
                let (Ok(v), Ok(dlit)) = (toks[0].parse::<usize>(), toks[1].parse::<i32>()) else {
                    emit_error(&mut out, cfg.json_mode, "subst", "Usage: subst <var> <lit>");
                    break 'cmd;
                };
                if dlit == 0 {
                    emit_error(&mut out, cfg.json_mode, "subst", "Literal cannot be 0");
                    break 'cmd;
                }
                let lit = lit_from_dimacs(dlit);
                if v == 0 || v > f.num_vars || lit_var(lit) == 0 || lit_var(lit) > f.num_vars || v == lit_var(lit) {
                    emit_error(&mut out, cfg.json_mode, "subst", &format!("Requires distinct valid vars in 1..={}", f.num_vars));
                    break 'cmd;
                }
                match substitute_equiv(f, lit_var(lit), v, lit_is_neg(lit)) {
                    None => emit_info(&mut out, cfg.json_mode, "subst", &format!("subst {v}:={dlit} -> immediately UNSAT!")),
                    Some(nf) => {
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"subst\",\"var\":{v},\"lit\":{dlit}}}");
                        } else {
                            let _ = writeln!(out, "subst x_{v} := {dlit}");
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("subst:{v}:={dlit}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-subst" => {
                let f = &stack.last().unwrap().formula;
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "eval-subst", "Usage: eval-subst <var> <lit>");
                    break 'cmd;
                }
                let (Ok(v), Ok(dlit)) = (toks[0].parse::<usize>(), toks[1].parse::<i32>()) else {
                    emit_error(&mut out, cfg.json_mode, "eval-subst", "Usage: eval-subst <var> <lit>");
                    break 'cmd;
                };
                if dlit == 0 {
                    emit_error(&mut out, cfg.json_mode, "eval-subst", "Literal cannot be 0");
                    break 'cmd;
                }
                let lit = lit_from_dimacs(dlit);
                if v == 0 || v > f.num_vars || lit_var(lit) == 0 || lit_var(lit) > f.num_vars || v == lit_var(lit) {
                    emit_error(&mut out, cfg.json_mode, "eval-subst", &format!("Requires distinct valid vars in 1..={}", f.num_vars));
                    break 'cmd;
                }
                match substitute_equiv(f, lit_var(lit), v, lit_is_neg(lit)) {
                    None => {
                        let tk = transform_work(f, None).cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(out, "{{\"event\":\"eval_subst\",\"var\":{v},\"lit\":{dlit},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{tk},\"move_ticks\":{tk},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}");
                        } else {
                            let _ = writeln!(out, "eval-subst {v}:={dlit} -> UNSAT(imm) | CacheTicks={tk}");
                        }
                    }
                    Some(nf) => {
                        let score = eval_single_formula(
                            &nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)),
                        );
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_subst\",\"var\":{v},\"lit\":{dlit},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3}}}"
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-subst x_{v}:={dlit} -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms"
                            );
                        }
                    }
                }
            }
            "eval-xor" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() < 2 {
                    emit_error(&mut out, cfg.json_mode, "eval-xor", "Usage: eval-xor <v1> <v2> [v3 ...]");
                    break 'cmd;
                }
                let mut vars: Vec<usize> = Vec::with_capacity(toks.len());
                for t in &toks {
                    match t.parse::<usize>() {
                        Ok(v) => vars.push(v),
                        Err(_) => {
                            emit_error(&mut out, cfg.json_mode, "eval-xor", "Usage: eval-xor <v1> <v2> [v3 ...]");
                            break 'cmd;
                        }
                    }
                }
                let f = &stack.last().unwrap().formula;
                let even_res = match add_xor_parity(f, &vars, false) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-xor", &e);
                        break 'cmd;
                    }
                };
                let odd_res = match add_xor_parity(f, &vars, true) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-xor", &e);
                        break 'cmd;
                    }
                };
                let aux_count = even_res.as_ref().map(|(_, av, _)| av.len()).unwrap_or(0);
                let vstr = vars.iter().map(|v| v.to_string()).collect::<Vec<_>>().join("^");
                let branches = [
                    (format!("({vstr}==0)"), even_res.map(|(nf, _, _)| nf)),
                    (format!("({vstr}==1)"), odd_res.map(|(nf, _, _)| nf)),
                ];
                let score = eval_branches(
                    f,
                    branches,
                    Work::default(),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches,
                );
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let details = score.details();
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_xor\",\"vars\":{},\"aux_vars\":{aux_count},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3},\"branches\":{}}}",
                        json_usize_slice(&vars),
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-xor ({vstr}) aux={aux_count} -> {verdict} | prof={bprof} child={cprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms"
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "card-split" => {
                let f = &stack.last().unwrap().formula;
                let (lits, bound) = match parse_card_spec(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "card-split", &e);
                        break 'cmd;
                    }
                };
                let le_res = match add_at_most_k(f, &lits, bound) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "card-split", &e);
                        break 'cmd;
                    }
                };
                let ge_res = match add_at_least_k(f, &lits, bound + 1) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "card-split", &e);
                        break 'cmd;
                    }
                };
                let lbl_le = format!("card<={bound}{}", format_cube(&lits));
                let lbl_ge = format!("card>={}{}", bound + 1, format_cube(&lits));
                let mut sibs = Vec::new();
                if let Some((sf, _, _)) = ge_res {
                    let mut sib_work = stack.last().unwrap().work;
                    sib_work += transform_work(f, Some(&sf));
                    sibs.push((lbl_ge.clone(), sf, sib_work));
                }
                match le_res {
                    None => emit_info(&mut out, cfg.json_mode, "card_split", &format!("Branch {lbl_le} immediately UNSAT!")),
                    Some((cf, aux, _)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"card_split\",\"lits\":{},\"bound\":{bound},\"aux_vars\":{}}}",
                                json_lits(&lits), aux.len()
                            );
                        } else {
                            let _ = writeln!(out, "card-split ({lbl_le} | {lbl_ge}) aux_vars={}", aux.len());
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&cf));
                        stack.push(PilotFrame {
                            formula: cf,
                            label: lbl_le.clone(),
                            depth: stack.last().unwrap().depth + 1,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Ready(sibs),
                            explored_siblings: vec![lbl_le],
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-card" => {
                let f = &stack.last().unwrap().formula;
                let (lits, bound) = match parse_card_spec(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-card", &e);
                        break 'cmd;
                    }
                };
                let le_res = match add_at_most_k(f, &lits, bound) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-card", &e);
                        break 'cmd;
                    }
                };
                let ge_res = match add_at_least_k(f, &lits, bound + 1) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-card", &e);
                        break 'cmd;
                    }
                };
                let lbl_le = format!("card<={bound}");
                let lbl_ge = format!("card>={}", bound + 1);
                let branches = [
                    (lbl_le, le_res.map(|(nf, _, _)| nf)),
                    (lbl_ge, ge_res.map(|(nf, _, _)| nf)),
                ];
                let score = eval_branches(
                    f,
                    branches,
                    Work::default(),
                    make_rfs_cfg(stack.last().unwrap(), &cfg, true, cutoff.resolve(active_baseline_ticks)),
                    cfg.eval_all_branches,
                );
                let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let details = score.details();
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                let per = score.branches;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_card\",\"lits\":{},\"bound\":{bound},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"cache_ticks\":{ticks},{details},\"wall_ms\":{wall:.3},\"branches\":{}}}",
                        json_lits(&lits),
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-card {} <= {bound} -> {verdict} | prof={bprof} child={cprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                        format_cube(&lits)
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "sample-total" => {
                match rest {
                    "" => (),
                    "off" => cfg.flight.sample=None,
                    _ => match rest.parse::<u64>() {
                        Ok(n) if n>0 => cfg.flight.sample=Some(n),
                        _ => {emit_error(&mut out,cfg.json_mode,&cmd,"Expected sample-total POSITIVE_TICKS or off");break 'cmd;}
                    }
                }
                let msg=cfg.flight.sample.map_or_else(||"off".to_string(),|v|v.to_string());
                emit_info(&mut out,cfg.json_mode,"sample_total",&msg);
            }
            "registers" => match &last_registers{
                Some(row)=>{let _=writeln!(out,"{row}");}
                None=>emit_error(&mut out,cfg.json_mode,&cmd,"Run eval-seq or resume first")
            },
            "diff-policy" => {
                match trace::diff(frame,&cfg,&macros,rest,cutoff.resolve(active_baseline_ticks)){
                    Ok(report)=>{let _=writeln!(out,"{report}");}
                    Err(e)=>emit_error(&mut out,cfg.json_mode,&cmd,&e)
                }
            }
            "inspect-learning" => {
                match trace::inspect(frame,&cfg,&macros,rest,cutoff.resolve(active_baseline_ticks)){
                    Ok(report)=>{let _=writeln!(out,"{report}");}
                    Err(e)=>emit_error(&mut out,cfg.json_mode,&cmd,&e)
                }
            }
            "trace-policy" => {
                match trace::run(frame,&cfg,&macros,rest,cutoff.resolve(active_baseline_ticks)){
                    Ok(report)=>{let _=writeln!(out,"{report}");}
                    Err(e)=>emit_error(&mut out,cfg.json_mode,&cmd,&e)
                }
            }
            "compare-policy" => {
                match flight::compare_policy(frame,&cfg,&macros,rest,cutoff.resolve(active_baseline_ticks)){
                    Ok(report)=>{let _=writeln!(out,"{report}");}
                    Err(e)=>emit_error(&mut out,cfg.json_mode,&cmd,&e)
                }
            }
            "compare-normalize" => {
                match program::compare(frame,&cfg,rest){
                    Ok(report)=>{let _=writeln!(out,"{report}");}
                    Err(e)=>emit_error(&mut out,cfg.json_mode,&cmd,&e)
                }
            }
            "fallbacks" => match &last_fallbacks {
                Some(report) => { let _ = writeln!(out,"{report}"); }
                None => emit_error(&mut out,cfg.json_mode,&cmd,"Run eval-seq or resume first"),
            },
            "audit-work" => {
                match &last_audit {
                    Some(report) => { let _ = writeln!(out,"{report}"); }
                    None => emit_error(&mut out,cfg.json_mode,&cmd,"Run eval-seq or resume first"),
                }
            }
            "portfolio" => {
                pending = None;
                witness = None;
                match flight::portfolio(&mut out,frame,&cfg,&macros,cutoff.resolve(active_baseline_ticks),rest,&mut checkpoints) {
                    Ok(model)=>witness=model.map(|m|(hash.clone(),m)),
                    Err(e)=>emit_error(&mut out,cfg.json_mode,&cmd,&e),
                }
            }
            "sweep-param" => {
                if let Err(e) = params::sweep(&mut out,frame,&cfg,&macros,cutoff.resolve(active_baseline_ticks),rest) {
                    emit_error(&mut out,cfg.json_mode,&cmd,&e);
                }
            }
            "set-max-depth" | "cutoff-selector" | "cutoff-total" => {
                let value = if cmd == "set-max-depth" {
                    if !rest.is_empty() {
                        let Some(n) = rest.parse::<usize>().ok().filter(|n|(1..=4096).contains(n)) else {
                            emit_error(&mut out,cfg.json_mode,&cmd,"Expected depth 1..4096"); break 'cmd;
                        };
                        cfg.flight.max_depth = n;
                    }
                    cfg.flight.max_depth.to_string()
                } else {
                    let slot = if cmd == "cutoff-total" { &mut cfg.flight.total } else { &mut cfg.flight.selector };
                    if rest == "off" { *slot = None; }
                    else if !rest.is_empty() {
                        let Ok(n) = rest.parse() else { emit_error(&mut out,cfg.json_mode,&cmd,"Expected ticks or off"); break 'cmd; };
                        *slot = Some(n);
                    }
                    slot.map_or("off".into(),|v|v.to_string())
                };
                emit_info(&mut out,cfg.json_mode,&cmd.replace('-',"_"),&value);
            }
            "macro" => match program::define(&mut macros, rest) {
                Ok(msg) => emit_info(&mut out, cfg.json_mode, "macro", &msg),
                Err(e) => emit_error(&mut out, cfg.json_mode, "macro", &e),
            },
            "macros" => {
                let defs: Vec<_> = macros.iter().map(|(n,b)| format!("{n} = {b}")).collect();
                if cfg.json_mode {
                    let _ = writeln!(out, r#"{{"event":"macros","definitions":{}}}"#, json_str_slice(&defs));
                } else {
                    let _ = writeln!(out, "{}", defs.join("\n"));
                }
            }
            "model" | "verify-model" | "save-model" => {
                let Some((_, m)) = witness.as_ref().filter(|(key, _)| key == &hash) else {
                    emit_error(&mut out, cfg.json_mode, &cmd, "No verified model for this formula");
                    break 'cmd;
                };
                if !frame.formula.verify_model(m) {
                    emit_error(&mut out, cfg.json_mode, &cmd, "Invalid model");
                    break 'cmd;
                }
                let lits = signed_model(m);
                let line = format!("v {} 0", lits.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
                match cmd.as_str() {
                    "save-model" => match std::fs::write(rest, format!("{line}\n")) {
                        Ok(()) => emit_info(&mut out, cfg.json_mode, "save_model", rest),
                        Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e.to_string()),
                    },
                    "verify-model" => emit_info(&mut out, cfg.json_mode, "verify_model", "verified"),
                    _ if cfg.json_mode => { let _ = writeln!(out, r#"{{"event":"model","model":{lits:?},"verified":true}}"#); }
                    _ => { let _ = writeln!(out, "{line}"); }
                }
            }
            "checkpoints" => {
                let names: Vec<_> = checkpoints.keys().cloned().collect();
                if cfg.json_mode {
                    let _ = writeln!(out,r#"{{"event":"checkpoints","names":{},"pending":{}}}"#,json_str_slice(&names),pending.is_some());
                } else { let _ = writeln!(out,"{} (pending={})",names.join(", "),pending.is_some()); }
            }
            "checkpoint-info" | "drop-checkpoint" | "save-checkpoint" | "load-checkpoint" => {
                let (name,path)=rest.split_once(char::is_whitespace).unwrap_or((rest,""));
                let action = match cmd.as_str() {
                    "load-checkpoint" => Checkpoint::load(path.trim(),frame,cfg.json_mode).map(|cp| {
                        checkpoints.insert(name.into(),Arc::new(cp)); name.to_owned()
                    }),
                    "save-checkpoint" => checkpoints.get(name).ok_or("Unknown checkpoint".to_string())
                        .and_then(|cp| cp.save(path.trim()).map(|_| name.to_owned())),
                    "drop-checkpoint" if path.is_empty() => checkpoints.remove(name).map(|_|name.to_owned()).ok_or("Unknown checkpoint".into()),
                    "checkpoint-info" if path.is_empty() => checkpoints.get(name).map(|cp|
                        format!("{name} depth={} solver_ticks={} selector_ticks={} policy={}",cp.depth,cp.ticks,cp.selectors,cp.body)
                    ).ok_or("Unknown checkpoint".into()),
                    _ => Err("Expected checkpoint name".into()),
                };
                match action {
                    Ok(msg) if cmd=="checkpoint-info" => {
                        let summary=checkpoints[name].summary.json();
                        if cfg.json_mode {
                            let _=writeln!(out,r#"{{"event":"checkpoint_info","message":"{}","frontier":{summary}}}"#,json_escape(&msg));
                        } else { let _=writeln!(out,"{msg} frontier={summary}"); }
                    }
                    Ok(msg)=>emit_info(&mut out,cfg.json_mode,&cmd.replace('-',"_"),&msg),
                    Err(e)=>emit_error(&mut out,cfg.json_mode,&cmd,&e),
                }
            }
            "checkpoint" => {
                if rest.split_whitespace().count() != 1 {
                    emit_error(&mut out, cfg.json_mode, &cmd, "Expected checkpoint NAME");
                } else if let Some(cp) = pending.as_ref().filter(|cp| cp.hash == hash && cp.depth == frame.depth) {
                    checkpoints.insert(rest.into(), cp.clone());
                    emit_info(&mut out, cfg.json_mode, "checkpoint", rest);
                } else {
                    emit_error(&mut out, cfg.json_mode, &cmd, "No Solo cutoff for this frame");
                }
            }
            "seq" | "repeat" | "expand-seq" | "eval-seq" | "resume" | "resume-latest" => {
                let cur_frame = stack.last().unwrap();
                let mut lim = if cmd == "eval-seq" { cutoff.resolve(active_baseline_ticks) } else { None };
                let mut saved = None;
                let mut resumed_cfg = cfg.clone();
                if cmd == "resume" || cmd == "resume-latest" {
                    let mut args = rest.split_whitespace();
                    let entry = if cmd=="resume-latest" { pending.as_ref() } else { args.next().and_then(|k| checkpoints.get(k)) };
                    let extra = args.next().and_then(|v| v.parse::<u64>().ok()).filter(|&n| n > 0);
                    let (Some(cp), Some(n), None) = (entry, extra, args.next()) else {
                        emit_error(&mut out, cfg.json_mode, &cmd, "Expected resume KNOWN_NAME POSITIVE_TICKS");
                        break 'cmd;
                    };
                    if cp.hash != hash || cp.depth != frame.depth || cp.flags != frame.subtree_flags {
                        emit_error(&mut out, cfg.json_mode, &cmd, "Return to the checkpoint frame before resuming");
                        break 'cmd;
                    }
                    lim = cp.solver_budget.map(|v|v.max(cp.ticks).saturating_add(n));
                    resumed_cfg = cp.config.clone();
                    let limits = &mut resumed_cfg.flight;
                    limits.selector = limits.selector.map(|v|v.max(cp.selectors).saturating_add(n));
                    limits.total = limits.total.map(|v|v.max(cp.selectors.saturating_add(cp.ticks)).saturating_add(n));
                    saved = Some(cp.clone());
                }
                // Score limits must not truncate manual transformations or previews.
                if saved.is_none() && cmd != "eval-seq" {
                    resumed_cfg.flight = FlightLimits::default();
                }
                let cfg = resumed_cfg;
                let saved = saved.as_deref();
                let macros = saved.map_or(&macros, |cp| &cp.macros);
                let eval = cmd == "eval-seq" || saved.is_some();
                if eval { witness = None; pending = None; }
                let body = if cmd == "repeat" { line } else { rest };
                let body = if cmd == "eval-seq" { body.strip_prefix("--model ").unwrap_or(body).trim() } else { body };
                let body = saved.as_ref().map_or(body, |cp| cp.body.as_str());
                let root = saved.and_then(|cp| cp.root.as_ref());
                let result = match root.cloned().map_or_else(
                    || program::Program::run(cur_frame, &cfg, macros, body, lim), Ok,
                ) {
                    Ok(p) => p,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, &cmd, &e);
                        break 'cmd;
                    }
                };
                let recursive = result.recurse.is_some() || result.finish.is_some();
                let branch = result.branch.clone();
                let acc_work = result.work;
                let step_labels = &result.steps;
                let terminal = result.terminal;
                let selector_ns = result.selectors.as_nanos();
                let selector_ticks = result.selector_ticks;
                let expanded = json_str_slice(&result.expanded);
                let exploratory = result.exploratory;
                if cmd == "expand-seq" {
                    let outcome = terminal.unwrap_or("OPEN");
                    let metrics=result.metrics.iter().map(|(k,v)|format!(r#""{k}":{v}"#)).collect::<Vec<_>>().join(",");
                    if cfg.json_mode {
                        let _ = writeln!(out, r#"{{"event":"expand_seq","expanded":{expanded},"steps":{},"outcome":"{outcome}","selector_ns":{selector_ns},"selector_ticks":{selector_ticks},"exploratory":{exploratory},"move_ticks":{},"metrics":{{{metrics}}},"policy_profile":{}}}"#,
                            json_str_slice(&step_labels), acc_work.cache_ticks(), result.selector_cache.profile.json());
                    } else {
                        let _ = writeln!(out, "expand-seq [{}] -> {outcome} {{{metrics}}}", result.expanded.join(" ; "));
                    }
                    break 'cmd;
                }
                if eval {
                    let bprof = effective_profile_label(cur_frame, &cfg, false);
                    let frontier = saved.and_then(|cp| cp.frontier.as_deref().cloned());
                    let initial_selector_ns = frontier.as_ref().map_or(0,|s|s.selector_ns);
                    let run = match search::Search::evaluate(&result, cur_frame, &cfg, macros, lim, frontier, false) {
                        Ok(run) => run,
                        Err(e) => { emit_error(&mut out, cfg.json_mode, &cmd, &e); break 'cmd; }
                    };
                    if !cfg.json_mode {
                        let _ = writeln!(out,
                            "  policy nodes={} splits={} max_depth={} leaf_calls={} native_calls={}",
                            run.policy_nodes, run.policy_splits, run.max_depth, run.leaf_calls, run.native_calls);
                    }
                    let command_selector_ns = run.selector_ns.saturating_sub(initial_selector_ns);
                    let selector_ns = saved.map_or(0,|cp|cp.selector_ns).saturating_add(command_selector_ns);
                    let command_wall_ns = cmd_start.elapsed().as_nanos();
                    let wall_ns = saved.map_or(0,|cp|cp.wall_ns).saturating_add(command_wall_ns);
                    let selector_ticks = run.selector_ticks;
                    let telemetry = run.telemetry();
                    let profile = run.profile_json(&cfg, lim);
                    let total_ticks = run.score.ticks().saturating_add(selector_ticks);
                    last_fallbacks = Some(run.fallback_report(cfg.json_mode));
                    last_registers=Some(format!(r#"{{"event":"registers","registers":{},"last_child":{}}}"#,run.memory.json(),run.memory.child.json()));
                    last_audit = Some(run.audit_json(total_ticks));
                    let mut diagnostics = run.cutoff_json(&cfg,lim);
                    diagnostics.push_str(&run.samples_json(cfg.flight.sample));
                    if cfg.solo && run.score.stop_reason.is_some_and(|r|r.ends_with("cutoff")) {
                        let summary = run.frontier_summary(&cur_frame.formula);
                        diagnostics.push_str(&format!(r#","frontier":{}"#,summary.json()));
                        pending = Some(Arc::new(Checkpoint {
                            summary,
                            hash: hash.clone(), depth: frame.depth, flags: frame.subtree_flags,
                            config: cfg.clone(), macros: macros.clone(), body: body.into(),
                            root: run.paused.as_ref().map(|_| result.clone()),
                            frontier: run.paused, ticks: run.score.ticks(), selectors: selector_ticks,
                            solver_budget: lim, selector_ns, wall_ns,
                        }));
                    }
                    witness = run.witness.map(|m| (hash.clone(), m));
                    let mut stats = format!(r#","policy_nodes":{},"policy_splits":{},"leaf_calls":{},"native_calls":{},"max_policy_depth":{}"#,
                        run.policy_nodes, run.policy_splits, run.leaf_calls, run.native_calls, run.max_depth);
                    if !cfg.json_mode && !diagnostics.is_empty() {
                        let _=writeln!(out,"  {}", diagnostics.trim_start_matches(','));
                    }
                    stats.push_str(&diagnostics);
                    let score = run.score;
                    stats.push_str(&format!(r#","selector_ticks":{selector_ticks},"by_depth":{telemetry},"policy_profile":{profile},"model_available":{}"#,witness.is_some()));
                    if rest.starts_with("--model ") {
                        if let Some((_,m)) = &witness {
                            let lits = signed_model(m);
                            stats.push_str(&format!(r#","model":{lits:?}"#));
                            if !cfg.json_mode { let _ = writeln!(out, "model {lits:?}"); }
                        }
                    }
                    let event = if solo_var { "eval_var" } else if saved.is_some() { "resume" } else { "eval_seq" };
                    if solo_var {
                        if let Some(program::SplitKind::Lit(lit)) = &branch {
                            stats.push_str(&format!(r#","var":{}"#, lit_var(*lit)));
                        }
                    }
                    let extra = if branch.is_some() {
                        format!(r#","child_profile":"{}","branches":{},"eval_all":{}"#,
                            effective_profile_label(cur_frame, &cfg, true),
                            json_branches(&score.branches), cfg.eval_all_branches)
                    } else { String::new() };
                    let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                    let details = score.details();
                    let wall = wall_ns as f64 / 1_000_000.;
                    let command_wall_ms = command_wall_ns as f64 / 1_000_000.;
                    if cfg.json_mode {
                        let _ = writeln!(out, r#"{{"event":"{event}","selector_ns":{selector_ns},"command_selector_ns":{command_selector_ns},"wall_ns":{wall_ns},"command_wall_ns":{command_wall_ns},"command_wall_ms":{command_wall_ms:.3},"total_ticks":{total_ticks},"expanded":{expanded},"exploratory":{exploratory},"steps":{},"profile":"{bprof}","verdict":"{verdict}","nodes":{nodes},"splits":{splits},"cache_ticks":{ticks},{details},"wall_ms":{wall:.3}{extra}{stats}}}"#,
                            json_str_slice(&step_labels));
                    } else {
                        let _ = writeln!(out, "eval-seq [{}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} CacheTicks={ticks:11} Wall={wall:.1}ms",
                            step_labels.join(" ; "));
                        let _ = writeln!(out, "  SelectorTicks={selector_ticks} TotalTicks={total_ticks} CommandWall={command_wall_ms:.3}ms SelectorNs={selector_ns} CommandSelectorNs={command_selector_ns} by_depth={telemetry} profile={profile}");
                        let _ = writeln!(out, "  {}", score.leaf.summary());
                        if let Some(ref res) = score.residual {
                            let reason = score.stop_reason.unwrap_or("incomplete");
                            let _ = writeln!(out, "  incomplete reason={reason} open_branches={} {}", score.open_branches, res.summary());
                        }
                        for (label, v, _, _, cost) in &score.branches {
                            let _ = writeln!(out, "  {label} -> {v} ({cost} ticks)");
                        }
                    }
                    break 'cmd;
                }
                let cur_f = result.formula;
                if branch.is_some() || recursive {
                    emit_error(&mut out, cfg.json_mode, &cmd, "Use eval-seq for terminal search instructions");
                    break 'cmd;
                }
                let cur_frame = cur_frame.clone();
                let mut total_work = cur_frame.work;
                total_work += acc_work;
                if let Some(v) = terminal {
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"seq\",\"steps\":{},\"outcome\":\"{v}\",\"ticks\":{},\"cum_ticks\":{}}}",
                            json_str_slice(&step_labels),
                            acc_work.cache_ticks(),
                            total_work.cache_ticks()
                        );
                    } else {
                        let _ = writeln!(out, "seq [{}] -> {v}! (ticks={})", step_labels.join(" ; "), acc_work.cache_ticks());
                    }
                    stack.push(PilotFrame {
                        formula: cur_f,
                        label: format!("seq:{v}"),
                        depth: cur_frame.depth,
                        subtree_flags: cur_frame.subtree_flags,
                        work: total_work,
                        siblings: Siblings::Empty,
                        explored_siblings: Vec::new(),
                    });
                } else {
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"seq\",\"steps\":{},\"ticks\":{},\"cum_ticks\":{}}}",
                            json_str_slice(&step_labels),
                            acc_work.cache_ticks(),
                            total_work.cache_ticks()
                        );
                    } else {
                        let _ = writeln!(out, "seq [{}] | ticks={}", step_labels.join(" ; "), acc_work.cache_ticks());
                    }
                    stack.push(PilotFrame {
                        formula: cur_f,
                        label: format!("seq:{}steps", step_labels.len()),
                        depth: cur_frame.depth,
                        subtree_flags: cur_frame.subtree_flags,
                        work: total_work,
                        siblings: Siblings::Empty,
                        explored_siblings: Vec::new(),
                    });
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                }
            }
            "profile" => {
                if !rest.is_empty() {
                    match PilotProfileMode::parse(rest) {
                        Ok(m) => {
                            if cfg.profile_mode != m {
                                cfg.profile_mode = m;
                                baselines.clear();
                                last_sweep = None;
                            }
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "profile", &e);
                            break 'cmd;
                        }
                    }
                }
                let cur_frame = stack.last().unwrap();
                let eff = active_profile_label(cur_frame, &cfg);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"profile\",\"mode\":\"{}\",\"effective\":\"{}\",\"depth\":{},\"low_structure\":{}}}",
                        cfg.profile_mode.as_str(), eff, cur_frame.depth, cur_frame.subtree_flags.low_structure
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "profile mode={} (effective={}, depth={}, low_structure={})",
                        cfg.profile_mode.as_str(), eff, cur_frame.depth, cur_frame.subtree_flags.low_structure
                    );
                }
            }
            "cutoff" => {
                if !rest.is_empty() {
                    match PilotCutoff::parse(rest) {
                        Ok(c) => cutoff = c,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "cutoff", &e);
                            break 'cmd;
                        }
                    }
                }
                let eff = cutoff.resolve(active_baseline_ticks);
                let base_hash = active_baseline_ticks.map(|_| &hash[..12]);
                if cfg.json_mode {
                    let eff_str = match eff {
                        Some(v) => v.to_string(),
                        None => "null".to_string(),
                    };
                    let base_str = match active_baseline_ticks {
                        Some(v) => v.to_string(),
                        None => "null".to_string(),
                    };
                    let hash_str = match base_hash {
                        Some(h) => format!("\"{}\"", json_escape(h)),
                        None => "null".to_string(),
                    };
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"cutoff\",\"spec\":\"{}\",\"effective_ticks\":{},\"baseline_ticks\":{},\"baseline_hash\":{}}}",
                        json_escape(&cutoff.display()), eff_str, base_str, hash_str
                    );
                } else {
                    match (active_baseline_ticks, base_hash) {
                        (Some(b), Some(h)) => {
                            let _ = writeln!(
                                out,
                                "cutoff={} (effective_ticks={:?}, baseline={} [hash={}])",
                                cutoff.display(), eff, b, h
                            );
                        }
                        _ => {
                            let _ = writeln!(
                                out,
                                "cutoff={} (effective_ticks={:?}, baseline=none)",
                                cutoff.display(), eff
                            );
                        }
                    }
                }
            }
            "wave" => {
                let k: usize = rest.parse().unwrap_or(10).clamp(1, 30);
                let f = &stack.last().unwrap().formula;
                let entries = discover_wave(f, k, cfg.fl_fss_reach, cfg.fl_fss_metric, DiscoveryLimit::default(), &mut Work::default());
                if cfg.json_mode {
                    let mut arr = String::from("[");
                    for (i, e) in entries.iter().enumerate() {
                        if i > 0 {
                            arr.push(',');
                        }
                        arr.push_str(&format!(
                            "{{\"lit\":{},\"status\":\"{}\",\"n\":{},\"dn\":{},\"m2\":{},\"dm2\":{},\"fss_deficit\":{:.2},\"d_deficit\":{:.2},\"fl_gate\":\"{}\",\"ticks\":{}}}",
                            e.lit,
                            json_escape(&e.status),
                            e.n,
                            e.dn,
                            e.m2,
                            e.dm2,
                            e.fss_deficit,
                            e.d_deficit,
                            if e.fl_open { "OPEN" } else { "CLOSED" },
                            e.ticks
                        ));
                    }
                    arr.push(']');
                    let _ = writeln!(out, "{{\"event\":\"wave\",\"k\":{},\"lits\":{}}}", k, arr);
                } else {
                    let _ = writeln!(out, "Top-{k} wavefront literals (ranked by T0 fss_deficit drop):");
                    for e in &entries {
                        if e.status == "UNDECIDED" {
                            let _ = writeln!(
                                out,
                                "  lit={:5} -> n={:3} ({:+3}) m2={:3} ({:+3}) def={:6.1} ({:+6.1}) fl={}",
                                e.lit,
                                e.n,
                                e.dn,
                                e.m2,
                                e.dm2,
                                e.fss_deficit,
                                e.d_deficit,
                                if e.fl_open { "OPEN" } else { "CLOSED" }
                            );
                        } else {
                            let _ = writeln!(out, "  lit={:5} -> {} (ticks={})", e.lit, e.status, e.ticks);
                        }
                    }
                }
            }
            "eval-pass" => {
                if rest.is_empty() {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-pass",
                        "Usage: eval-pass <t0|oneway_fl|fl|fl1|dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full>",
                    );
                    break 'cmd;
                }
                let cur_frame = stack.last().unwrap();
                let f = &cur_frame.formula;
                let t0 = Instant::now();
                let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
                let rcfg = match make_reduce_cfg(cur_frame, &cfg, rest) {
                    Ok(rc) => rc,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-pass", &e);
                        break 'cmd;
                    }
                };
                let (outcome, rstats) = reduce_with_config(f, &bb, rcfg);
                let pass_ticks = rstats.work.cache_ticks();
                let down_cfg = make_rfs_cfg(cur_frame, &cfg, false, cutoff.resolve(active_baseline_ticks));
                let score = match outcome {
                    ReduceOutcome::Unsat => Score { opening: rstats.work, ..Score::default() },
                    ReduceOutcome::Sat(_) => Score { opening: rstats.work, sat: true, ..Score::default() },
                    ReduceOutcome::Reduced(rf, _) => eval_single_formula(&rf, down_cfg, rstats.work),
                };
                let bprof = effective_profile_label(cur_frame, &cfg, false);
                let (verdict, nodes, splits, tot_ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                let down_ticks = tot_ticks.saturating_sub(pass_ticks);
                let details = score.details();
                let wall = t0.elapsed().as_secs_f64() * 1000.0;
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_pass\",\"pass\":\"{}\",\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"pass_ticks\":{},{details},\"cache_ticks\":{},\"wall_ms\":{:.3}}}",
                        json_escape(rest), verdict, nodes, splits, pass_ticks, tot_ticks, wall
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-pass  {:10} -> {} | prof={bprof} | Nodes={:4} Splits={:4} CacheTicks={:11} (pass={} + down={}) Wall={:.1}ms",
                        rest, verdict, nodes, splits, tot_ticks, pass_ticks, down_ticks, wall
                    );
                }
            }
            "def-or" | "def-and" => {
                let is_and = cmd == "def-and";
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, &cmd, &format!("Usage: {cmd} <l1> <l2> (two distinct vars)"));
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, &cmd, &e);
                        break 'cmd;
                    }
                };
                let res = if is_and {
                    define_and(f, lits[0], lits[1])
                } else {
                    define_or(f, lits[0], lits[1])
                };
                match res {
                    None => emit_error(&mut out, cfg.json_mode, &cmd, "Formula already UNSAT or invalid literals"),
                    Some((nf, z, rew)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"{}\",\"lits\":{},\"new_var\":{},\"rewritten\":{}}}",
                                if is_and { "def_and" } else { "def_or" },
                                json_lits(&lits),
                                z,
                                rew
                            );
                        } else {
                            let op = if is_and { "/\\" } else { "\\/" };
                            let _ = writeln!(
                                out,
                                "{cmd} z={z} <-> ({} {op} {}) | rewrote {rew} clauses",
                                lit_to_dimacs(lits[0]),
                                lit_to_dimacs(lits[1])
                            );
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("{cmd}:z{z}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-def-or" | "eval-def-and" => {
                let is_and = cmd == "eval-def-and";
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                    Ok(_) => {
                        emit_error(&mut out, cfg.json_mode, &cmd, &format!("Usage: {cmd} <l1> <l2> (two distinct vars)"));
                        break 'cmd;
                    }
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, &cmd, &e);
                        break 'cmd;
                    }
                };
                let res = if is_and {
                    define_and(f, lits[0], lits[1])
                } else {
                    define_or(f, lits[0], lits[1])
                };
                match res {
                    None => emit_error(&mut out, cfg.json_mode, &cmd, "Formula already UNSAT or invalid literals"),
                    Some((nf, z, rew)) => {
                        let score = eval_single_formula(&nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)));
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"{}\",\"lits\":{},\"new_var\":{},\"rewritten\":{},\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3}}}",
                                if is_and { "eval_def_and" } else { "eval_def_or" },
                                json_lits(&lits), z, rew, verdict, nodes, splits, ticks, wall
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "{cmd:12} ({},{}) z={z} (rew={rew}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1]), verdict, nodes, splits, ticks, wall
                            );
                        }
                    }
                }
            }
            "def-xor" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "def-xor", "Usage: def-xor <v1> <v2>");
                    break 'cmd;
                }
                let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "def-xor", "Usage: def-xor <v1> <v2>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars || v1 == v2 {
                    emit_error(&mut out, cfg.json_mode, "def-xor", &format!("Requires two distinct vars in 1..={}", f.num_vars));
                    break 'cmd;
                }
                match define_xor2(f, v1, v2) {
                    None => emit_info(&mut out, cfg.json_mode, "def_xor", &format!("def-xor ({v1}^{v2}) -> immediately UNSAT!")),
                    Some((nf, z, comp)) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"def_xor\",\"v1\":{},\"v2\":{},\"new_var\":{},\"compressed_pairs\":{}}}",
                                v1, v2, z, comp
                            );
                        } else {
                            let _ = writeln!(out, "def-xor z={z} <-> ({v1} ^ {v2}) | compressed {comp} XOR-clause pairs");
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("def-xor:z{z}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-def-xor" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "eval-def-xor", "Usage: eval-def-xor <v1> <v2>");
                    break 'cmd;
                }
                let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "eval-def-xor", "Usage: eval-def-xor <v1> <v2>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars || v1 == v2 {
                    emit_error(&mut out, cfg.json_mode, "eval-def-xor", &format!("Requires two distinct vars in 1..={}", f.num_vars));
                    break 'cmd;
                }
                match define_xor2(f, v1, v2) {
                    None => {
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let ticks = transform_work(f, None).cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_xor\",\"v1\":{},\"v2\":{},\"profile\":\"{bprof}\",\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{ticks},\"move_ticks\":{ticks},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                v1, v2
                            );
                        } else {
                            let _ = writeln!(out, "eval-def-xor ({v1},{v2}) -> UNSAT(imm) | prof={bprof} | CacheTicks={ticks}");
                        }
                    }
                    Some((nf, z, comp)) => {
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let score = eval_single_formula(&nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)));
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_xor\",\"v1\":{},\"v2\":{},\"new_var\":{},\"compressed_pairs\":{},\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3}}}",
                                v1, v2, z, comp, verdict, nodes, splits, ticks, wall
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-def-xor ({v1},{v2}) z={z} (comp={comp}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                                verdict, nodes, splits, ticks, wall
                            );
                        }
                    }
                }
            }
            "resolve" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let Some(Ok(v)) = toks.first().map(|s| s.parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "resolve", "Usage: resolve <var> [max_resolvents]");
                    break 'cmd;
                };
                let max_res: usize = toks.get(1).and_then(|s| s.parse().ok()).unwrap_or(2048);
                let f = &stack.last().unwrap().formula;
                match resolve_var(f, v, max_res) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "resolve", &e),
                    Ok(None) => emit_info(&mut out, cfg.json_mode, "resolve", &format!("resolve {v} -> UNSAT!")),
                    Ok(Some((nf, rem, add))) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"resolve\",\"var\":{},\"removed\":{},\"added\":{}}}",
                                v, rem, add
                            );
                        } else {
                            let _ = writeln!(out, "resolve v={v} | removed {rem} clauses, added {add} resolvents");
                        }
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&nf));
                        stack.push(PilotFrame {
                            formula: nf,
                            label: format!("resolve:{v}"),
                            depth: stack.last().unwrap().depth,
                            subtree_flags: stack.last().unwrap().subtree_flags,
                            work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-resolve" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                let Some(Ok(v)) = toks.first().map(|s| s.parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "eval-resolve", "Usage: eval-resolve <var> [max_resolvents]");
                    break 'cmd;
                };
                let max_res: usize = toks.get(1).and_then(|s| s.parse().ok()).unwrap_or(2048);
                let f = &stack.last().unwrap().formula;
                match resolve_var(f, v, max_res) {
                    Err(e) => emit_error(&mut out, cfg.json_mode, "eval-resolve", &e),
                    Ok(None) => {
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let ticks = transform_work(f, None).cache_ticks();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_resolve\",\"var\":{},\"profile\":\"{bprof}\",\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"cache_ticks\":{ticks},\"move_ticks\":{ticks},\"downstream_ticks\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                v
                            );
                        } else {
                            let _ = writeln!(out, "eval-resolve v={v} -> UNSAT(imm) | prof={bprof} | CacheTicks={ticks}");
                        }
                    }
                    Ok(Some((nf, rem, add))) => {
                        let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                        let score = eval_single_formula(&nf,
                            make_rfs_cfg(stack.last().unwrap(), &cfg, false, cutoff.resolve(active_baseline_ticks)),
                            transform_work(f, Some(&nf)));
                        let (verdict, nodes, splits, ticks) = (score.verdict(), score.nodes, score.splits, score.ticks());
                        let details = score.details();
                        let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_resolve\",\"var\":{},\"removed\":{},\"added\":{},\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3}}}",
                                v, rem, add, verdict, nodes, splits, ticks, wall
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "eval-resolve v={:<4} (-{rem}/+{add}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                                v, verdict, nodes, splits, ticks, wall
                            );
                        }
                    }
                }
            }
            "sweep-ops" => {
                let k: usize = rest.parse().unwrap_or(4).clamp(1, 12);
                let cur_frame = stack.last().unwrap();
                let f = &cur_frame.formula;
                let lim = match cutoff { PilotCutoff::Ticks(t) => Some(t), _ => None };
                let auto = eval_single_formula(f, make_rfs_cfg(cur_frame, &cfg, false, lim), Work::default());
                let cur_base = if !auto.stopped {
                    let t = auto.ticks();
                    baselines.insert(state_key.clone(), t);
                    Some(t)
                } else {
                    active_baseline_ticks
                };
                let child_cfg = make_rfs_cfg(cur_frame, &cfg, true, cutoff.resolve(cur_base));
                let rewrite_cfg = make_rfs_cfg(cur_frame, &cfg, false, cutoff.resolve(cur_base));
                let bprof = effective_profile_label(cur_frame, &cfg, false);
                let cprof = effective_profile_label(cur_frame, &cfg, true);
                let mut rows = vec![(format!("autopilot({})", cfg.split_rule.name()), auto, ExplainMove::Autopilot)];
                for rule in [SplitRule::SpCube4, SplitRule::SpTau4, SplitRule::UpBig, SplitRule::BigMs] {
                    if rule == cfg.split_rule { continue; }
                    let plan = split_cubes(f, rule);
                    if plan.len() == 0 { continue; }
                    let branches = plan.enumerate().map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, &c)));
                    let score = eval_branches(f, branches, estimate_split_work(f, rule), child_cfg.clone(), cfg.eval_all_branches);
                    rows.push((format!("split:{}", rule.name()), score, ExplainMove::Split(rule)));
                }

                let (vars, _, _) = top_degree_vars(f, k);
                for v in vars {
                    let lp = lit_pos(v);
                    let ln = lit_neg(lp);
                    let branches = [true, false].into_iter().map(|first| if first {
                        (format!("+{v}"), restrict_formula_lits(f, &[lp]))
                    } else {
                        (format!("-{v}"), restrict_formula_lits(f, &[ln]))
                    });
                    let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                    rows.push((format!("var:{v}"), score, ExplainMove::Var(v)));
                }

                let (co_pairs, bridge_pairs) = discover_pairs(f, k);
                let mut eq_seen: BTreeSet<(usize, usize)> = BTreeSet::new();
                for p in co_pairs.iter().take(k.min(3)) {
                    if eq_seen.insert((p.v1, p.v2)) {
                        let branches = [true, false].into_iter().map(|first| if first {
                            (format!("eq({},{})", p.v1, p.v2), substitute_equiv(f, p.v1, p.v2, false))
                        } else {
                            (format!("neq({},{})", p.v1, p.v2), substitute_equiv(f, p.v1, p.v2, true))
                        });
                        let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                        rows.push((format!("eq:({},{})", p.v1, p.v2), score, ExplainMove::Eq(p.v1, p.v2)));
                    }
                    let l1 = lit_from_dimacs(p.dom_l1);
                    let l2 = lit_from_dimacs(p.dom_l2);
                    let branches = [true, false].into_iter().map(|first| if first {
                        ("+cl".to_string(), add_clause_to_formula(f, &[l1, l2]))
                    } else {
                        ("~cl".to_string(), restrict_formula_lits(f, &[lit_neg(l1), lit_neg(l2)]))
                    });
                    let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                    rows.push((format!("clause:({},{})", p.dom_l1, p.dom_l2), score, ExplainMove::Clause(vec![l1, l2])));
                }
                for p in bridge_pairs.iter().take(k.min(3)) {
                    if eq_seen.insert((p.v1, p.v2)) {
                        let branches = [true, false].into_iter().map(|first| if first {
                            (format!("eq({},{})", p.v1, p.v2), substitute_equiv(f, p.v1, p.v2, false))
                        } else {
                            (format!("neq({},{})", p.v1, p.v2), substitute_equiv(f, p.v1, p.v2, true))
                        });
                        let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                        rows.push((format!("bridge-eq:({},{})", p.v1, p.v2), score, ExplainMove::Eq(p.v1, p.v2)));
                    }
                    let l1 = lit_neg(lit_pos(p.v1));
                    let l2 = lit_neg(lit_pos(p.v2));
                    let branches = [true, false].into_iter().map(|first| if first {
                        ("+cl".to_string(), add_clause_to_formula(f, &[l1, l2]))
                    } else {
                        ("~cl".to_string(), restrict_formula_lits(f, &[lit_pos(p.v1), lit_pos(p.v2)]))
                    });
                    let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                    rows.push((format!("bridge-cl:(-{},-{})", p.v1, p.v2), score, ExplainMove::Clause(vec![l1, l2])));
                }

                // ER rewrites on top co-occurring pair
                if let Some(p) = co_pairs.first() {
                    let l1 = lit_from_dimacs(p.dom_l1);
                    let l2 = lit_from_dimacs(p.dom_l2);
                    if let Some((nf, _, _)) = define_or(f, l1, l2) {
                        let score = eval_single_formula(&nf, rewrite_cfg.clone(), transform_work(f, Some(&nf)));
                        rows.push((format!("def-or:({},{})", p.dom_l1, p.dom_l2), score, ExplainMove::DefOr(l1, l2)));
                    }
                    if let Some((nf, _, _)) = define_xor2(f, p.v1, p.v2) {
                        let score = eval_single_formula(&nf, rewrite_cfg.clone(), transform_work(f, Some(&nf)));
                        rows.push((format!("def-xor:({},{})", p.v1, p.v2), score, ExplainMove::DefXor(p.v1, p.v2)));
                    }
                }

                // Partial XOR3 motifs
                let (partials, _, _) = discover_motifs(f, k.min(2));
                for px in &partials {
                    let branches = [true, false].into_iter().map(|first| if first {
                        ("even".to_string(), add_xor3_parity(f, px.v1, px.v2, px.v3, false))
                    } else {
                        ("odd".to_string(), add_xor3_parity(f, px.v1, px.v2, px.v3, true))
                    });
                    let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                    rows.push((format!("xor3:({},{},{})", px.v1, px.v2, px.v3), score, ExplainMove::Xor3(px.v1, px.v2, px.v3)));
                    if let Some(mcl) = px.missing.first() {
                        let lits = [
                            lit_from_dimacs(mcl[0]),
                            lit_from_dimacs(mcl[1]),
                            lit_from_dimacs(mcl[2]),
                        ];
                        let neg = [lit_neg(lits[0]), lit_neg(lits[1]), lit_neg(lits[2])];
                        let branches = [true, false].into_iter().map(|first| if first {
                            ("+cl".to_string(), add_clause_to_formula(f, &lits))
                        } else {
                            ("~cl".to_string(), restrict_formula_lits(f, &neg))
                        });
                        let score = eval_branches(f, branches, Work::default(), child_cfg.clone(), cfg.eval_all_branches);
                        rows.push((format!("xor-cl:[{},{},{}]", mcl[0], mcl[1], mcl[2]), score, ExplainMove::Clause(lits.to_vec())));
                    }
                }

                let ranked_moves = write_sweep(&mut out, "sweep_ops", k, cfg.json_mode, bprof, cprof, rows,
                    cmd_start.elapsed().as_secs_f64() * 1000.0);
                last_sweep = Some((state_key.clone(), ranked_moves));
            }
            "explain" => {
                let cur_frame = stack.last().unwrap();
                let f = &cur_frame.formula;
                let (move_label, target_move): (String, ExplainMove) = if rest.is_empty() || rest.eq_ignore_ascii_case("auto") || rest.eq_ignore_ascii_case("autopilot") {
                    (format!("autopilot({})", cfg.split_rule.name()), ExplainMove::Autopilot)
                } else if let Ok(rank) = rest.parse::<usize>() {
                    if rank == 0 {
                        emit_error(&mut out, cfg.json_mode, "explain", "Rank is 1-based (e.g. 'explain 1')");
                        break 'cmd;
                    }
                    let Some((ref shash, ref entries)) = last_sweep else {
                        emit_error(&mut out, cfg.json_mode, "explain", "No sweep results yet. Run 'sweep' or 'sweep-ops' first.");
                        break 'cmd;
                    };
                    if shash != &state_key {
                        emit_error(&mut out, cfg.json_mode, "explain", "Last sweep belongs to a different formula state. Re-run 'sweep' or 'sweep-ops' here.");
                        break 'cmd;
                    }
                    let Some((mname, mv)) = entries.get(rank - 1) else {
                        emit_error(&mut out, cfg.json_mode, "explain", &format!("Rank {rank} out of range (last sweep had {} ranked moves)", entries.len()));
                        break 'cmd;
                    };
                    (mname.clone(), mv.clone())
                } else {
                    let mut toks = rest.split_whitespace();
                    let op = toks.next().unwrap().to_ascii_lowercase();
                    let op_rest = rest[op.len()..].trim();
                    match op.as_str() {
                        "clause" => match parse_lits_in_range(op_rest, f.num_vars) {
                            Ok(lits) => (format!("clause{}", format_cube(&lits)), ExplainMove::Clause(lits)),
                            Err(e) => { emit_error(&mut out, cfg.json_mode, "explain", &e); break 'cmd; }
                        },
                        "var" => match op_rest.parse::<usize>() {
                            Ok(v) if v >= 1 && v <= f.num_vars => (format!("var:{v}"), ExplainMove::Var(v)),
                            _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain var <v>"); break 'cmd; }
                        },
                        "split" => match SplitRule::parse(op_rest) {
                            Ok(r) => (format!("split:{}", r.name()), ExplainMove::Split(r)),
                            Err(e) => { emit_error(&mut out, cfg.json_mode, "explain", &e); break 'cmd; }
                        },
                        "eq" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            match (ts.len(), ts.first().and_then(|s| s.parse::<usize>().ok()), ts.get(1).and_then(|s| s.parse::<usize>().ok())) {
                                (2, Some(v1), Some(v2)) if v1 >= 1 && v2 >= 1 && v1 <= f.num_vars && v2 <= f.num_vars && v1 != v2 => {
                                    (format!("eq:({v1},{v2})"), ExplainMove::Eq(v1, v2))
                                }
                                _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain eq <v1> <v2>"); break 'cmd; }
                            }
                        }
                        "xor3" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            match (ts.len(), ts.first().and_then(|s| s.parse::<usize>().ok()), ts.get(1).and_then(|s| s.parse::<usize>().ok()), ts.get(2).and_then(|s| s.parse::<usize>().ok())) {
                                (3, Some(v1), Some(v2), Some(v3)) if v1 >= 1 && v2 >= 1 && v3 >= 1 && v1 <= f.num_vars && v2 <= f.num_vars && v3 <= f.num_vars && v1 != v2 && v1 != v3 && v2 != v3 => {
                                    (format!("xor3:({v1},{v2},{v3})"), ExplainMove::Xor3(v1, v2, v3))
                                }
                                _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain xor3 <v1> <v2> <v3>"); break 'cmd; }
                            }
                        }
                        "def-or" | "def-or1" | "def-and" => match parse_lits_in_range(op_rest, f.num_vars) {
                            Ok(lits) if lits.len() == 2 => {
                                let mv = match op.as_str() {
                                    "def-and" => ExplainMove::DefAnd(lits[0], lits[1]),
                                    "def-or1" => ExplainMove::DefOr1(lits[0], lits[1]),
                                    _ => ExplainMove::DefOr(lits[0], lits[1]),
                                };
                                (format!("{op}{}", format_cube(&lits)), mv)
                            }
                            _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain def-or|def-or1|def-and <l1> <l2>"); break 'cmd; }
                        },
                        "def-ite" => match parse_lits_in_range(op_rest, f.num_vars) {
                            Ok(lits) if lits.len() == 3 => (format!("def-ite{}", format_cube(&lits)), ExplainMove::DefIte(lits[0], lits[1], lits[2])),
                            _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain def-ite <c> <t> <e>"); break 'cmd; }
                        },
                        "bva" => match parse_lits_in_range(op_rest, f.num_vars) {
                            Ok(lits) if lits.len() >= 2 => (format!("bva{}", format_cube(&lits)), ExplainMove::Bva(lits)),
                            _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain bva <l1> <l2> [l3 ...]"); break 'cmd; }
                        },
                        "add-clause" => {
                            let (req_rup, ls) = parse_rup_flag(op_rest);
                            match parse_lits_in_range(ls, f.num_vars) {
                                Ok(lits) => (format!("add-clause{}", format_cube(&lits)), ExplainMove::AddClause(lits, req_rup)),
                                Err(e) => { emit_error(&mut out, cfg.json_mode, "explain", &e); break 'cmd; }
                            }
                        }
                        "del-clause" => {
                            let (req_rup, cs) = parse_rup_flag(op_rest);
                            match cs.parse::<usize>() {
                                Ok(cid) => (format!("del-clause:{cid}"), ExplainMove::DelClause(cid, req_rup)),
                                Err(_) => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain del-clause [--rup] <cid>"); break 'cmd; }
                            }
                        }
                        "res-pair" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            match (ts.len(), ts.first().and_then(|s| s.parse::<usize>().ok()), ts.get(1).and_then(|s| s.parse::<usize>().ok())) {
                                (2, Some(c1), Some(c2)) => (format!("res-pair:({c1},{c2})"), ExplainMove::ResPair(c1, c2)),
                                _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain res-pair <cid1> <cid2>"); break 'cmd; }
                            }
                        }
                        "hbr" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            if ts.is_empty() || ts[0].eq_ignore_ascii_case("all") {
                                let lim_n = ts.get(1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(256);
                                (format!("hbr:all({lim_n})"), ExplainMove::HbrAll(lim_n))
                            } else {
                                match parse_lits_in_range(op_rest, f.num_vars) {
                                    Ok(lits) if lits.len() == 2 => (format!("hbr{}", format_cube(&lits)), ExplainMove::HbrPair(lits[0], lits[1])),
                                    _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain hbr [<l1> <l2>|all [N]]"); break 'cmd; }
                                }
                            }
                        }
                        "bridge" => match parse_lits_in_range(op_rest, f.num_vars) {
                            Ok(lits) if lits.len() == 2 => (format!("bridge{}", format_cube(&lits)), ExplainMove::Bridge(lits[0], lits[1])),
                            _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain bridge <l1> <l2>"); break 'cmd; }
                        },
                        "assume" => match parse_assumptions(op_rest, f) {
                            Ok(lits) => (format!("assume{}", format_cube(&lits)), ExplainMove::Assume(lits)),
                            Err(e) => { emit_error(&mut out, cfg.json_mode, "explain", &e); break 'cmd; }
                        },
                        "subst" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            match (ts.len(), ts.first().and_then(|s| s.parse::<usize>().ok()), ts.get(1).and_then(|s| s.parse::<i32>().ok())) {
                                (2, Some(v), Some(dl)) if dl != 0 && v >= 1 && v <= f.num_vars && lit_var(lit_from_dimacs(dl)) <= f.num_vars && v != lit_var(lit_from_dimacs(dl)) => {
                                    (format!("subst:({v}:={dl})"), ExplainMove::Subst(v, lit_from_dimacs(dl)))
                                }
                                _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain subst <var> <lit>"); break 'cmd; }
                            }
                        }
                        "xor" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            let vs: Result<Vec<usize>, _> = ts.iter().map(|s| s.parse::<usize>()).collect();
                            match vs {
                                Ok(v) if v.len() >= 2 => (format!("xor:{}", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join("^")), ExplainMove::XorK(v)),
                                _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain xor <v1> <v2> [v3 ...]"); break 'cmd; }
                            }
                        }
                        "card" => match parse_card_spec(op_rest, f.num_vars) {
                            Ok((lits, b)) => (format!("card{}<={b}", format_cube(&lits)), ExplainMove::Card(lits, b)),
                            Err(e) => { emit_error(&mut out, cfg.json_mode, "explain", &e); break 'cmd; }
                        },
                        "def-xor" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            match (ts.len(), ts.first().and_then(|s| s.parse::<usize>().ok()), ts.get(1).and_then(|s| s.parse::<usize>().ok())) {
                                (2, Some(v1), Some(v2)) if v1 >= 1 && v2 >= 1 && v1 <= f.num_vars && v2 <= f.num_vars && v1 != v2 => {
                                    (format!("def-xor:({v1},{v2})"), ExplainMove::DefXor(v1, v2))
                                }
                                _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain def-xor <v1> <v2>"); break 'cmd; }
                            }
                        }
                        "resolve" => {
                            let ts: Vec<&str> = op_rest.split_whitespace().collect();
                            match (ts.first().and_then(|s| s.parse::<usize>().ok()), ts.get(1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(64)) {
                                (Some(v), mr) if v >= 1 && v <= f.num_vars => (format!("resolve:{v}"), ExplainMove::Resolve(v, mr)),
                                _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain resolve <v> [max_res]"); break 'cmd; }
                            }
                        }
                        _ => {
                            emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain [auto|<rank>|clause|var|split|eq|xor3|xor|card|add-clause|del-clause|res-pair|hbr|bridge|assume|subst|def-or|def-or1|def-and|def-xor|def-ite|bva|resolve ...]");
                            break 'cmd;
                        }
                    }
                };

                let base_lim = match cutoff { PilotCutoff::Ticks(t) => Some(t), _ => None };
                let base_sum = match explain_move_run(f, cur_frame, &cfg, &ExplainMove::Autopilot, base_lim) {
                    Ok(s) => s,
                    Err(e) => { emit_error(&mut out, cfg.json_mode, "explain", &e); break 'cmd; }
                };
                let is_auto_only = matches!(target_move, ExplainMove::Autopilot);
                let move_sum = if is_auto_only {
                    None
                } else {
                    let mlim = cutoff.resolve(Some(base_sum.total_ticks));
                    match explain_move_run(f, cur_frame, &cfg, &target_move, mlim) {
                        Ok(s) => Some(s),
                        Err(e) => { emit_error(&mut out, cfg.json_mode, "explain", &e); break 'cmd; }
                    }
                };
                let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;

                if let Some(ms) = move_sum {
                    let mut all_passes: BTreeSet<String> = base_sum.pass_ticks.keys().cloned().collect();
                    all_passes.extend(ms.pass_ticks.keys().cloned());
                    let mut diffs: Vec<(String, u64, u64, i128)> = all_passes
                        .into_iter()
                        .map(|p| {
                            let bt = base_sum.pass_ticks.get(&p).map_or(0, |x| x.1);
                            let mt = ms.pass_ticks.get(&p).map_or(0, |x| x.1);
                            (p, bt, mt, mt as i128 - bt as i128)
                        })
                        .collect();
                    diffs.sort_by(|a, b| b.3.abs().cmp(&a.3.abs()).then_with(|| a.0.cmp(&b.0)));
                    // Partial work is a lower bound. Exhaustive SAT and
                    // single-slice runs are different experiments from autopilot.
                    let comparable = matches!(base_sum.verdict, "SAT" | "UNSAT")
                        && base_sum.verdict == ms.verdict && base_sum.total_ticks > 0
                        && !(cfg.eval_all_branches && ms.verdict == "SAT" && !ms.branches.is_empty())
                        && !matches!(target_move, ExplainMove::Assume(_) | ExplainMove::Subst(..)
                            | ExplainMove::AddClause(_, false) | ExplainMove::DelClause(_, false));
                    let (delta, percent, comparison) = if comparable {
                        let d = ms.total_ticks as i128 - base_sum.total_ticks as i128;
                        let pct = -100.0 * d as f64 / base_sum.total_ticks as f64;
                        (d.to_string(), format!("{pct:.2}"), format!("delta={d:+} ({pct:+.2}% saved)"))
                    } else {
                        ("null".into(), "null".into(), "comparison unavailable".to_owned())
                    };
                    if cfg.json_mode {
                        let branches_json = ms.branches.iter().map(|b| {
                            format!(
                                "{{\"branch\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"decisive\":{}}}",
                                json_escape(&b.label), b.verdict, b.nodes, b.splits, b.ticks, format_decisive_json(&b.decisive)
                            )
                        }).collect::<Vec<_>>().join(",");
                        let diffs_json = diffs.iter().map(|(p, bt, mt, dt)| {
                            format!("{{\"pass\":\"{}\",\"baseline_ticks\":{bt},\"move_ticks\":{mt},\"delta_ticks\":{dt}}}", json_escape(p))
                        }).collect::<Vec<_>>().join(",");
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"explain\",\"move\":\"{}\",\"baseline_profile\":\"{}\",\"move_profile\":\"{}\",\"baseline_verdict\":\"{}\",\"move_verdict\":\"{}\",\"baseline_ticks\":{},\"move_ticks\":{},\"opening_ticks\":{},\"comparable\":{comparable},\"delta_ticks\":{delta},\"saved_percent\":{percent},\"baseline_decisive\":{},\"move_decisive\":{},\"branches\":[{branches_json}],\"pass_diffs\":[{diffs_json}],\"wall_ms\":{wall:.3}}}",
                            json_escape(&move_label), base_sum.profile, ms.profile, base_sum.verdict, ms.verdict,
                            base_sum.total_ticks, ms.total_ticks, ms.opening_ticks,
                            format_decisive_json(&base_sum.decisive), format_decisive_json(&ms.decisive)
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "explain {} vs autopilot({}) | base={} ({}, prof={}) -> move={} ({}, prof={}) | {comparison} | wall={:.1}ms",
                            move_label, cfg.split_rule.name(), base_sum.total_ticks, base_sum.verdict, base_sum.profile,
                            ms.total_ticks, ms.verdict, ms.profile, wall
                        );
                        let _ = writeln!(out, "  Baseline decisive: {}", format_decisive_text(&base_sum.decisive));
                        let _ = writeln!(out, "  Move     decisive: {}", format_decisive_text(&ms.decisive));
                        if !ms.branches.is_empty() {
                            let _ = writeln!(out, "  Branches:");
                            for b in &ms.branches {
                                let _ = writeln!(
                                    out,
                                    "    {:22} -> {:6} | Nodes={:4} Splits={:4} CacheTicks={:11} | decisive: {}",
                                    b.label, b.verdict, b.nodes, b.splits, b.ticks, format_decisive_text(&b.decisive)
                                );
                            }
                        }
                        let _ = writeln!(out, "  Pass cost diff (CacheTicks):");
                        for (p, bt, mt, dt) in diffs {
                            let _ = writeln!(out, "    {:16} base={:11} move={:11} delta={:+11}", p, bt, mt, dt);
                        }
                    }
                } else {
                    let mut rows: Vec<(String, u64, u64, u64)> = base_sum
                        .pass_ticks
                        .iter()
                        .map(|(p, &(c, t, d))| (p.clone(), c, t, d))
                        .collect();
                    rows.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
                    if cfg.json_mode {
                        let passes_json = rows.iter().map(|(p, c, t, d)| {
                            format!("{{\"pass\":\"{}\",\"calls\":{c},\"ticks\":{t},\"perm_deductions\":{d}}}", json_escape(p))
                        }).collect::<Vec<_>>().join(",");
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"explain\",\"move\":\"{}\",\"profile\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"decisive\":{},\"passes\":[{passes_json}],\"wall_ms\":{wall:.3}}}",
                            json_escape(&move_label), base_sum.profile, base_sum.verdict, base_sum.nodes, base_sum.splits, base_sum.total_ticks,
                            format_decisive_json(&base_sum.decisive)
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "explain {} -> {} | prof={} | Nodes={:4} Splits={:4} CacheTicks={:11} | wall={:.1}ms",
                            move_label, base_sum.verdict, base_sum.profile, base_sum.nodes, base_sum.splits, base_sum.total_ticks, wall
                        );
                        let _ = writeln!(out, "  Decisive: {}", format_decisive_text(&base_sum.decisive));
                        for (p, c, t, d) in rows {
                            let share = if base_sum.total_ticks > 0 { 100.0 * t as f64 / base_sum.total_ticks as f64 } else { 0.0 };
                            let _ = writeln!(out, "    {:16} calls={:4} ticks={:11} ({:5.1}%) perm_ded={}", p, c, t, share, d);
                        }
                    }
                }
            }
            "solo" => {
                match rest.to_ascii_lowercase().as_str() {
                    "" => {}
                    "on" | "1" | "true" => cfg.solo = true,
                    "off" | "0" | "false" => cfg.solo = false,
                    _ => {
                        emit_error(&mut out, cfg.json_mode, "solo", "Usage: solo [on|off]");
                        break 'cmd;
                    }
                }
                if cfg.json_mode {
                    let _ = writeln!(out, r#"{{"event":"solo","solo":{}}}"#, cfg.solo);
                } else {
                    let _ = writeln!(out, "solo {}", if cfg.solo { "on" } else { "off" });
                }
            }
            "autopilot" | "auto" => {
                if cfg.solo {
                    emit_error(&mut out, cfg.json_mode, &cmd, "autopilot/auto is disabled in solo mode");
                    break 'cmd;
                }
                let cur_frame = stack.last().unwrap();
                let f = &cur_frame.formula;
                let t0 = Instant::now();
                let lim = match cutoff {
                    PilotCutoff::Ticks(t) => Some(t),
                    _ => None,
                };
                let bprof = effective_profile_label(cur_frame, &cfg, false);
                let acfg = make_rfs_cfg(cur_frame, &cfg, false, lim);
                let (out_res, stats, _) = solve_rfs_parallel_obs(f, acfg, 1, None);
                let wall = t0.elapsed().as_secs_f64() * 1000.0;
                let tk = stats.work.cache_ticks();
                let verdict = match out_res {
                    SolveOutcome::Sat(_) => "SAT",
                    SolveOutcome::Unsat => "UNSAT",
                    SolveOutcome::Interrupted => if lim.is_some() { "CUTOFF" } else { "INT" },
                };
                if verdict != "CUTOFF" {
                    baselines.insert(state_key.clone(), tk);
                }
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"autopilot\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"split\":\"{}\",\"profile\":\"{bprof}\",\"wall_ms\":{:.3},\"root_leaf\":{},\"leaf\":{},\"accounting_version\":\"{}\"}}",
                        verdict, stats.nodes, stats.splits, tk, json_escape(cfg.split_rule.name()), wall, cfg.root_leaf, stats.leaf_stats.json(), crate::work::ACCOUNTING_VERSION
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "autopilot({}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        cfg.split_rule.name(), verdict, stats.nodes, stats.splits, tk, wall
                    );
                    let _ = writeln!(out, "  {}", stats.leaf_stats.summary());
                }
            }
            _ => {
                emit_error(
                    &mut out,
                    cfg.json_mode,
                    &cmd,
                    &format!("Unknown command '{cmd}'. Type 'help' for available commands."),
                );
            }
        }
        }
        if cfg.json_mode {
            let _ = writeln!(
                out,
                "{{\"event\":\"ready\",\"step\":{}}}",
                stack.len() - 1
            );
        }
    }
}

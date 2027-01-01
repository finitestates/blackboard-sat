use std::io::{self, BufRead, Write};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::fl_probe::{fl_probe_depth1_with_cands, FlProbeScratch};
use crate::lit::{
    lit_from_dimacs, lit_is_neg, lit_neg, lit_pos, lit_to_dimacs, lit_var, Formula, Lit,
};
use crate::observatory::{formula_fingerprint, json_escape, FormulaSnap, ObsLevel, Observatory};
use crate::pilot_ops::{
    add_at_least_k, add_at_most_k, add_lemma_clause, add_xor_parity, analyze_components,
    analyze_structural_cut, apply_bridge, apply_hbr_all, apply_hbr_pair, define_bva, define_ite,
    define_or_onesided, delete_clause, discover_bridges, is_autarky, resolve_clause_pair,
    BridgeResult, ComponentsReport,
};
use crate::reduce::{
    effective_binary_count, fl_passes_fss_gate_with_metric, reduce_with_config, FlFssMetric,
    LadderSpec, ReduceConfig, ReduceOutcome, DEFAULT_FL_FSS_REACH, FL_FSS_CRITICAL_ALPHA2,
};
use std::collections::{BTreeMap, BTreeSet};

use crate::rfs::{
    add_clause_to_formula, add_xor3_parity, define_and, define_or, define_xor2, resolve_var,
    restrict_formula_lits, solve_rfs_parallel_obs, substitute_equiv, RfsConfig, SplitRule,
    SubtreeFlags, MAX_LEAF_LIMIT,
};
use crate::rfs::{metered_split, split_cubes, transform_work, SplitCubes};
use crate::scheduler::SolveOutcome;
use crate::work::Work;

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
            other => Err(format!(
                "Invalid profile '{other}'. Expected auto|full|in-tree|low"
            )),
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
    Cost(u64),
    Ratio(f64),
}

impl PilotCutoff {
    pub fn parse(s: &str) -> Result<Self, String> {
        let t = s.trim().to_ascii_lowercase();
        if t == "off" || t == "none" {
            return Ok(Self::Off);
        }
        if let Some(num) = t.strip_suffix('x') {
            let r: f64 = num
                .parse()
                .map_err(|_| format!("Invalid cutoff ratio '{s}'"))?;
            if !(r.is_finite() && r > 0.0) {
                return Err(format!("Cutoff ratio must be positive: '{s}'"));
            }
            return Ok(Self::Ratio(r));
        }
        let cost: u64 = t
            .parse()
            .map_err(|_| format!("Invalid cutoff '{s}'. Use off, <cost>, or <ratio>x"))?;
        Ok(Self::Cost(cost))
    }

    pub fn resolve(self, baseline: Option<u64>) -> Option<u64> {
        match self {
            Self::Off => None,
            Self::Cost(t) => Some(t),
            Self::Ratio(r) => baseline.map(|b| ((b as f64) * r).round().max(1.0) as u64),
        }
    }

    pub fn display(self) -> String {
        match self {
            Self::Off => "off".to_string(),
            Self::Cost(t) => format!("{t}"),
            Self::Ratio(r) => format!("{r:.2}x"),
        }
    }
}

#[derive(Clone, Default)]
struct History {
    memory: memory::Memory,
    graph_node: u64,
    graph_cost: u64,
    scc_history: adaptive::Window,
    counts: BTreeMap<String, u64>,
    limits: FlightLimits,
    solver_limit: Option<u64>,
    probes: adaptive::Window,
    work: Work,
    selectors: u64,
    nodes: u64,
    bits: u32,
    samples: u32,
}

#[derive(Clone, Copy)]
pub struct FlightLimits {
    pub control: usize,
    pub compute: usize,
    sample: Option<u64>,
    max_depth: usize,
    total: Option<u64>,
}
impl Default for FlightLimits {
    fn default() -> Self {
        Self {
            control: 4096,
            compute: 262144,
            sample: None,
            max_depth: 256,
            total: None,
        }
    }
}
impl FlightLimits {
    fn budget(self, limit: Option<u64>) -> Option<u64> {
        limit.into_iter().chain(self.total).min()
    }
    fn stop(self, limit: Option<u64>, solver: u64, selectors: u64) -> Option<&'static str> {
        let cap = self.budget(limit)?;
        if cap != 0 && solver.saturating_add(selectors) <= cap {
            return None;
        }
        Some(if self.total == Some(cap) {
            "total_cutoff"
        } else if limit == Some(cap) {
            "cutoff"
        } else {
            "cutoff"
        })
    }
    fn solver_limit(self, limit: Option<u64>, selectors: u64) -> Option<u64> {
        self.budget(limit).map(|v| v.saturating_sub(selectors))
    }
}

#[derive(Clone)]
pub struct PilotConfig {
    /// Shared allowance for one completed child return.
    pub hook_fuel: usize,
    /// Maximum simultaneously live interpreter slots.
    pub live_slots: usize,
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
    pub cutoff_cost: Option<u64>,
    pub split_rule: SplitRule,
    pub ladder: Option<LadderSpec>,
    pub solo: bool,
}

impl Default for PilotConfig {
    fn default() -> Self {
        Self {
            flight: Default::default(),
            hook_fuel: 65_536,
            live_slots: 262_144,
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
            cutoff_cost: None,
            split_rule: SplitRule::SpCube4,
            ladder: None,
            solo: false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CubeCover {
    Exact,
    Imperfect {
        missing: usize,
        overlap: usize,
        total: usize,
    },
    TooWide {
        num_vars: usize,
    },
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
        return CubeCover::Imperfect {
            missing: 1,
            overlap: 0,
            total: 1,
        };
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
        CubeCover::Imperfect {
            missing,
            overlap,
            total,
        }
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
            Self::Planned {
                parent,
                rule,
                cubes,
                skip,
                base,
            } => {
                for (i, cube) in cubes {
                    if *skip == Some(i) {
                        *skip = None;
                        continue;
                    }
                    if let Some(f) = restrict_formula_lits(parent, &cube) {
                        let mut work = *base;
                        work += transform_work(parent, Some(&f));
                        return Some((
                            format!("{}:b{i}{}", rule.name(), format_cube(&cube)),
                            f,
                            work,
                        ));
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
            Self::Planned {
                rule, cubes, skip, ..
            } => {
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

fn active_in_tree_flags(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    is_child: bool,
) -> Option<SubtreeFlags> {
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
    max_solver_cost: Option<u64>,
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
        max_solver_cost,
    }
}

fn make_reduce_cfg(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    pass_name: &str,
) -> Result<ReduceConfig, String> {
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
        let l = LadderSpec::parse(ladder_str)
            .map_err(|e| format!("Invalid pass '{pass_name}': {e}"))?;
        Ok(base
            .with_ladder(l)
            .with_fl_fss_reach(None)
            .with_fl_fss_metric(cfg.fl_fss_metric))
    }
}

fn formula_metrics(
    f: &Formula,
    reach: Option<f64>,
    metric: FlFssMetric,
) -> (FormulaSnap, f64, f64, f64, bool, f64) {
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
        CubeCover::Imperfect {
            missing,
            overlap,
            total,
        } => {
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
            "{{\"label\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{}}}",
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

// Capture command outcomes before rendering them in either output format.
struct PilotOutput<W> {
    writer: W,
    failed: bool,
    last_eval: Option<&'static str>,
}

impl<W: Write> Write for PilotOutput<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.writer.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }
}

fn emit_error<W: Write>(out: &mut PilotOutput<W>, json_mode: bool, cmd: &str, msg: &str) {
    out.failed = true;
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

fn top_degree_vars(
    f: &impl crate::reversible::BoardView,
    k: usize,
) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let mut deg = vec![0usize; f.num_vars() + 1];
    let mut bdeg = vec![0usize; f.num_vars() + 1];
    for &u in f.separate_units() {
        let v = lit_var(u);
        if v <= f.num_vars() {
            deg[v] += 1;
        }
    }
    for cid in 0..f.indexed_count() {
        let cl = f.indexed_clause(cid);
        let is_bin = cl.len() == 2;
        for &l in cl {
            let v = lit_var(l);
            deg[v] += 1;
            if is_bin {
                bdeg[v] += 1;
            }
        }
    }
    let mut vars: Vec<usize> = (1..=f.num_vars()).filter(|&v| deg[v] > 0).collect();
    vars.sort_by(|&a, &b| (deg[b], bdeg[b]).cmp(&(deg[a], bdeg[a])));
    vars.truncate(k);
    (vars, deg, bdeg)
}

fn parse_assumptions(spec: &str, f: &Formula) -> Result<Vec<Lit>, String> {
    Ok(policy_assumptions(spec, f)?)
}

fn policy_assumptions(spec: &str, f: &Formula) -> Result<Vec<Lit>, StepError> {
    let mut active = vec![false; f.num_vars + 1];
    for &l in f.unit_lits.iter().chain(&f.lit_slab) {
        active[lit_var(l)] = true;
    }
    checked_assumptions(&active, spec, f)
}
fn checked_assumptions(active: &[bool], spec: &str, f: &Formula) -> Result<Vec<Lit>, StepError> {
    let lits = policy_lits(spec, f.num_vars)?;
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
        let d: i32 = tok.parse().map_err(|_| format!("Invalid literal: {tok}"))?;
        if d == 0 {
            return Err("Literal cannot be 0".into());
        }
        if d == i32::MIN {
            return Err("Invalid literal magnitude".into());
        }
        let l = lit_from_dimacs(d);
        if lit_var(l) == 0 || lit_var(l) > num_vars {
            return Err(StepError::Target(
                "out_of_range",
                format!("Literal {d} out of range 1..={num_vars}"),
            ));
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
    cost: u64,
}

impl ResidualSummary {
    fn of(f: &Formula, depth: usize, cost: u64) -> Self {
        let s = FormulaSnap::of(f);
        let mut max_len = 0usize;
        for cid in 0..f.num_clauses() {
            max_len = max_len.max(f.clause(cid).len());
        }
        Self {
            vars: s.vars,
            clauses: s.clauses,
            lits: s.lits,
            bins: s.bins,
            max_len,
            depth,
            cost,
        }
    }

    fn json(&self) -> String {
        format!(
            r#"{{"vars":{},"clauses":{},"lits":{},"bins":{},"max_len":{},"depth":{},"cost":{}}}"#,
            self.vars, self.clauses, self.lits, self.bins, self.max_len, self.depth, self.cost
        )
    }

    fn summary(&self) -> String {
        format!(
            "residual vars={} clauses={} lits={} bins={} max_len={} depth={} cost={}",
            self.vars, self.clauses, self.lits, self.bins, self.max_len, self.depth, self.cost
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
    fn cost(&self) -> u64 {
        let mut total = self.opening;
        total += self.downstream;
        total.cost()
    }

    fn verdict(&self) -> &'static str {
        if self.stopped {
            if matches!(
                self.stop_reason,
                Some("max_depth" | "control_fuel" | "compute_fuel")
            ) {
                "STOPPED"
            } else {
                "CUTOFF"
            }
        } else if self.sat {
            "SAT"
        } else if self.incomplete {
            "INCOMPLETE"
        } else if self.partial_cover {
            "PARTIAL"
        } else {
            "UNSAT"
        }
    }

    fn details(&self) -> String {
        let mv = self.opening.cost();
        let down = self.cost().saturating_sub(mv);
        let logical = if self.sat {
            "SAT"
        } else if self.stopped || self.partial_cover || self.incomplete {
            "UNKNOWN"
        } else {
            "UNSAT"
        };
        let complete = !self.stopped && !self.incomplete;
        let mut out = format!("\"move_cost\":{mv},\"downstream_cost\":{down},\"complete\":{complete},\"logical_verdict\":\"{logical}\"");
        if self.incomplete {
            out.push_str(&format!(
                ",\"incomplete\":true,\"open_branches\":{}",
                self.open_branches
            ));
        }
        if let Some(reason) = self.stop_reason {
            out.push_str(&format!(",\"stop_reason\":\"{}\"", json_escape(reason)));
        }
        if let Some(ref res) = self.residual {
            out.push_str(&format!(",\"residual\":{}", res.json()));
        }
        out.push_str(&format!(
            r#","leaf":{},"accounting_version":"{}""#,
            self.leaf.json(),
            crate::work::ACCOUNTING_VERSION
        ));
        out
    }

    fn solve(&mut self, f: &Formula, mut cfg: RfsConfig) -> (&'static str, u64, u64) {
        if let Some(limit) = cfg.max_solver_cost {
            cfg.max_solver_cost = Some(limit.saturating_sub(self.cost()));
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
    let mut score = Score {
        opening,
        ..Score::default()
    };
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
    let mut score = Score {
        opening,
        all_branches: eval_all,
        ..Score::default()
    };
    let mut branches = branches.into_iter();
    loop {
        if branches.size_hint().1 == Some(0) {
            break;
        }
        let before = score.cost();
        if cfg.max_solver_cost.is_some_and(|lim| before >= lim) {
            score.stopped = true;
            break;
        }
        let Some((label, child)) = branches.next() else {
            break;
        };
        score.opening += transform_work(parent, child.as_ref());
        let (verdict, n, sp) = match child {
            None => ("UNSAT(imm)", 0, 0),
            Some(f) => score.solve(&f, cfg),
        };
        let cost = score.cost().saturating_sub(before);
        score.branches.push((label, verdict.into(), n, sp, cost));
        if score.stopped || (score.sat && !eval_all) {
            break;
        }
    }
    score.partial_cover = score.branches.is_empty();
    score
}

mod adaptive;
mod diff;
mod explain;
mod flight;
pub mod harness;
mod memory;
mod params;
mod program;
#[cfg(test)]
pub(crate) use program::reversible::transaction_trace;
pub use program::reversible::{Evaluation, PolicyError, ReversiblePilot};
mod repl;
mod search;
mod selectors;
mod steps;
mod symmetry;
pub(crate) mod trace;

use diff::*;
use explain::*;
use selectors::*;
use steps::*;

enum SeqStepOutcome {
    Next(Formula, Work, String),
    Terminal(&'static str, Work, String),
}

#[derive(Clone)]
struct Checkpoint {
    replay: u64,
    initial: memory::Memory,
    summary: FrontierSummary,
    hash: String,
    depth: usize,
    flags: SubtreeFlags,
    config: PilotConfig,
    macros: program::Macros,
    body: String,
    root: Option<program::Program>,
    frontier: Option<Box<search::Search>>,
    cost: u64,
    selectors: u64,
    solver_budget: Option<u64>,
    selector_ns: u128,
    wall_ns: u128,
}

#[derive(Default, Clone)]
struct FrontierSummary {
    completed: u64,
    siblings: usize,
    depth: usize,
    min_vars: usize,
    max_vars: usize,
    unknown: usize,
    coverage: f64,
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

pub use repl::{run_pilot_io, run_pilot_io_with_status};

thread_local! {
    // Keep an emergency message outside the user-controlled pool. The first
    // successful check reserves it, a refusal transfers it to the caller.
    static STORAGE_ERROR: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
    static SLOT_PEAK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Reset per-thread diagnostic counters without affecting policy admission.
pub fn reset_slot_peak() {
    SLOT_PEAK.set(0);
}
pub fn slot_peak() -> usize {
    SLOT_PEAK.get()
}

fn reserve_slots(request: usize, limit: usize) -> Result<(), String> {
    STORAGE_ERROR.with(|slot| -> Result<(), String> {
        use std::fmt::Write;
        let mut buffer = slot.borrow_mut();
        if buffer.capacity() < 256 {
            buffer
                .try_reserve_exact(256)
                .map_err(|_| "Diagnostic allocation failed")?;
        }
        if request > limit {
            let _ = write!(
                buffer,
                "Interpreter storage requested {request} slots, available {limit}"
            );
            return Err(std::mem::take(&mut *buffer));
        }
        Ok(())
    })?;
    SLOT_PEAK.set(SLOT_PEAK.get().max(request));
    Ok(())
}

// Temporary expansions share the single-command byte limit. Append in
// place so a repeated tuple never materializes a vector of decimal strings.
fn append_source(out: &mut String, part: &str, word: bool) -> Result<(), String> {
    let space = word && !out.is_empty();
    let extra = part.len().saturating_add(usize::from(space));
    let requested = out.len().saturating_add(extra);
    if requested > 1_048_576 {
        return Err(format!(
            "Expansion storage requested {requested} bytes, available 1048576"
        ));
    }
    out.try_reserve(extra)
        .map_err(|_| "Expansion allocation failed")?;
    if space {
        out.push(' ')
    }
    out.push_str(part);
    Ok(())
}

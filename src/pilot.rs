use std::io::{self, BufRead, Write};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_from_dimacs, lit_is_neg, lit_neg, lit_pos, lit_to_dimacs, lit_var, Formula, Lit};
use crate::observatory::{formula_fingerprint, json_escape, FormulaSnap, ObsLevel, Observatory};
use crate::reduce::{
    fl_passes_fss_gate, reduce_with_config, LadderSpec, ReduceConfig, ReduceOutcome,
    DEFAULT_FL_FSS_REACH, FL_FSS_CRITICAL_ALPHA2,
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

pub struct PilotConfig {
    pub leaf_limit: usize,
    pub fl_fss_reach: Option<f64>,
    pub json_mode: bool,
    pub eval_all_branches: bool,
    pub start_label: String,
    pub start_depth: usize,
    pub start_flags: SubtreeFlags,
    pub profile_mode: PilotProfileMode,
    pub cutoff_ticks: Option<u64>,
    pub split_rule: SplitRule,
    pub ladder: Option<LadderSpec>,
}

impl Default for PilotConfig {
    fn default() -> Self {
        Self {
            leaf_limit: 14,
            fl_fss_reach: Some(DEFAULT_FL_FSS_REACH),
            json_mode: false,
            eval_all_branches: false,
            start_label: "root".to_string(),
            start_depth: 0,
            start_flags: SubtreeFlags::default(),
            profile_mode: PilotProfileMode::Auto,
            cutoff_ticks: None,
            split_rule: SplitRule::SpCube4,
            ladder: None,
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
        trace_depth: None,
        ladder: cfg.ladder.clone(),
        split_rule: cfg.split_rule,
        fl_fss_reach: cfg.fl_fss_reach,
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
        let mut rcfg = base.with_fl_fss_reach(cfg.fl_fss_reach);
        if let Some(ref l) = cfg.ladder {
            rcfg = rcfg.with_ladder(l.clone());
        }
        Ok(rcfg)
    } else {
        let ladder_str = if pass_name == "t0" { "none" } else { pass_name };
        let l = LadderSpec::parse(ladder_str).map_err(|e| format!("Invalid pass '{pass_name}': {e}"))?;
        Ok(base.with_ladder(l).with_fl_fss_reach(None))
    }
}

fn formula_metrics(f: &Formula, reach: Option<f64>) -> (FormulaSnap, f64, f64, f64, bool) {
    let snap = FormulaSnap::of(f);
    let n = snap.vars.max(1) as f64;
    let a_tot = snap.clauses as f64 / n;
    let a2 = snap.bins as f64 / n;
    let deficit = FL_FSS_CRITICAL_ALPHA2 * (snap.vars as f64) - (snap.bins as f64);
    let fl_open = fl_passes_fss_gate(f, reach);
    (snap, a_tot, a2, deficit, fl_open)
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

fn parse_lits_in_range(spec: &str, num_vars: usize) -> Result<Vec<Lit>, String> {
    let mut lits = Vec::new();
    for tok in spec.split_whitespace() {
        let d: i32 = tok
            .parse()
            .map_err(|_| format!("Invalid literal: {tok}"))?;
        if d == 0 {
            return Err("Literal cannot be 0".to_string());
        }
        let l = lit_from_dimacs(d);
        if lit_var(l) == 0 || lit_var(l) > num_vars {
            return Err(format!("Literal {d} out of range 1..={num_vars}"));
        }
        lits.push(l);
    }
    if lits.is_empty() {
        return Err("No literals provided".to_string());
    }
    Ok(lits)
}

fn run_t0_probe(f: &Formula, lits: &[Lit]) -> (String, Option<Formula>, u64) {
    let Some(restricted) = restrict_formula_lits(f, lits) else {
        return ("UNSAT(restrict)".to_string(), None, transform_work(f, None).cache_ticks());
    };
    let bb = Arc::new(GlobalBlackboard::new(restricted.num_vars));
    let rcfg = ReduceConfig::full()
        .with_ladder(LadderSpec::parse("none").unwrap())
        .with_fl_fss_reach(None);
    let (outcome, rstats) = reduce_with_config(&restricted, &bb, rcfg);
    let mut work = transform_work(f, Some(&restricted));
    work += rstats.work;
    let ticks = work.cache_ticks();
    match outcome {
        ReduceOutcome::Unsat => ("UNSAT(t0)".to_string(), None, ticks),
        ReduceOutcome::Sat(_) => ("SAT(t0)".to_string(), None, ticks),
        ReduceOutcome::Reduced(rf, _) => ("UNDECIDED".to_string(), Some(rf), ticks),
    }
}

type BranchRow = (String, String, u64, u64, u64);

#[derive(Default)]
struct Score {
    nodes: u64,
    splits: u64,
    opening: Work,
    downstream: Work,
    sat: bool,
    stopped: bool,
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
        if self.stopped { "CUTOFF" }
        else if self.sat { "SAT" }
        else if self.partial_cover { "PARTIAL" }
        else { "UNSAT" }
    }

    fn details(&self) -> String {
        let mv = self.opening.cache_ticks();
        // Assign the final partial cache-line carry to the downstream cost.
        let down = self.ticks().saturating_sub(mv);
        let logical = if self.sat { "SAT" }
            else if self.stopped || self.partial_cover { "UNKNOWN" }
            else { "UNSAT" };
        format!("\"move_ticks\":{mv},\"downstream_ticks\":{down},\"complete\":{},\"logical_verdict\":\"{logical}\"", !self.stopped)
    }

    fn solve(&mut self, f: &Formula, mut cfg: RfsConfig) -> (&'static str, u64, u64) {
        if let Some(limit) = cfg.max_cache_ticks {
            cfg.max_cache_ticks = Some(limit.saturating_sub(self.ticks()));
        }
        let (out, stats, _) = solve_rfs_parallel_obs(f, cfg, 1, None);
        self.nodes += stats.nodes;
        self.splits += stats.splits;
        self.downstream += stats.work;
        let verdict = match out {
            SolveOutcome::Sat(_) => {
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
    Clause(Vec<Lit>),
    DefOr(Lit, Lit),
    DefAnd(Lit, Lit),
    DefXor(usize, usize),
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
    let is_branching = matches!(
        mv,
        ExplainMove::Split(_)
            | ExplainMove::Var(_)
            | ExplainMove::Eq(..)
            | ExplainMove::Xor3(..)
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

    let mut partials: Vec<PartialXor3> = Vec::new();
    for (vs, bits) in groups3 {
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

fn discover_wave(f: &Formula, k: usize, reach: Option<f64>) -> Vec<WaveEntry> {
    let (sn0, _, _, def0, _) = formula_metrics(f, reach);
    let cand_vars = (k * 2).clamp(12, 32);
    let (vars, _, _) = top_degree_vars(f, cand_vars);
    let mut entries = Vec::with_capacity(vars.len() * 2);

    for v in vars {
        for &l in &[lit_pos(v), lit_neg(lit_pos(v))] {
            let (status, maybe_rf, ticks) = run_t0_probe(f, &[l]);
            let dlit = lit_to_dimacs(l);
            match maybe_rf {
                Some(rf) => {
                    let (sn1, _, _, def1, fl_open) = formula_metrics(&rf, reach);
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

fn discover_wave_vars(f: &Formula, k: usize, reach: Option<f64>) -> Vec<WaveVarEntry> {
    let (_, _, _, def0, _) = formula_metrics(f, reach);
    let cand_vars = (k * 2).clamp(12, 32);
    let (vars, _, _) = top_degree_vars(f, cand_vars);
    let mut entries = Vec::with_capacity(vars.len());

    for v in vars {
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        let (st_p, rf_p, tk_p) = run_t0_probe(f, &[lp]);
        let (st_n, rf_n, tk_n) = run_t0_probe(f, &[ln]);
        let (pos_def, pos_open) = match rf_p {
            Some(rf) => {
                let (_, _, _, d, op) = formula_metrics(&rf, reach);
                (d, op)
            }
            None => (-9999.0, true),
        };
        let (neg_def, neg_open) = match rf_n {
            Some(rf) => {
                let (_, _, _, d, op) = formula_metrics(&rf, reach);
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
            ticks: tk_p + tk_n,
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

fn discover_er_previews(f: &Formula, k: usize, reach: Option<f64>) -> Vec<ErPreviewEntry> {
    let (sn0, _, _, def0, _) = formula_metrics(f, reach);
    let (co_pairs, _) = discover_pairs(f, k);
    let mut out = Vec::new();
    for cp in co_pairs {
        let l1 = lit_from_dimacs(cp.dom_l1);
        let l2 = lit_from_dimacs(cp.dom_l2);
        if let Some((nf, _z, rew)) = define_or(f, l1, l2) {
            let (sn1, _, _, def1, fl_open) = formula_metrics(&nf, reach);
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
            let (sn1, _, _, def1, fl_open) = formula_metrics(&nf, reach);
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

fn write_status<W: Write>(out: &mut W, frame: &PilotFrame, depth: usize, cfg: &PilotConfig) {
    let f = &frame.formula;
    let (snap, a_tot, a2, deficit, fl_open) = formula_metrics(f, cfg.fl_fss_reach);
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
            "{{\"event\":\"status\",\"step\":{},\"depth\":{},\"profile\":\"{}\",\"label\":\"{}\",\"hash\":\"{}\",\"n\":{},\"m\":{},\"m2\":{},\"m3\":{},\"lits\":{},\"a_tot\":{:.4},\"a2\":{:.4},\"p\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\",\"cum_ticks\":{},\"siblings\":{}}}",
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
            frame.siblings.len()
        );
    } else {
        let _ = writeln!(
            out,
            "[step {} | {} | prof={} | hash={}] n={} m={} (m2={}, m3={}) | a_tot={:.3} a2={:.3} p={:.3} | fss_deficit={:.1} (fl={}) | cum_ticks={} | siblings={}",
            depth,
            frame.label,
            prof,
            &fh[..12],
            snap.vars,
            snap.clauses,
            snap.bins,
            m_long,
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

fn compute_diff_metrics(f: &Formula, reach: Option<f64>) -> DiffMetrics {
    let (snap, _, _, fss_deficit, fl_open) = formula_metrics(f, reach);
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

fn compute_formula_diff(base: &Formula, cur: &Formula, fl_reach: Option<f64>) -> FormulaDiff {
    let m_base = compute_diff_metrics(base, fl_reach);
    let m_cur = compute_diff_metrics(cur, fl_reach);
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
         status                       Show wavefront metrics (n, m, m2, a2, FSS deficit, fl gate)\n  \
         cands [K]                    Show built-in splitter choices + top-K vars with +/- T0 previews\n  \
         inspect <var>                Show binary neighbors and long clauses touching +<var> / -<var>\n  \
         pairs [K]                    Discover top-K 3-clause co-occurring pairs & binary-bridge (Zykov) pairs\n  \
         motifs [K]                   Discover partial XOR3 triples (with missing clauses) & BIG triangles/diamonds\n  \
         wave [--balanced] [K]        Rank top literals (or balanced vars with --balanced) by T0 fss_deficit drop\n  \
         wave-vars [K]                Balanced cliff-crosser ranking: min max(def(+v), def(-v)) + both_open\n  \
         preview-er [K]               Dry-run ER preview (def-or/def-xor): rewritten clauses, dm2, d_fss_deficit\n  \
         probe <lit1> [lit2 ...]      Dry-run restricting by literals + T0 (no state change)\n  \
         pass <name>                  Apply one pass (t0|oneway_fl|fl|fl1|dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full)\n  \
         def-or <l1> <l2>             Commit ER Tseitin def z <-> (l1 v l2) and rewrite clauses\n  \
         def-and <l1> <l2>            Commit ER Tseitin def z <-> (l1 /\\ l2) and rewrite (~l1 v ~l2) clauses\n  \
         def-xor <v1> <v2>            Commit ER Tseitin def z <-> (v1 ^ v2) and compress XOR-pair clauses\n  \
         resolve <v> [max_res]        Commit manual single-variable Davis-Putnam / BVE elimination of <v>\n  \
         split <rule> [idx]           Commit a built-in SplitRule (sp-cube4|sp-tau4|up-big|big-ms|...) and enter branch idx\n  \
         branch <c1> | <c2> ...       Commit manual cubes (e.g. 'branch 12 17 | 12 -17 | -12')\n  \
         eqsplit <v1> <v2>            Commit manual equivalence/parity cut (v2 := +v1 | v2 := -v1)\n  \
         xorsplit <v1> <v2> <v3>      Commit 3-var XOR parity partition (v1^v2^v3==0 | v1^v2^v3==1)\n  \
         clausesplit <l1> [l2 ...]    Commit semantic clause cut (F /\\ (l1 v ... v lk) | F[~l1 ... ~lk])\n  \
         next                         Switch to next saved sibling branch on current frame\n  \
         ascend                       Walk up to nearest ancestor with remaining siblings and enter its next sibling\n  \
         path                         Show full ancestry stack from root to current frame\n  \
         siblings                     Show explored and remaining sibling branches on current frame\n  \
         diff [bookmark]              Structural diff vs bookmark (or previous step): bins, vars, equivs, shortened, XOR3\n  \
         eval-pass <name>             Counterfactual: pass <name> + autopilot (reports pass + downstream CacheTicks)\n  \
         eval-def-or <l1> <l2>        Counterfactual: ER Tseitin z <-> (l1 v l2) + autopilot\n  \
         eval-def-and <l1> <l2>       Counterfactual: ER Tseitin z <-> (l1 /\\ l2) + autopilot\n  \
         eval-def-xor <v1> <v2>       Counterfactual: ER Tseitin z <-> (v1 ^ v2) + autopilot\n  \
         eval-resolve <v> [max_res]   Counterfactual: manual BVE resolve <v> + autopilot\n  \
         eval-split <rule>            Counterfactual: autopilot branches of <rule> and report total CacheTicks\n  \
         eval-var <v>                 Counterfactual: autopilot 2-way split (+v | -v)\n  \
         eval-eq <v1> <v2>            Counterfactual: autopilot 2-var parity cut (v2 := +v1 | v2 := -v1)\n  \
         eval-xor3 <v1> <v2> <v3>     Counterfactual: autopilot 3-var XOR parity cut (even | odd)\n  \
         eval-clause <l1> [l2 ...]    Counterfactual: autopilot semantic clause cut (F /\\ C | F[~C])\n  \
         eval-branch <c1> | <c2>..    Counterfactual: autopilot manual disjoint cubes\n  \
         eval-all [on|off]            Toggle evaluating ALL branches on SAT (disables short-circuit bias)\n  \
         profile [auto|full|in-tree|low] Show/set reduction profile (auto=faithful root/in-tree)\n  \
         cutoff [off|<ticks>|<R>x]    Show/set CacheTicks cutoff for eval-*/sweep counterfactuals\n  \
         sweep [K]                    Batch counterfactual: rank autopilot, built-in splitters & top-K vars\n  \
         sweep-ops [K]                Broad operator discovery sweep: vars + eq/clause/xor3/def-or/def-xor\n  \
         explain [auto|<rank>|<op>]   Pass-cost & decisive-pass breakdown (compare sweep rank #<N> vs autopilot)\n  \
         apply <rank> [branch_idx]    Commit ranked move #<N> from last sweep/sweep-ops directly\n  \
         autopilot                    Finish current formula with default v36 solver and report CacheTicks\n  \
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
    let mut last_baseline: Option<(String, u64)> = None;
    let mut last_sweep: Option<(String, Vec<(String, ExplainMove)>)> = None;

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

        let cmd_start = Instant::now();
        'cmd: {
        let cur_hash12 = formula_fingerprint(&stack.last().unwrap().formula)[..12].to_string();
        let active_baseline: Option<(String, u64)> = baselines
            .get(&cur_hash12)
            .copied()
            .map(|t| (cur_hash12.clone(), t))
            .or_else(|| last_baseline.clone());
        let active_baseline_ticks = active_baseline.as_ref().map(|(_, t)| *t);
        if matches!(cmd.as_str(), "eval-pass" | "eval-resolve" | "eval-def-xor" | "eval-def-and" | "eval-def-or")
            && cutoff.resolve(active_baseline_ticks) == Some(0)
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
                        "commands: status, cands, inspect, pairs, motifs, wave, wave-vars, preview-er, probe, pass, def-or, def-and, def-xor, resolve, split, branch, eqsplit, xorsplit, clausesplit, next, ascend, path, siblings, diff, eval-pass, eval-def-or, eval-def-and, eval-def-xor, eval-resolve, eval-split, eval-var, eval-eq, eval-xor3, eval-clause, eval-branch, eval-all, profile, cutoff, sweep, sweep-ops, explain, apply, autopilot, undo, mark, goto, marks, save, help, quit",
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
                        let m = compute_diff_metrics(&fr.formula, cfg.fl_fss_reach);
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
                        let m = compute_diff_metrics(&fr.formula, cfg.fl_fss_reach);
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
                let d = compute_formula_diff(&base_frame.formula, &cur_frame.formula, cfg.fl_fss_reach);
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
                if shash != &cur_hash12 {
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
                let mut pos_long_cls: Vec<Vec<i32>> = Vec::new();
                let mut neg_long_cls: Vec<Vec<i32>> = Vec::new();
                for cid in 0..f.num_clauses() {
                    let cl = f.clause(cid);
                    for &l in cl {
                        if lit_var(l) == v {
                            if cl.len() == 2 {
                                let other = if cl[0] == l { cl[1] } else { cl[0] };
                                if lit_is_neg(l) {
                                    neg_bins.push(lit_to_dimacs(other));
                                } else {
                                    pos_bins.push(lit_to_dimacs(other));
                                }
                            } else {
                                let dcl: Vec<i32> = cl.iter().map(|&x| lit_to_dimacs(x)).collect();
                                if lit_is_neg(l) {
                                    neg_long_cls.push(dcl);
                                } else {
                                    pos_long_cls.push(dcl);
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
                        "{{\"event\":\"inspect\",\"var\":{},\"pos_bins\":{},\"pos_long\":{},\"pos_clauses\":{},\"neg_bins\":{},\"neg_long\":{},\"neg_clauses\":{}}}",
                        v,
                        json_i32s(&pos_bins),
                        pos_long_cls.len(),
                        fmt_cls(&pos_long_cls),
                        json_i32s(&neg_bins),
                        neg_long_cls.len(),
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
                        let _ = writeln!(out, "  +{v} long ({}/{}): {:?}", show, pos_long_cls.len(), &pos_long_cls[..show]);
                    }
                    if !neg_long_cls.is_empty() {
                        let show = neg_long_cls.len().min(16);
                        let _ = writeln!(out, "  -{v} long ({}/{}): {:?}", show, neg_long_cls.len(), &neg_long_cls[..show]);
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
                                    let (s, _, a2, def, fl_o) = formula_metrics(rf, cfg.fl_fss_reach);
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
                                let (sn_p, _, a2_p, def_p, _) = formula_metrics(rf, cfg.fl_fss_reach);
                                format!("n={} m2={} a2={:.3} def={:.1}", sn_p.vars, sn_p.bins, a2_p, def_p)
                            }
                            None => sp,
                        };
                        let n_desc = match fn_ {
                            Some(ref rf) => {
                                let (sn_n, _, a2_n, def_n, _) = formula_metrics(rf, cfg.fl_fss_reach);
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
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "probe", &e);
                        break 'cmd;
                    }
                };
                let (sn0, _, a2_0, _, _) = formula_metrics(f, cfg.fl_fss_reach);
                let (status, maybe_rf, ticks) = run_t0_probe(f, &lits);
                match maybe_rf {
                    Some(rf) => {
                        let (sn1, _, a2_1, def1, fl_open) = formula_metrics(&rf, cfg.fl_fss_reach);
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
                let (sn0, _, a2_0, _, _) = formula_metrics(f, cfg.fl_fss_reach);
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
                        let (sn1, _, a2_1, _, _) = formula_metrics(&rf, cfg.fl_fss_reach);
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
                if toks.len() != 3 {
                    emit_error(&mut out, cfg.json_mode, "xorsplit", "Usage: xorsplit <v1> <v2> <v3>");
                    break 'cmd;
                }
                let (Ok(v1), Ok(v2), Ok(v3)) = (
                    toks[0].parse::<usize>(),
                    toks[1].parse::<usize>(),
                    toks[2].parse::<usize>(),
                ) else {
                    emit_error(&mut out, cfg.json_mode, "xorsplit", "Usage: xorsplit <v1> <v2> <v3>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v3 == 0 || v1 > f.num_vars || v2 > f.num_vars || v3 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "xorsplit",
                        &format!("Variables ({v1}, {v2}, {v3}) out of range 1..={}", f.num_vars),
                    );
                    break 'cmd;
                }
                if v1 == v2 || v1 == v3 || v2 == v3 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "xorsplit",
                        &format!("xorsplit requires three distinct variables (got {v1}, {v2}, {v3})"),
                    );
                    break 'cmd;
                }
                let f_even = add_xor3_parity(f, v1, v2, v3, false);
                let f_odd = add_xor3_parity(f, v1, v2, v3, true);
                let mut sibs = Vec::new();
                if let Some(sf) = f_odd {
                    let mut sib_work = stack.last().unwrap().work;
                    sib_work += transform_work(f, Some(&sf));
                    sibs.push((format!("xor3({v1}^{v2}^{v3}==1)"), sf, sib_work));
                }
                match f_even {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "xorsplit",
                            &format!("Branch xor3({v1}^{v2}^{v3}==0) immediately UNSAT!"),
                        );
                    }
                    Some(cf) => {
                        let mut work = stack.last().unwrap().work;
                        work += transform_work(f, Some(&cf));
                        let lbl = format!("xor3({v1}^{v2}^{v3}==0)");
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
                let Ok(v) = rest.parse::<usize>() else {
                    emit_error(&mut out, cfg.json_mode, "eval-var", "Usage: eval-var <v>");
                    break 'cmd;
                };
                let f = &stack.last().unwrap().formula;
                if v == 0 || v > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-var",
                        &format!("Variable {v} out of range 1..={}", f.num_vars),
                    );
                    break 'cmd;
                }
                let lp = lit_pos(v);
                let ln = lit_neg(lp);
                let branches = [true, false].into_iter().map(|first| if first {
                    (format!("[+{v}]"), restrict_formula_lits(f, &[lp]))
                } else {
                    (format!("[-{v}]"), restrict_formula_lits(f, &[ln]))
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
                        "{{\"event\":\"eval_var\",\"var\":{},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},{details},\"wall_ms\":{:.3},\"branches\":{}}}",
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
                    baselines.insert(cur_hash12.clone(), t);
                    last_baseline = Some((cur_hash12.clone(), t));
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
                last_sweep = Some((cur_hash12.clone(), ranked_moves));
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
                let entries = discover_wave_vars(f, k, cfg.fl_fss_reach);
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
                let entries = discover_wave_vars(f, k, cfg.fl_fss_reach);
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
                let entries = discover_er_previews(f, k, cfg.fl_fss_reach);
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
            "profile" => {
                if !rest.is_empty() {
                    match PilotProfileMode::parse(rest) {
                        Ok(m) => cfg.profile_mode = m,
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
                let base_hash = active_baseline.as_ref().map(|(h, _)| h.as_str());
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
                let entries = discover_wave(f, k, cfg.fl_fss_reach);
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
                    baselines.insert(cur_hash12.clone(), t);
                    last_baseline = Some((cur_hash12.clone(), t));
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
                last_sweep = Some((cur_hash12.clone(), ranked_moves));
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
                    if shash != &cur_hash12 {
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
                        "def-or" | "def-and" => match parse_lits_in_range(op_rest, f.num_vars) {
                            Ok(lits) if lits.len() == 2 => {
                                let mv = if op == "def-and" { ExplainMove::DefAnd(lits[0], lits[1]) } else { ExplainMove::DefOr(lits[0], lits[1]) };
                                (format!("{op}{}", format_cube(&lits)), mv)
                            }
                            _ => { emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain def-or|def-and <l1> <l2>"); break 'cmd; }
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
                            emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain [auto|<rank>|clause|var|split|eq|xor3|def-or|def-and|def-xor|resolve ...]");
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
                    let delta_tot = ms.total_ticks as i128 - base_sum.total_ticks as i128;
                    let saved_pct = if base_sum.total_ticks > 0 {
                        100.0 * (base_sum.total_ticks as f64 - ms.total_ticks as f64) / (base_sum.total_ticks as f64)
                    } else {
                        0.0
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
                            "{{\"event\":\"explain\",\"move\":\"{}\",\"baseline_profile\":\"{}\",\"move_profile\":\"{}\",\"baseline_verdict\":\"{}\",\"move_verdict\":\"{}\",\"baseline_ticks\":{},\"move_ticks\":{},\"opening_ticks\":{},\"delta_ticks\":{delta_tot},\"saved_percent\":{saved_pct:.2},\"baseline_decisive\":{},\"move_decisive\":{},\"branches\":[{branches_json}],\"pass_diffs\":[{diffs_json}],\"wall_ms\":{wall:.3}}}",
                            json_escape(&move_label), base_sum.profile, ms.profile, base_sum.verdict, ms.verdict,
                            base_sum.total_ticks, ms.total_ticks, ms.opening_ticks,
                            format_decisive_json(&base_sum.decisive), format_decisive_json(&ms.decisive)
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "explain {} vs autopilot({}) | base={} ({}, prof={}) -> move={} ({}, prof={}) | delta={:+} ({:+.2}% saved) | wall={:.1}ms",
                            move_label, cfg.split_rule.name(), base_sum.total_ticks, base_sum.verdict, base_sum.profile,
                            ms.total_ticks, ms.verdict, ms.profile, delta_tot, saved_pct, wall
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
            "autopilot" | "auto" => {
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
                    baselines.insert(cur_hash12.clone(), tk);
                    last_baseline = Some((cur_hash12.clone(), tk));
                }
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"autopilot\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"split\":\"{}\",\"profile\":\"{bprof}\",\"wall_ms\":{:.3}}}",
                        verdict, stats.nodes, stats.splits, tk, json_escape(cfg.split_rule.name()), wall
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "autopilot({}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        cfg.split_rule.name(), verdict, stats.nodes, stats.splits, tk, wall
                    );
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

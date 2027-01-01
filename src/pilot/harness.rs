//! Seeded Pilot experiments. Only the startup oracle uses Production RFS.
//! Install CountingAllocator in the runner to measure per-worker allocations.
use super::*;
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::{Cell, RefCell},
    fs,
    path::{Path, PathBuf},
};
mod ir;
mod search;
mod suite;
pub use search::run;
use suite::*;
type Result<T> = std::result::Result<T, String>;
type Metrics = BTreeMap<String, u64>;
const METRICS: [&str; 9] = [
    "fuel",
    "decisions",
    "us",
    "peak_slots",
    "ext_vars_used",
    "used_live_slots",
    "allocs",
    "solved",
    "timeout_count",
];
fn op(name: &str) -> &str {
    if name == "resolve" {
        "bve"
    } else {
        name
    }
}
fn metric(name: &str) -> Result<String> {
    if METRICS.contains(&name) || matches!(name, "active_branches" | "branch_balance_ppm") {
        return Ok(name.into());
    }
    for prefix in ["fires.", "op."] {
        if let Some(key) = name.strip_prefix(prefix).filter(|x| !x.is_empty()) {
            return Ok(format!("fires.{}", op(key)));
        }
    }
    Err(format!("unknown metric {name}"))
}
fn list(s: &str) -> impl Iterator<Item = &str> {
    s.split(',').map(str::trim).filter(|x| !x.is_empty())
}
fn parse<T: std::str::FromStr>(s: &str) -> Result<T> {
    s.parse().map_err(|_| format!("invalid value {s:?}"))
}
#[derive(Clone)]
pub struct Spec {
    raw: BTreeMap<String, String>,
    regular: bool,
    cap: u64,
    der: Option<usize>,
    ext: Option<u32>,
    live: usize,
    trials: usize,
    seed: u64,
    threads: usize,
    top: usize,
    pareto: bool,
    objectives: Vec<(String, f64)>,
    aggregate: String,
    limits: Metrics,
    min: Metrics,
    all: bool,
    nodes: usize,
    evolve: bool,
    require_active: bool,
    min_balance: u64,
    require_gain: bool,
    margin: f64,
}
impl Spec {
    /// Later definitions override earlier ones, including appended CLI options.
    pub fn parse(source: &str) -> Result<Self> {
        let mut raw = BTreeMap::new();
        for line in source.lines() {
            let line = line.split('#').next().unwrap().trim();
            if line.is_empty() {
                continue;
            }
            let (key, value) = line
                .split_once('=')
                .ok_or_else(|| format!("expected key = value in {line}"))?;
            let key = key.trim();
            if !matches!(
                key,
                "engine"
                    | "fuel_cap"
                    | "der_cap"
                    | "ext_cap"
                    | "live_slots"
                    | "trials"
                    | "seed"
                    | "threads"
                    | "train"
                    | "held_out"
                    | "objectives"
                    | "mode"
                    | "aggregate"
                    | "forbid_ops"
                    | "require_ops"
                    | "allow_introspect"
                    | "max_ast_nodes"
                    | "min_op_fires"
                    | "max_fuel"
                    | "max_peak_slots"
                    | "max_ext_vars"
                    | "max_allocs"
                    | "require_solved_all"
                    | "top_k"
                    | "policies"
                    | "search"
                    | "require_active_branch"
                    | "min_branch_balance"
                    | "require_ablation_gain"
                    | "min_ablation_margin"
            ) {
                return Err(format!("unknown key {key}"));
            }
            raw.insert(key.to_string(), value.trim().to_string());
        }
        for (key, default) in [
            ("engine", "reversible"),
            ("seed", "1"),
            ("threads", "1"),
            ("trials", "16"),
            ("fuel_cap", "1000000"),
            ("live_slots", "262144"),
            ("mode", "scalar"),
            ("aggregate", "sum"),
            ("objectives", "fuel"),
            ("top_k", "3"),
            ("max_ast_nodes", "10000"),
            ("require_solved_all", "true"),
            ("allow_introspect", "true"),
            ("require_active_branch", "false"),
            ("min_branch_balance", "0"),
            ("require_ablation_gain", "false"),
            ("min_ablation_margin", "0.0"),
        ] {
            raw.entry(key.into()).or_insert_with(|| default.into());
        }
        for key in ["train", "held_out"] {
            if raw.get(key).is_none_or(String::is_empty) {
                return Err(format!("missing {key}"));
            }
        }
        let regular = match raw["engine"].as_str() {
            "regular" => true,
            "reversible" => false,
            _ => return Err("invalid engine".into()),
        };
        let pareto = match raw["mode"].as_str() {
            "pareto" => true,
            "scalar" => false,
            _ => return Err("invalid mode".into()),
        };
        let aggregate = raw["aggregate"].clone();
        if !matches!(aggregate.as_str(), "sum" | "median" | "per_family_mean")
            && !aggregate
                .strip_prefix("geomean_ratio:")
                .is_some_and(|x| matches!(x, "rfs" | "dfs") || x.ends_with(".pilot"))
        {
            return Err("invalid aggregation".into());
        }
        let mut objectives = vec![];
        for item in list(&raw["objectives"]) {
            let (key, w) = item.split_once(':').unwrap_or((item, "1"));
            let w: f64 = parse(w.trim())?;
            if !w.is_finite() || w == 0.0 {
                return Err("expected finite nonzero objective weight".into());
            }
            objectives.push((metric(key.trim())?, w));
        }
        let mut limits = Metrics::new();
        for (key, name) in [
            ("max_fuel", "fuel"),
            ("max_peak_slots", "peak_slots"),
            ("max_ext_vars", "ext_vars_used"),
            ("max_allocs", "allocs"),
        ] {
            if let Some(v) = raw.get(key) {
                limits.insert(name.into(), parse(v)?);
            }
        }
        let mut min = Metrics::new();
        if let Some(v) = raw.get("min_op_fires") {
            for item in list(v) {
                let (k, n) = item.split_once(':').ok_or("expected op:count")?;
                min.insert(format!("fires.{}", op(k.trim())), parse(n.trim())?);
            }
        }
        let trials = parse(&raw["trials"])?;
        let default_search = if !regular && trials > 16 {
            "evolve"
        } else {
            "random"
        };
        let evolve = match raw
            .entry("search".into())
            .or_insert_with(|| default_search.into())
            .as_str()
        {
            "random" => false,
            "evolve" if !regular => true,
            "evolve" => return Err("search=evolve requires engine=reversible".into()),
            _ => return Err("expected search=random or evolve".into()),
        };
        let s = Self {
            evolve,
            require_active: parse(&raw["require_active_branch"])?,
            min_balance: parse(&raw["min_branch_balance"])?,
            require_gain: parse(&raw["require_ablation_gain"])?,
            margin: parse(&raw["min_ablation_margin"])?,

            regular,
            pareto,
            aggregate,
            objectives,
            limits,
            min,
            cap: parse(&raw["fuel_cap"])?,
            der: raw.get("der_cap").map(|s| parse(s)).transpose()?,
            ext: raw.get("ext_cap").map(|s| parse(s)).transpose()?,
            live: parse(&raw["live_slots"])?,
            trials,
            seed: parse(&raw["seed"])?,
            threads: parse(&raw["threads"])?,
            top: parse(&raw["top_k"])?,
            all: parse(&raw["require_solved_all"])?,
            nodes: parse(&raw["max_ast_nodes"])?,
            raw,
        };
        if s.min_balance > 500_000 {
            return Err("min_branch_balance must be in 0..=500000".into());
        }
        if !s.margin.is_finite() || s.margin < 0.0 {
            return Err("min_ablation_margin must be finite and nonnegative".into());
        }
        if s.trials == 0 || s.top == 0 || !(1..=256).contains(&s.threads) || s.objectives.is_empty()
        {
            return Err("expected positive trials, top_k, 1..256 threads and objectives".into());
        }
        Ok(s)
    }
    fn check(&self, ops: &[String], src: &str) -> Result<()> {
        if ops.len() > self.nodes {
            return Err("max_ast_nodes".into());
        }
        for (key, required) in [("forbid_ops", false), ("require_ops", true)] {
            if let Some(v) = self.raw.get(key) {
                for k in list(v) {
                    if ops.iter().any(|x| op(x) == op(k)) != required {
                        return Err(format!("{key} {k}"));
                    }
                }
            }
        }
        let allow = &self.raw["allow_introspect"];
        for word in words(src).filter(|w| telemetry(w)) {
            if allow != "true"
                && !list(allow)
                    .any(|a| a == word || a.strip_suffix('*').is_some_and(|p| word.starts_with(p)))
            {
                return Err(format!("allow_introspect {word}"));
            }
        }
        Ok(())
    }
}
fn words(src: &str) -> impl Iterator<Item = &str> {
    src.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
}
fn telemetry(w: &str) -> bool {
    [
        "probe.",
        "last_probe_",
        "remaining_",
        "free_",
        "used_",
        "probe_",
    ]
    .iter()
    .any(|p| w.starts_with(p))
}

thread_local! {
    static ALLOCS: Cell<u64> = const { Cell::new(0) };
    static MONITOR: RefCell<Option<Monitor>> = const { RefCell::new(None) };
}

fn count_allocation() {
    // The allocator may also run during TLS teardown. Never panic there.
    let _ = ALLOCS.try_with(|count| count.set(count.get().wrapping_add(1)));
}

/// Counts allocations and reallocations on just the calling worker.
pub struct CountingAllocator;
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if !p.is_null() {
            count_allocation();
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        let p = unsafe { System.realloc(p, l, n) };
        if !p.is_null() {
            count_allocation();
        }
        p
    }
}
// Statement identity is local to one compiled policy. Never serialize or
// order by address. Reserve the counters before timing the solve.
#[derive(Default)]
struct Branches(Vec<(usize, [u64; 2])>);
impl Branches {
    fn metrics(&self) -> (u64, u64) {
        let mut active = 0;
        let mut balance = 0;
        for &(_, [f, t]) in &self.0 {
            if f > 0 && t > 0 {
                active += 1;
                balance =
                    balance.max((f.min(t) as u128 * 1_000_000 / (f as u128 + t as u128)) as u64);
            }
        }
        (active, balance)
    }
}
pub(super) fn record_branch(site: usize, taken: bool) {
    MONITOR.with(|slot| {
        let mut slot = slot.borrow_mut();
        if let Some(m) = slot.as_mut() {
            let counters = &mut m.branches.0;
            let i = counters
                .iter()
                .position(|x| x.0 == site)
                .unwrap_or_else(|| {
                    counters.push((site, [0, 0]));
                    counters.len() - 1
                });
            counters[i].1[taken as usize] += 1;
        }
    });
}
struct Monitor {
    branches: Branches,
    fires: Metrics,
    live: usize,
    vars: usize,
    max_vars: usize,
    max_peak: u64,
    max_allocs: u64,
    start: u64,
}
pub(super) fn record(name: &str, held: usize, vars: usize, peak: usize) -> Result<()> {
    MONITOR.with(|slot| {
        if let Some(m) = slot.borrow_mut().as_mut() {
            m.live = m.live.max(held);
            m.vars = m.vars.max(vars);
            let key = op(name);
            if let Some(n) = m.fires.get_mut(key) {
                *n += 1;
            }
            if vars > m.max_vars {
                return Err("limit ext_vars_used".into());
            }
            if peak as u64 > m.max_peak {
                return Err("limit peak_slots".into());
            }
            if ALLOCS.get() - m.start > m.max_allocs {
                return Err("limit allocs".into());
            }
        }
        Ok(())
    })
}

enum Policy {
    Reversible(ReversiblePilot),
    Regular(program::Macros, String, Vec<String>),
    Oracle,
    Dfs,
}
impl Policy {
    fn compile(src: &str, s: &Spec, check: bool) -> Result<Self> {
        if s.regular {
            let mut macros = program::Macros::new();
            let mut root = vec![];
            for line in src.lines().map(str::trim).filter(|l| !l.is_empty()) {
                if let Some(def) = line.strip_prefix("macro ") {
                    program::define(&mut macros, def)?;
                } else {
                    root.push(line);
                }
            }
            let root = root.join(" ");
            let ops = program::regular_ops(&macros, &root)?;
            if check {
                s.check(&ops, src)?;
            }
            Ok(Self::Regular(macros, root, ops))
        } else {
            let p = ReversiblePilot::compile(src).map_err(|e| e.to_string())?;
            if check {
                s.check(&p.operations(), src)?;
            }
            Ok(Self::Reversible(p))
        }
    }
    fn measure(
        &self,
        f: &Formula,
        s: &Spec,
        cap: u64,
        train: bool,
        branches: &mut Branches,
    ) -> Result<(&'static str, Metrics)> {
        let ops = match self {
            Self::Reversible(p) => p.operations(),
            Self::Regular(_, _, ops) => ops.clone(),
            _ => vec![],
        };
        let fires = ops.iter().map(|k| (op(k).to_owned(), 0)).collect();
        let limit = |k: &str| {
            if train {
                s.limits.get(k).copied().unwrap_or(u64::MAX)
            } else {
                u64::MAX
            }
        };
        if branches.0.is_empty() {
            branches
                .0
                .reserve(ops.iter().filter(|x| *x == "if").count());
        }
        MONITOR.set(Some(Monitor {
            branches: std::mem::take(branches),
            fires,
            live: 0,
            vars: f.num_vars,
            max_vars: f.num_vars.saturating_add(limit("ext_vars_used") as usize),
            max_peak: limit("peak_slots"),
            max_allocs: limit("allocs"),
            start: ALLOCS.get(),
        }));
        reset_slot_peak();
        let start = Instant::now();
        let before = ALLOCS.get();
        let result = self.solve(f, s, cap);
        let allocs = ALLOCS.get() - before;
        let us = start.elapsed().as_micros() as u64;
        let m = MONITOR.take().unwrap();
        *branches = m.branches;
        let (status, fuel, decisions, peak, ext) = result?;
        let mut row = Metrics::from_iter(METRICS.into_iter().map(str::to_owned).zip([
            fuel,
            decisions,
            us,
            peak,
            ext.max(m.vars.saturating_sub(f.num_vars) as u64),
            m.live as u64,
            allocs,
            u64::from(matches!(status, "SAT" | "UNSAT")),
            u64::from(status == "TIMEOUT"),
        ]));
        for (k, v) in m.fires {
            row.insert(format!("fires.{k}"), v);
        }
        Ok((status, row))
    }
    fn solve(&self, f: &Formula, s: &Spec, cap: u64) -> Result<(&'static str, u64, u64, u64, u64)> {
        let verdict = |model: Option<&[u8]>| match model {
            None => Ok("UNSAT"),
            Some(m) if f.verify_model(m) => Ok("SAT"),
            _ => Err("invalid SAT witness".to_string()),
        };
        match self {
            Self::Oracle => {
                let (out, stats, _) = crate::rfs::solve_rfs_parallel(f, RfsConfig::default(), 1);
                let status = match out {
                    crate::scheduler::SolveOutcome::Sat(m) => verdict(Some(&m))?,
                    crate::scheduler::SolveOutcome::Unsat => "UNSAT",
                    _ => return Err("incomplete oracle".into()),
                };
                Ok((status, stats.work.ticks, stats.splits, 0, 0))
            }
            Self::Dfs => {
                let mut b = crate::reversible::UBoard::new(f)?;
                let mut model = vec![0; f.num_vars + 1];
                let mut stats = Default::default();
                let mut remaining = u64::MAX;
                let sat = b.solve_metered(&mut model, &mut stats, &mut remaining)?;
                Ok((
                    verdict(sat.then_some(&model))?,
                    u64::MAX - remaining,
                    stats.decisions,
                    0,
                    0,
                ))
            }
            Self::Reversible(p) => {
                // Session::search verifies each lifted SAT model against f before returning.
                let r = p
                    .evaluate_with_limits(f, cap, s.ext, s.der, s.live)
                    .map_err(|e| e.to_string())?;
                Ok((
                    r.status,
                    r.fuel,
                    r.decisions,
                    r.peak_slots as u64,
                    r.ext_vars_used as u64,
                ))
            }
            Self::Regular(macros, root, _) => {
                let cfg = PilotConfig {
                    solo: true,
                    live_slots: s.live,
                    ..Default::default()
                };
                let frame = PilotFrame {
                    formula: f.clone(),
                    label: "root".into(),
                    work: Work::default(),
                    depth: 0,
                    subtree_flags: cfg.start_flags,
                    siblings: Siblings::Empty,
                    explored_siblings: vec![],
                };
                let p = program::Program::run(&frame, &cfg, macros, root, Some(cap))?;
                if p.exploratory {
                    return Err("exploratory policy".into());
                }
                let r = super::search::Search::evaluate(
                    &p,
                    &frame,
                    &cfg,
                    macros,
                    Some(cap),
                    None,
                    false,
                )?;
                let fuel = r.score.cost().saturating_add(r.selector_cost);
                let status = match r.score.verdict() {
                    "SAT" => verdict(Some(r.witness.as_deref().ok_or("missing witness")?))?,
                    "UNSAT" => "UNSAT",
                    _ => "TIMEOUT",
                };
                Ok((status, fuel, r.score.splits, slot_peak() as u64, 0))
            }
        }
    }
}

//! Session-local Pilot programs. Expansion and evaluation use the same scratch frame.
use super::*;

pub(super) type Macros = BTreeMap<String, String>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum SplitKind {
    Lit(Lit),
    Eq(usize, usize),
    Xor(Vec<usize>),
    Clause(Vec<Lit>),
    Choice(Vec<Lit>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum BranchStep {
    Lit(Lit),
    Eq { v1: usize, v2: usize, neg: bool },
    Xor { vars: Vec<usize>, odd: bool },
    Clause { lits: Vec<Lit>, add_clause: bool },
}

impl Default for BranchStep {
    fn default() -> Self {
        Self::Lit(0)
    }
}

impl SplitKind {
    pub(super) fn children(&self) -> Vec<BranchStep> {
        match self {
            Self::Choice(g) => return g.iter().copied().map(BranchStep::Lit).collect(),
            Self::Lit(l) => [BranchStep::Lit(*l), BranchStep::Lit(lit_neg(*l))],
            Self::Eq(v1, v2) => [
                BranchStep::Eq {
                    v1: *v1,
                    v2: *v2,
                    neg: false,
                },
                BranchStep::Eq {
                    v1: *v1,
                    v2: *v2,
                    neg: true,
                },
            ],
            Self::Xor(vars) => [
                BranchStep::Xor {
                    vars: vars.clone(),
                    odd: false,
                },
                BranchStep::Xor {
                    vars: vars.clone(),
                    odd: true,
                },
            ],
            Self::Clause(lits) => [
                BranchStep::Clause {
                    lits: lits.clone(),
                    add_clause: true,
                },
                BranchStep::Clause {
                    lits: lits.clone(),
                    add_clause: false,
                },
            ],
        }
        .into()
    }
}

impl BranchStep {
    pub(super) fn label(&self) -> String {
        match self {
            Self::Lit(l) => format!("[{:+}]", lit_to_dimacs(*l)),
            Self::Eq { v1, v2, neg } => {
                if *neg {
                    format!("eq({v1}!={v2})")
                } else {
                    format!("eq({v1}=={v2})")
                }
            }
            Self::Xor { vars, odd } => {
                let p = u8::from(*odd);
                if vars.len() == 3 {
                    format!("xor3({}^{}^{}=={p})", vars[0], vars[1], vars[2])
                } else {
                    let vstr = vars
                        .iter()
                        .map(|v| v.to_string())
                        .collect::<Vec<_>>()
                        .join("^");
                    format!("xor({vstr}=={p})")
                }
            }
            Self::Clause { lits, add_clause } => {
                if *add_clause {
                    format!("clause{}", format_cube(lits))
                } else {
                    let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                    format!("clause_neg{}", format_cube(&neg))
                }
            }
        }
    }

    pub(super) fn apply(&self, parent: &Formula) -> Result<Option<Formula>, String> {
        match self {
            Self::Lit(l) => Ok(restrict_formula_lits(parent, &[*l])),
            Self::Eq { v1, v2, neg } => Ok(substitute_equiv(parent, *v1, *v2, *neg)),
            Self::Xor { vars, odd } => {
                if vars.len() == 3 {
                    Ok(add_xor3_parity(parent, vars[0], vars[1], vars[2], *odd))
                } else {
                    add_xor_parity(parent, vars, *odd).map(|opt| opt.map(|(f, _, _)| f))
                }
            }
            Self::Clause { lits, add_clause } => {
                if *add_clause {
                    Ok(add_clause_to_formula(parent, lits))
                } else {
                    let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                    Ok(restrict_formula_lits(parent, &neg))
                }
            }
        }
    }

    pub(super) fn lift(&self, model: &mut [u8]) {
        match self {
            Self::Lit(l) => {
                model[lit_var(*l)] = u8::from(!lit_is_neg(*l));
            }
            Self::Eq { v1, v2, neg } => {
                model[*v2] = if *neg { 1 - model[*v1] } else { model[*v1] };
            }
            Self::Xor { .. } => {}
            Self::Clause { lits, add_clause } => {
                if !*add_clause {
                    for &l in lits {
                        model[lit_var(l)] = u8::from(lit_is_neg(l));
                    }
                }
            }
        }
    }
}

pub(super) fn define(macros: &mut Macros, text: &str) -> Result<String, String> {
    let (name, body) = text.split_once('=').ok_or("Expected macro NAME = STEPS")?;
    let signature = name.trim();
    let (name, fields) = params::signature(signature)?;
    params::validate(&fields)?;
    let body = body.trim();
    if !name.starts_with(|c: char| c.is_ascii_alphabetic())
        || !name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        || matches!(
            name,
            "repeat"
                | "if"
                | "else"
                | "then"
                | "has"
                | "and"
                | "or"
                | "not"
                | "while"
                | "do"
                | "noop"
                | "eval-var"
                | "pass"
                | "fl-local"
                | "measure-cone"
                | "measure-cut"
                | "choicesplit"
                | "portfolio"
                | "split"
                | "eqsplit"
                | "xorsplit"
                | "clausesplit"
                | "solve-leaf"
                | "solve"
                | "recurse"
        )
        || body
            .trim_matches(|c: char| c == ';' || c.is_whitespace())
            .is_empty()
    {
        return Err("Expected a non-reserved macro name and a nonempty body".into());
    }
    macros.retain(|k, _| k.split('(').next() != Some(name));
    macros.insert(signature.into(), body.into());
    Ok(format!("{signature} = {body}"))
}

#[derive(Clone)]
pub(super) struct Program {
    pub limits: FlightLimits,
    pub solver_limit: Option<u64>,
    pub probes: adaptive::Window,
    pub undo: crate::reduce::UndoStack,
    pub model: Option<Vec<u8>>,
    pub selector_ticks: u64,
    pub removed: usize,
    pub formula: Formula,
    pub work: Work,
    pub steps: Vec<String>,
    pub expanded: Vec<String>,
    pub terminal: Option<&'static str>,
    pub branch: Option<SplitKind>,
    pub recurse: Option<String>,
    pub finish: Option<Finish>,
    pub selectors: std::time::Duration,
    pub stopped: bool,
    pub stop_reason: Option<&'static str>,
    pub exploratory: bool,
    fuel: usize,
    pub selector_cache: SelectorCache,
    pub owner: String,
    pub metrics: BTreeMap<String, f64>,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Finish {
    Leaf,
    Native,
}

struct Context<'a> {
    prior: History,
    frame: &'a PilotFrame,
    config: &'a PilotConfig,
    macros: &'a Macros,
    limit: Option<u64>,
}

fn parse_active_distinct_vars(
    spec: &str,
    f: &Formula,
    min_vars: usize,
    exact_vars: Option<usize>,
    usage: &str,
) -> Result<Vec<usize>, String> {
    let mut active = vec![false; f.num_vars + 1];
    for &l in f.unit_lits.iter().chain(&f.lit_slab) {
        active[lit_var(l)] = true;
    }
    let mut vars = Vec::new();
    let mut seen = BTreeSet::new();
    for tok in spec.split_whitespace() {
        let v = tok.parse::<usize>().map_err(|_| usage.to_string())?;
        if v == 0 || v > f.num_vars {
            return Err(format!("Variable {v} out of range 1..={}", f.num_vars));
        }
        if !active[v] {
            return Err(format!(
                "Variable {v} is inactive in this formula. Undo or apply assumptions together before reduction."
            ));
        }
        if !seen.insert(v) {
            return Err(format!("Expected distinct variables (duplicate {v})"));
        }
        vars.push(v);
    }
    if let Some(exact) = exact_vars {
        if vars.len() != exact {
            return Err(usage.to_string());
        }
    } else if vars.len() < min_vars {
        return Err(usage.to_string());
    }
    Ok(vars)
}

impl Program {
    pub fn run(
        frame: &PilotFrame,
        config: &PilotConfig,
        macros: &Macros,
        text: &str,
        limit: Option<u64>,
    ) -> Result<Self, String> {
        Self::run_with_prior(frame, config, macros, text, limit, History::default())
    }

    pub fn run_with_prior(
        frame: &PilotFrame,
        config: &PilotConfig,
        macros: &Macros,
        text: &str,
        limit: Option<u64>,
        prior: History,
    ) -> Result<Self, String> {
        let mut state = Self {
            limits: config.flight,
            solver_limit: limit,
            probes: prior.probes.clone(),
            undo: Default::default(),
            model: None,
            selector_ticks: 0,
            removed: 0,
            recurse: None,
            finish: None,
            formula: frame.formula.clone(),
            work: Work::default(),
            steps: vec![],
            expanded: vec![],
            terminal: None,
            branch: None,
            selectors: Default::default(),
            stopped: false,
            stop_reason: None,
            exploratory: false,
            fuel: 4096,
            selector_cache: SelectorCache {
                owner: "root".into(),
                ..Default::default()
            },
            owner: "root".into(),
            metrics: Default::default(),
        };
        state.selector_cache.profile.carry = prior.carry;
        let ctx = Context {
            frame,
            config,
            macros,
            limit,
            prior,
        };
        state.execute(&ctx, text, 0)?;
        // A retained root/checkpoint needs the counters, never the scratch.
        state.selector_cache.scratch = Default::default();
        state.selector_cache.values.clear();
        Ok(state)
    }

    fn metric(&self, ctx: &Context, metric: &str, bill: &mut Work, extended: bool) -> f64 {
        if metric.starts_with("recent_probe_") {
            return self.probes.metric(metric, bill);
        }
        if let Some(v) = self.metrics.get(metric) {
            return *v;
        }
        if metric.starts_with("probe_") || metric.starts_with("cone_") || metric.starts_with("cut_")
        {
            return 0.0;
        }
        let mut work = ctx.prior.work;
        work += self.work;
        let selectors = ctx.prior.selectors.saturating_add(self.selector_ticks);
        let total = work.cache_ticks().saturating_add(selectors);
        match metric {
            "remaining_solver_ticks" | "remaining_selector_ticks" | "remaining_total_ticks" => {
                let (limit, used) = match metric {
                    "remaining_solver_ticks" => (ctx.limit, work.cache_ticks()),
                    "remaining_selector_ticks" => (ctx.config.flight.selector, selectors),
                    _ => (ctx.config.flight.total, total),
                };
                // The numeric operand is already charged. Charge subtraction separately.
                bill.word_ops += 1;
                limit.map_or(u64::MAX, |cap| cap.saturating_sub(used)) as f64
            }
            "selector_fraction" => selectors as f64 / total.max(1) as f64,
            "selector_ticks" => selectors as f64,
            "solver_ticks" => work.cache_ticks() as f64,
            "total_ticks" => total as f64,
            "policy_nodes" => ctx.prior.nodes as f64,
            "recent_conflict_rate" => {
                ctx.prior.bits.count_ones() as f64 / ctx.prior.samples.max(1) as f64
            }
            "recent_samples" => ctx.prior.samples as f64,
            "depth" => ctx.frame.depth as f64,
            _ => {
                let f = &self.formula;
                // Constant-time properties do not construct a FormulaSnap.
                if metric == "m" {
                    return (f.num_clauses() + f.unit_lits.len()) as f64;
                }
                if metric == "lits" {
                    return f.input_lits() as f64;
                }
                if metric == "n" {
                    if extended {
                        bill.literal_reads += f.input_lits() as u64;
                        bill.bytes_copied += (f.num_vars + 1) as u64;
                        bill.word_ops += (f.num_vars + 1) as u64;
                    }
                    return f.active_vars() as f64;
                }
                if extended {
                    *bill += transform_work(f, None);
                    bill.bytes_copied += (f.num_vars + 1) as u64;
                    bill.word_ops += (f.num_vars + f.num_clauses() + 1) as u64;
                }
                let (s, density, a2, deficit, open, effective) = if matches!(
                    metric,
                    "m2_eff" | "fl_gate" | "fss_deficit" | "a2" | "a_tot"
                ) {
                    if extended {
                        *bill += transform_work(f, None);
                        bill.bytes_copied +=
                            24 * (f.num_vars + 1) as u64 + 16 * f.num_clauses() as u64;
                        bill.word_ops += f.input_lits() as u64 + 4;
                    }
                    formula_metrics(f, ctx.config.fl_fss_reach, ctx.config.fl_fss_metric)
                } else {
                    (FormulaSnap::of(f), 0., 0., 0., false, 0.)
                };
                match metric {
                    "m2" => s.bins as f64,
                    "m3" => (self.formula.num_clauses() - s.bins) as f64,
                    "m4" => (0..self.formula.num_clauses())
                        .filter(|&cid| self.formula.clause(cid).len() >= 4)
                        .count() as f64,

                    "max_len" => (0..self.formula.num_clauses())
                        .map(|cid| self.formula.clause(cid).len())
                        .max()
                        .unwrap_or_else(|| usize::from(!self.formula.unit_lits.is_empty()))
                        as f64,
                    "avg_len" => {
                        if s.clauses > 0 {
                            self.formula.input_lits() as f64 / s.clauses as f64
                        } else {
                            0.0
                        }
                    }
                    "a_tot" => density,
                    "a2" => a2,
                    "fss_deficit" => deficit,
                    "m2_eff" => effective,
                    "fl_gate" => u8::from(open) as f64,
                    _ => unreachable!("validated metric"),
                }
            }
        }
    }

    fn numeric(
        &self,
        ctx: &Context,
        x: &Number,
        w: &mut Work,
        extended: bool,
    ) -> Result<f64, String> {
        if extended {
            w.word_ops += 1;
        }
        match x {
            Number::Value(v) => Ok(*v),
            Number::Metric(m) => Ok(self.metric(ctx, m, w, extended)),
            Number::Binary(op, l, r) => {
                let a = self.numeric(ctx, l, w, true)?;
                let b = self.numeric(ctx, r, w, true)?;
                if matches!(op, '/' | '%') && b == 0. {
                    return Err("Division by zero in Pilot condition".into());
                }
                let v = match op {
                    '+' => a + b,
                    '-' => a - b,
                    '*' => a * b,
                    '/' => a / b,
                    '%' => a % b,
                    _ => unreachable!(),
                };
                if !v.is_finite() {
                    return Err("Non-finite Pilot arithmetic".into());
                }
                Ok(v)
            }
        }
    }
    fn eval_cond(&mut self, ctx: &Context, spent: &Work, expr: &CondExpr) -> Result<bool, String> {
        match expr {
            CondExpr::Compare { lhs, op, rhs } => {
                // work-v5: apply uniform physical-cost billing to all comparisons
                // (operand word_ops, comparison word_op, and full metric scan work).
                let extended = true;
                let mut w = Work::default();
                let start = Instant::now();
                let value = self.numeric(ctx, lhs, &mut w, extended)?;
                let threshold = self.numeric(ctx, rhs, &mut w, extended)?;
                if extended {
                    w.word_ops += 1;
                    self.selector_cache.profile.bill(
                        "arithmetic",
                        &self.selector_cache.owner,
                        w,
                        &mut self.selector_ticks,
                        false,
                    );
                    self.selectors += start.elapsed();
                    if self.check_budget(ctx, spent) {
                        return Ok(false);
                    }
                }
                Ok(match op {
                    CmpOp::Lt => value < threshold,
                    CmpOp::Gt => value > threshold,
                    CmpOp::Le => value <= threshold,
                    CmpOp::Ge => value >= threshold,
                    CmpOp::Eq => value == threshold,
                    CmpOp::Ne => value != threshold,
                })
            }
            CondExpr::Has { sel, rank } => {
                let start = Instant::now();
                self.discovery_limit(ctx, spent.cache_ticks());
                let found = probe_selector(
                    &self.formula,
                    ctx.config,
                    sel,
                    *rank,
                    &mut self.selector_ticks,
                    Some(&mut self.selector_cache),
                )?
                .is_some();
                self.selectors += start.elapsed();
                if let Some(reason) = ctx.config.flight.stop(
                    ctx.limit,
                    spent.cache_ticks(),
                    ctx.prior.selectors.saturating_add(self.selector_ticks),
                ) {
                    self.stopped = true;
                    self.stop_reason = Some(reason);
                    return Ok(false);
                }
                Ok(found)
            }
            CondExpr::Not(inner) => {
                let v = self.eval_cond(ctx, spent, inner)?;
                if self.stopped {
                    return Ok(false);
                }
                Ok(!v)
            }
            CondExpr::And(lhs, rhs) => {
                let v = self.eval_cond(ctx, spent, lhs)?;
                if self.stopped || !v {
                    return Ok(false);
                }
                self.eval_cond(ctx, spent, rhs)
            }
            CondExpr::Or(lhs, rhs) => {
                let v = self.eval_cond(ctx, spent, lhs)?;
                if self.stopped || v {
                    return Ok(v);
                }
                self.eval_cond(ctx, spent, rhs)
            }
        }
    }

    fn discovery_limit(&mut self, ctx: &Context, solver: u64) {
        let limits = ctx.config.flight;
        self.selector_cache.ceiling = limits
            .selector
            .into_iter()
            .chain(limits.total.map(|v| v.saturating_sub(solver)))
            .min()
            .map(|v| v.saturating_sub(ctx.prior.selectors));
    }

    fn check_budget(&mut self, ctx: &Context, spent: &Work) -> bool {
        if let Some(reason) = ctx.config.flight.stop(
            ctx.limit,
            spent.cache_ticks(),
            ctx.prior.selectors.saturating_add(self.selector_ticks),
        ) {
            self.stopped = true;
            self.stop_reason = Some(reason);
        }
        self.stopped
    }
    fn begin_instruction(&mut self, ctx: &Context) -> Result<Option<Work>, String> {
        let mut spent = ctx.prior.work;
        spent += self.work;
        if let Some(reason) = ctx.config.flight.stop(
            ctx.limit,
            spent.cache_ticks(),
            ctx.prior.selectors.saturating_add(self.selector_ticks),
        ) {
            self.stopped = true;
            self.stop_reason = Some(reason);
            return Ok(None);
        }
        match self.fuel.checked_sub(1) {
            Some(f) => self.fuel = f,
            None if ctx.config.solo => {
                self.stopped = true;
                self.stop_reason = Some("fuel");
                return Ok(None);
            }
            None => return Err("Sequence exceeded 4096 instructions".into()),
        }
        Ok(Some(spent))
    }

    fn execute(&mut self, ctx: &Context, text: &str, depth: usize) -> Result<(), String> {
        if depth > 24 {
            return Err("Macro recursion or nesting exceeds 24 levels".into());
        }
        let mut any = false;
        for step in text.split(';').map(str::trim).filter(|s| !s.is_empty()) {
            any = true;
            if self.stopped || self.terminal.is_some() {
                break;
            }
            if self.branch.is_some() {
                return Err("A split or eval-var must be the last step".into());
            }
            if self.finish.is_some() {
                return Err("A solve instruction must be last".into());
            }
            let Some(spent) = self.begin_instruction(ctx)? else {
                break;
            };
            if let Some(body) = ctx.macros.get(step).filter(|_| !step.contains('(')) {
                *self
                    .selector_cache
                    .profile
                    .invocations
                    .entry(step.into())
                    .or_default() += 1;
                let prior = std::mem::replace(&mut self.selector_cache.owner, step.into());
                self.execute(ctx, body, depth + 1)?;
                self.selector_cache.owner = prior;
                continue;
            }
            if step.contains('(') && !step.contains(char::is_whitespace) {
                let body = params::bind(ctx.macros, step)?;
                *self
                    .selector_cache
                    .profile
                    .invocations
                    .entry(step.into())
                    .or_default() += 1;
                let prior = std::mem::replace(&mut self.selector_cache.owner, step.into());
                self.execute(ctx, &body, depth + 1)?;
                self.selector_cache.owner = prior;
                continue;
            }
            let (op, args) = step.split_once(char::is_whitespace).unwrap_or((step, ""));
            let args = args.trim();
            let op = op.to_ascii_lowercase();
            self.owner.clone_from(&self.selector_cache.owner);
            match op.as_str() {
                "solve" | "solve-leaf" => {
                    if !args.is_empty() {
                        return Err(format!("{op} takes no arguments"));
                    }
                    self.finish = Some(if op == "solve-leaf" {
                        if self.formula.active_vars() > MAX_LEAF_LIMIT {
                            return Err(format!(
                                "solve-leaf accepts at most {MAX_LEAF_LIMIT} active variables"
                            ));
                        }
                        Finish::Leaf
                    } else if ctx.config.solo {
                        return Err("solve (autopilot) is disabled in solo mode".into());
                    } else {
                        Finish::Native
                    });
                    self.expanded.push(op.clone());
                    self.steps.push(op);
                }
                "choicesplit" | "split" | "eqsplit" | "xorsplit" | "clausesplit" => {
                    let usage = match op.as_str() {
                        "split" => "Expected split LITERAL recurse NAME",
                        "eqsplit" => "Expected eqsplit V1 V2 recurse NAME",
                        "xorsplit" => "Expected xorsplit V1 V2 [V3 ...] recurse NAME",
                        _ => "Expected clausesplit L1 [L2 ...] recurse NAME",
                    };
                    let parts: Vec<_> = args.split_whitespace().collect();
                    let recurse_positions: Vec<usize> = parts
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &w)| (w == "recurse").then_some(i))
                        .collect();
                    if recurse_positions.len() != 1 {
                        return Err(usage.into());
                    }
                    let pos = recurse_positions[0];
                    if pos == 0 || pos + 2 != parts.len() {
                        return Err(usage.into());
                    }
                    let order = if op == "choicesplit" {
                        if pos > 2
                            || !matches!(
                                parse_selector_token(parts[0])?.0,
                                "@smallest-eo" | "@tightest-eo"
                            )
                        {
                            return Err("choicesplit requires an exactly-one selector".into());
                        }
                        match parts.get(1).copied(){
                            Some("recurse"|"order=natural")=>"natural",
                            Some("order=reverse")=>"reverse",
                            Some("order=degree")=>"degree",
                            Some("order=least-constraining")=>"least-constraining",
                            _=>return Err("Expected choicesplit SELECTOR [order=natural|reverse|degree|least-constraining] recurse NAME".into())
                        }
                    } else {
                        "natural"
                    };
                    let raw_args = if op == "choicesplit" {
                        parts[0].into()
                    } else {
                        parts[..pos].join(" ")
                    };
                    let name = parts[pos + 1];
                    if name.contains('(') {
                        params::bind(ctx.macros, name)?;
                    } else if !ctx.macros.contains_key(name) {
                        return Err(format!("Unknown recursive policy '{name}'"));
                    }
                    if self.formula.unsat_on_load || self.formula.input_lits() == 0 {
                        self.terminal = Some(if self.formula.unsat_on_load {
                            "UNSAT"
                        } else {
                            "SAT"
                        });
                        continue;
                    }
                    let start = Instant::now();
                    self.discovery_limit(ctx, spent.cache_ticks());
                    let mut arg = resolve_seq_selectors_cached(
                        &self.formula,
                        ctx.config,
                        &op,
                        &raw_args,
                        &mut self.selector_ticks,
                        Some(&mut self.selector_cache),
                    )?;
                    if raw_args.contains('@') {
                        self.selectors += start.elapsed();
                        if let Some(reason) = ctx.config.flight.stop(
                            ctx.limit,
                            spent.cache_ticks(),
                            ctx.prior.selectors.saturating_add(self.selector_ticks),
                        ) {
                            self.stopped = true;
                            self.stop_reason = Some(reason);
                            break;
                        }
                    }
                    let kind = match op.as_str() {
                        "choicesplit" => {
                            let mut choices = parse_lits_in_range(&arg, self.formula.num_vars)?;
                            if order != "natural" {
                                let start = Instant::now();
                                let w = adaptive::order(&self.formula, &mut choices, order);
                                self.selector_cache.profile.bill(
                                    &format!("order:{order}"),
                                    &self.owner,
                                    w,
                                    &mut self.selector_ticks,
                                    false,
                                );
                                self.selectors += start.elapsed();
                                if self.check_budget(ctx, &spent) {
                                    break;
                                }
                                arg = choices
                                    .iter()
                                    .map(|&l| lit_to_dimacs(l).to_string())
                                    .collect::<Vec<_>>()
                                    .join(" ");
                            }
                            SplitKind::Choice(choices)
                        }
                        "split" => {
                            let lits = parse_assumptions(&arg, &self.formula)?;
                            if lits.len() != 1 {
                                return Err("Expected one split literal".into());
                            }
                            SplitKind::Lit(lits[0])
                        }
                        "eqsplit" => {
                            let vars =
                                parse_active_distinct_vars(&arg, &self.formula, 2, Some(2), usage)?;
                            SplitKind::Eq(vars[0], vars[1])
                        }
                        "xorsplit" => {
                            let vars =
                                parse_active_distinct_vars(&arg, &self.formula, 2, None, usage)?;
                            SplitKind::Xor(vars)
                        }
                        _ => {
                            let lits = parse_assumptions(&arg, &self.formula)?;
                            let mut seen = BTreeSet::new();
                            for &lit in &lits {
                                let v = lit_var(lit);
                                if !seen.insert(v) {
                                    return Err(format!(
                                        "Expected distinct variables (duplicate {v})"
                                    ));
                                }
                            }
                            SplitKind::Clause(lits)
                        }
                    };
                    self.branch = Some(kind);
                    self.recurse = Some(name.to_string());
                    let line = format!("{op} {arg} recurse {name}");
                    self.steps.push(line.clone());
                    self.expanded.push(line);
                }
                "repeat" => {
                    let (count, body) = args
                        .split_once(char::is_whitespace)
                        .ok_or("Expected repeat COUNT STEP")?;
                    let count = count
                        .parse::<usize>()
                        .ok()
                        .filter(|n| (1..=256).contains(n))
                        .ok_or("Repeat count must be 1..=256")?;
                    for _ in 0..count {
                        let before = formula_fingerprint(&self.formula);
                        self.execute(ctx, body, depth + 1)?;
                        if self.branch.is_some() || self.finish.is_some() {
                            return Err("Put search instructions after repeat".into());
                        }
                        if self.stopped
                            || self.terminal.is_some()
                            || formula_fingerprint(&self.formula) == before
                        {
                            break;
                        }
                    }
                }
                "noop" => {
                    if !args.is_empty() {
                        return Err("Expected noop with no arguments".into());
                    }
                    continue;
                }
                "while" => {
                    let words: Vec<_> = args.split_whitespace().collect();
                    let do_pos = words
                        .iter()
                        .position(|&w| w == "do")
                        .ok_or_else(|| "Expected while [N] CONDITION do STEP".to_string())?;
                    if do_pos == 0 || do_pos + 1 >= words.len() {
                        return Err("Expected while [N] CONDITION do STEP".into());
                    }
                    let (bound, cond_words) = if let Ok(n) = words[0].parse::<usize>() {
                        if !(1..=256).contains(&n) {
                            return Err("while count must be between 1 and 256".into());
                        }
                        if do_pos < 2 {
                            return Err("Expected condition after while bound".into());
                        }
                        (n, &words[1..do_pos])
                    } else {
                        (256usize, &words[..do_pos])
                    };
                    let cond = parse_cond_expr(cond_words)?;
                    let body = words[do_pos + 1..].join(" ");
                    for iteration in 0..bound {
                        // Dispatch already charged the first condition. Each
                        // recheck consumes another instruction before probing.
                        let loop_spent = if iteration == 0 {
                            spent
                        } else if let Some(work) = self.begin_instruction(ctx)? {
                            work
                        } else {
                            break;
                        };
                        let cond_true = self.eval_cond(ctx, &loop_spent, &cond)?;
                        if self.stopped || !cond_true {
                            break;
                        }
                        let before = formula_fingerprint(&self.formula);
                        self.execute(ctx, &body, depth + 1)?;
                        if self.branch.is_some() || self.finish.is_some() {
                            return Err("Put search instructions after while".into());
                        }
                        if self.stopped
                            || self.terminal.is_some()
                            || formula_fingerprint(&self.formula) == before
                        {
                            break;
                        }
                    }
                }
                "if" => {
                    let words: Vec<_> = args.split_whitespace().collect();
                    let then_pos = words
                        .iter()
                        .position(|&w| w == "then")
                        .ok_or_else(|| "Expected if CONDITION then STEP [else STEP]".to_string())?;
                    if then_pos == 0 {
                        return Err("Expected condition before 'then'".into());
                    }
                    let cond = parse_cond_expr(&words[..then_pos])?;
                    let rest = &words[then_pos + 1..];
                    let (yes, no) = match rest.iter().position(|&w| w == "else") {
                        Some(pos) => (&rest[..pos], Some(&rest[pos + 1..])),
                        None => (rest, None),
                    };
                    if yes.is_empty() || no.is_some_and(|a| a.is_empty()) {
                        return Err("Expected step after 'then' and 'else'".into());
                    }
                    if yes[0] == "if"
                        || yes.contains(&"then")
                        || no.is_some_and(|a| {
                            a[0] != "if" && (a.contains(&"else") || a.contains(&"then"))
                        })
                    {
                        return Err("Use named macros for nested conditionals".into());
                    }
                    let cond_true = self.eval_cond(ctx, &spent, &cond)?;
                    if self.stopped {
                        break;
                    }
                    let arm = if cond_true { Some(yes) } else { no };
                    if let Some(arm) = arm {
                        self.execute(ctx, &arm.join(" "), depth + 1)?;
                    }
                }
                _ => {
                    let start = Instant::now();
                    self.discovery_limit(ctx, spent.cache_ticks());
                    let expanded = resolve_seq_selectors_cached(
                        &self.formula,
                        ctx.config,
                        &op,
                        args,
                        &mut self.selector_ticks,
                        Some(&mut self.selector_cache),
                    )?;
                    if args.contains('@') {
                        self.selectors += start.elapsed();
                        if let Some(reason) = ctx.config.flight.stop(
                            ctx.limit,
                            spent.cache_ticks(),
                            ctx.prior.selectors.saturating_add(self.selector_ticks),
                        ) {
                            self.stopped = true;
                            self.stop_reason = Some(reason);
                            break;
                        }
                    }
                    let line = format!("{op} {expanded}").trim_end().to_string();
                    self.expanded.push(line.clone());
                    if op == "eval-var" {
                        let lits = parse_assumptions(&expanded, &self.formula)?;
                        if lits.len() != 1 {
                            return Err("Expected eval-var LITERAL".into());
                        }
                        self.branch = Some(SplitKind::Lit(lits[0]));
                        self.steps.push(line);
                        continue;
                    }
                    if matches!(op.as_str(), "measure-cone" | "measure-cut") {
                        let start = Instant::now();
                        let mut work = Work::default();
                        let f = &self.formula;
                        let scratch = &mut self.selector_cache.scratch;
                        let hit;
                        if op == "measure-cone" {
                            let spec =
                                parse_fl_local_spec(&format!("cone {expanded}"), f.num_vars)?;
                            hit = scratch
                                .cone
                                .as_ref()
                                .is_some_and(|x| x.matches(&spec, &mut work));
                            if !hit {
                                scratch.cone =
                                    Some(Arc::new(adaptive::Cone::build(f, &spec, &mut work)));
                            }
                            let cone = scratch.cone.as_ref().unwrap();
                            self.metrics.insert("cone_vars".into(), cone.size as f64);
                            self.metrics
                                .insert("cone_clauses".into(), cone.clauses as f64);
                            self.metrics.insert(
                                "cone_fraction".into(),
                                cone.clauses as f64 / f.num_clauses().max(1) as f64,
                            );
                            work.word_ops += 2;
                            work.bytes_copied += 8 * spec.seeds.len() as u64;
                        } else {
                            let lits = parse_lits_in_range(&expanded, f.num_vars)?;
                            let vars = lits.iter().map(|&l| lit_var(l)).collect::<Vec<_>>();
                            work.word_ops += 1 + 2 * vars.len() as u64;
                            work.bytes_copied += 12 * vars.len() as u64;
                            hit = scratch.cut.as_ref().is_some_and(|(v, _, _)| *v == vars);
                            if !hit {
                                parse_assumptions(&expanded, f)?;
                                work.literal_reads += f.input_lits() as u64;
                                let (_, after) = analyze_structural_cut(f, &vars);
                                let largest =
                                    after.components.iter().map(|c| c.vars).max().unwrap_or(0);
                                work.word_ops += after.num_components as u64;
                                work.scc_vertices += 2 * (f.num_vars + f.num_clauses()) as u64;
                                work.scc_edges += 4 * f.input_lits() as u64;
                                work.bytes_copied +=
                                    2 * (f.num_vars + 1) as u64 + 8 * work.scc_vertices;
                                scratch.cut = Some((vars, after.num_components, largest));
                            }
                            let (_, components, largest) = scratch.cut.as_ref().unwrap();
                            self.metrics
                                .insert("cut_components".into(), *components as f64);
                            self.metrics
                                .insert("cut_largest_component".into(), *largest as f64);
                        }
                        self.selectors += start.elapsed();
                        self.selector_cache.profile.bill(
                            &op,
                            &self.owner,
                            work,
                            &mut self.selector_ticks,
                            hit,
                        );
                        self.check_budget(ctx, &spent);
                        self.steps.push(line);
                        continue;
                    }
                    self.exploratory |= matches!(op.as_str(), "assume" | "subst")
                        || (matches!(op.as_str(), "add-clause" | "del-clause")
                            && expanded.split_whitespace().next() != Some("--rup"));
                    let mut probe = None;
                    let mut cached = None;
                    let mut local = None;
                    if op == "fl-local" {
                        let spec = parse_fl_local_spec(&expanded, self.formula.num_vars)?;
                        if spec.mode == FlLocalMode::Cone {
                            if let Some(cone) = &self.selector_cache.scratch.cone {
                                let mut w = Work::default();
                                let hit = cone.matches(&spec, &mut w);
                                if hit {
                                    cached = Some(cone.clone());
                                }
                                self.selector_cache.profile.bill(
                                    "cone-lookup",
                                    &self.owner,
                                    w,
                                    &mut self.selector_ticks,
                                    hit,
                                );
                                if self.check_budget(ctx, &spent) {
                                    break;
                                }
                            }
                        }
                        local = Some(spec);
                    }
                    let outcome = apply_seq_step(
                        &self.formula,
                        ctx.frame,
                        ctx.config,
                        &op,
                        &expanded,
                        &mut self.undo,
                        &mut self.model,
                        &mut probe,
                        local.as_ref(),
                        cached.as_deref(),
                    )?;
                    let (delta, remaining, label) = match &outcome {
                        SeqStepOutcome::Next(f, w, label) => (*w, f.input_lits(), label),
                        SeqStepOutcome::Terminal(_, w, label) => (*w, 0, label),
                    };
                    let mut after = spent;
                    after += delta;
                    let cost = after.cache_ticks() - spent.cache_ticks();
                    let name = match op.as_str() {
                        "pass" => label.as_str(),
                        "fl-local" => {
                            if probe.as_ref().unwrap().mode == "cone" {
                                "fl-local:cone"
                            } else {
                                "fl-local:cands"
                            }
                        }
                        _ => &op,
                    };
                    let profile = &mut self.selector_cache.profile;
                    profile.charge(name, &self.owner, cost);
                    let unchanged = probe.as_ref().is_some_and(|s| s.unchanged);
                    if let Some(st) = probe {
                        let sample = adaptive::Sample {
                            conflicts: st.failed as u64,
                            forced: st.units as u64,
                            ticks: cost,
                            removed: self.formula.input_lits().saturating_sub(remaining) as u64,
                        };
                        // History is part of this atomic probe. If the probe
                        // itself crossed a cap, retain the responsible charge.
                        let probe_crossed = ctx
                            .config
                            .flight
                            .stop(
                                ctx.limit,
                                after.cache_ticks(),
                                ctx.prior.selectors.saturating_add(self.selector_ticks),
                            )
                            .is_some();
                        let w = self.probes.push(sample);
                        profile.bill(
                            "probe-history",
                            &self.owner,
                            w,
                            &mut self.selector_ticks,
                            false,
                        );
                        if probe_crossed {
                            profile.last = name.into();
                            profile.last_ticks = cost;
                        }
                        for (key, v) in [
                            ("probe_ticks", cost),
                            ("probe_selected", st.cands_selected as u64),
                            ("probe_candidates", st.cands_probed as u64),
                            ("probe_polarities", st.polarities_probed as u64),
                            ("probe_forced", st.units as u64),
                            ("probe_conflicts", st.failed as u64),
                            ("probe_equivs", st.equivs as u64),
                            ("probe_bins", st.materialized_bins as u64),
                            ("probe_transient_bins", st.transient_bins as u64),
                            ("probe_published_bins", st.published_bins as u64),
                            (
                                "probe_lits_removed",
                                self.formula.input_lits().saturating_sub(remaining) as u64,
                            ),
                        ] {
                            self.metrics.insert(key.into(), v as f64);
                            *profile.probes.entry(key.into()).or_default() += v;
                        }
                    }
                    match outcome {
                        SeqStepOutcome::Next(f, w, label) => {
                            if op == "pass" {
                                self.removed +=
                                    self.formula.input_lits().saturating_sub(f.input_lits());
                            }
                            self.formula = f;
                            if !unchanged {
                                self.selector_cache.values.clear();
                                self.selector_cache.scratch = Default::default();
                            }
                            self.work += w;
                            self.steps.push(label);
                        }
                        SeqStepOutcome::Terminal(v, w, label) => {
                            if op == "pass" {
                                self.removed += self.formula.input_lits();
                            }
                            self.terminal = Some(v);
                            self.work += w;
                            self.steps.push(label);
                        }
                    }
                }
            }
        }
        if !any {
            return Err("Expected at least one sequence step".into());
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
enum CmpOp {
    Lt,
    Gt,
    Le,
    Ge,
    Eq,
    Ne,
}

#[derive(Clone, Debug)]
enum Number {
    Value(f64),
    Metric(String),
    Binary(char, Box<Number>, Box<Number>),
}
#[derive(Clone, Debug)]
enum CondExpr {
    Compare { lhs: Number, op: CmpOp, rhs: Number },
    Has { sel: String, rank: usize },
    Not(Box<CondExpr>),
    And(Box<CondExpr>, Box<CondExpr>),
    Or(Box<CondExpr>, Box<CondExpr>),
}

fn tokenize_cond(words: &[&str]) -> Vec<String> {
    let mut out = Vec::with_capacity(words.len() + 4);
    for &w in words {
        let mut cur = w;
        while !cur.is_empty() {
            if let Some(rest) = cur.strip_prefix('(') {
                out.push("(".into());
                cur = rest;
                continue;
            }
            if cur == "!has" {
                out.push("!".into());
                out.push("has".into());
                break;
            }
            if cur.starts_with("!(") {
                out.push("!".into());
                out.push("(".into());
                cur = &cur[2..];
                continue;
            }
            if cur.starts_with('!') && cur != "!=" && cur.len() > 1 {
                out.push("!".into());
                cur = &cur[1..];
                continue;
            }
            if let Some(idx) = cur.find(|c| c == '(' || c == ')') {
                if idx > 0 {
                    out.push(cur[..idx].into());
                }
                out.push(cur[idx..idx + 1].into());
                cur = &cur[idx + 1..];
            } else {
                out.push(cur.into());
                break;
            }
        }
    }
    out
}

struct CondParser {
    tokens: Vec<String>,
    pos: usize,
}

impl CondParser {
    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Option<&str> {
        let tok = self.tokens.get(self.pos).map(String::as_str)?;
        self.pos += 1;
        Some(tok)
    }

    fn parse_or(&mut self, depth: usize) -> Result<CondExpr, String> {
        let mut lhs = self.parse_and(depth)?;
        while self.peek() == Some("or") {
            self.next();
            let rhs = self.parse_and(depth)?;
            lhs = CondExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self, depth: usize) -> Result<CondExpr, String> {
        let mut lhs = self.parse_unary(depth)?;
        while self.peek() == Some("and") {
            self.next();
            let rhs = self.parse_unary(depth)?;
            lhs = CondExpr::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self, depth: usize) -> Result<CondExpr, String> {
        if depth > 32 {
            return Err("Condition nesting exceeds 32 levels".into());
        }
        if matches!(self.peek(), Some("not" | "!")) {
            self.next();
            let inner = self.parse_unary(depth + 1)?;
            return Ok(CondExpr::Not(Box::new(inner)));
        }
        self.parse_primary(depth)
    }

    // A parenthesized numeric operand must be followed by arithmetic or a comparator.
    fn numeric_group(&self) -> bool {
        let mut n = 0;
        for (i, tok) in self.tokens[self.pos..].iter().enumerate() {
            match tok.as_str() {
                "(" => n += 1,
                ")" => {
                    n -= 1;
                    if n == 0 {
                        return self.tokens.get(self.pos + i + 1).is_some_and(|x| {
                            matches!(
                                x.as_str(),
                                "+" | "-" | "*" | "/" | "%" | "<" | "<=" | "==" | "!=" | ">" | ">="
                            )
                        });
                    }
                }
                _ => {}
            }
        }
        false
    }
    fn number(&mut self, min: u8, depth: usize) -> Result<Number, String> {
        if depth > 40 {
            return Err("Arithmetic nesting exceeds limit".into());
        }
        let metric = self.next().ok_or("Expected numeric operand")?.to_owned();
        let mut lhs = match metric.as_str() {
            "(" => {
                let value = self.number(0, depth + 1)?;
                if self.next() != Some(")") {
                    return Err("Expected ')' in arithmetic".into());
                }
                value
            }
            "-" => Number::Binary(
                '-',
                Box::new(Number::Value(0.)),
                Box::new(self.number(3, depth + 1)?),
            ),
            _ => {
                if let Ok(v) = metric.parse::<f64>() {
                    if !v.is_finite() {
                        return Err("Invalid threshold".into());
                    }
                    Number::Value(v)
                } else {
                    if !matches!(
                        metric.as_str(),
                        "recent_probe_calls"
                            | "recent_probe_ticks"
                            | "recent_probe_forced"
                            | "recent_probe_conflicts"
                            | "recent_probe_lits_removed"
                            | "probe_candidates"
                            | "probe_polarities"
                            | "probe_forced"
                            | "probe_conflicts"
                            | "probe_bins"
                            | "probe_ticks"
                            | "probe_lits_removed"
                            | "probe_equivs"
                            | "probe_selected"
                            | "probe_transient_bins"
                            | "probe_published_bins"
                            | "cone_vars"
                            | "cone_clauses"
                            | "cone_fraction"
                            | "cut_components"
                            | "cut_largest_component"
                            | "remaining_solver_ticks"
                            | "remaining_selector_ticks"
                            | "remaining_total_ticks"
                            | "selector_fraction"
                            | "selector_ticks"
                            | "solver_ticks"
                            | "total_ticks"
                            | "policy_nodes"
                            | "recent_conflict_rate"
                            | "recent_samples"
                            | "depth"
                            | "n"
                            | "m"
                            | "m2"
                            | "m3"
                            | "m4"
                            | "lits"
                            | "max_len"
                            | "avg_len"
                            | "a_tot"
                            | "a2"
                            | "fss_deficit"
                            | "m2_eff"
                            | "fl_gate"
                    ) {
                        return Err(format!("Unknown Pilot metric '{metric}'"));
                    }
                    Number::Metric(metric)
                }
            }
        };
        loop {
            let power = match self.peek() {
                Some("+" | "-") => 1,
                Some("*" | "/" | "%") => 2,
                _ => break,
            };
            if power < min {
                break;
            }
            let op = self.next().unwrap().chars().next().unwrap();
            let rhs = self.number(power + 1, depth + 1)?;
            lhs = Number::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_primary(&mut self, depth: usize) -> Result<CondExpr, String> {
        match self.peek() {
            Some("(") if !self.numeric_group() => {
                self.next();
                let expr = self.parse_or(depth + 1)?;
                if self.next() != Some(")") {
                    return Err("Expected closing ')' in condition".into());
                }
                Ok(expr)
            }
            Some("has") => {
                self.next();
                let tok = self
                    .next()
                    .ok_or_else(|| "Expected @SELECTOR after 'has'".to_string())?;
                let (sel, rank, neg) = parse_selector_token(tok)?;
                if neg {
                    return Err("Selector negation is not allowed in has @SELECTOR".into());
                }
                Ok(CondExpr::Has {
                    sel: sel.to_string(),
                    rank,
                })
            }
            Some(_) => {
                let lhs = self.number(0, depth)?;
                let op_str = self
                    .next()
                    .ok_or_else(|| "Expected comparison operator".to_string())?
                    .to_string();
                let op = match op_str.as_str() {
                    "<" => CmpOp::Lt,
                    ">" => CmpOp::Gt,
                    "<=" => CmpOp::Le,
                    ">=" => CmpOp::Ge,
                    "==" => CmpOp::Eq,
                    "!=" => CmpOp::Ne,
                    _ => return Err(format!("Unknown comparison '{op_str}'")),
                };
                let rhs = if matches!(&lhs, Number::Metric(m) if m=="fl_gate")
                    && matches!(self.peek(), Some("OPEN" | "CLOSED"))
                {
                    Number::Value(if self.next() == Some("OPEN") {
                        1.0
                    } else {
                        0.0
                    })
                } else {
                    self.number(0, depth)?
                };
                Ok(CondExpr::Compare { lhs, op, rhs })
            }
            None => Err("Unexpected end of condition".into()),
        }
    }
}

fn parse_cond_expr(words: &[&str]) -> Result<CondExpr, String> {
    let tokens = tokenize_cond(words);
    if tokens.len() > 512 {
        return Err("Condition exceeds 512 tokens".into());
    }
    if tokens.is_empty() {
        return Err("Expected condition before 'then'".into());
    }
    let mut parser = CondParser { tokens, pos: 0 };
    let expr = parser.parse_or(0)?;
    if let Some(extra) = parser.peek() {
        return Err(format!("Unexpected token '{extra}' in condition"));
    }
    Ok(expr)
}

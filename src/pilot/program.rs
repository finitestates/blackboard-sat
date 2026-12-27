//! Session-local Pilot programs. Expansion and evaluation use the same scratch frame.
use super::*;

pub(super) type Macros = BTreeMap<String, String>;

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
                | "eval-var"
                | "pass"
                | "split"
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
    pub undo: crate::reduce::UndoStack,
    pub model: Option<Vec<u8>>,
    pub selector_ticks: u64,
    pub removed: usize,
    pub formula: Formula,
    pub work: Work,
    pub steps: Vec<String>,
    pub expanded: Vec<String>,
    pub terminal: Option<&'static str>,
    pub branch: Option<Lit>,
    pub recurse: Option<String>,
    pub finish: Option<Finish>,
    pub selectors: std::time::Duration,
    pub stopped: bool,
    pub stop_reason: Option<&'static str>,
    pub exploratory: bool,
    fuel: usize,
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
        };
        let ctx = Context {
            frame,
            config,
            macros,
            limit,
            prior,
        };
        state.execute(&ctx, text, 0)?;
        Ok(state)
    }

    fn condition(&self, ctx: &Context, metric: &str, op: &str, rhs: &str) -> Result<bool, String> {
        let (s, density, a2, deficit, open, effective) = formula_metrics(
            &self.formula,
            ctx.config.fl_fss_reach,
            ctx.config.fl_fss_metric,
        );
        let mut work = ctx.prior.work;
        work += self.work;
        let selectors = ctx.prior.selectors.saturating_add(self.selector_ticks);
        let total = work.cache_ticks().saturating_add(selectors);
        let value = match metric {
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
            "n" => s.vars as f64,
            "m" => s.clauses as f64,
            "m2" => s.bins as f64,
            "m3" => (self.formula.num_clauses() - s.bins) as f64,
            "a_tot" => density,
            "a2" => a2,
            "fss_deficit" => deficit,
            "m2_eff" => effective,
            "fl_gate" => u8::from(open) as f64,
            _ => return Err(format!("Unknown Pilot metric '{metric}'")),
        };
        let threshold = match (metric, rhs) {
            ("fl_gate", "OPEN") => 1.0,
            ("fl_gate", "CLOSED") => 0.0,
            _ => rhs
                .parse::<f64>()
                .ok()
                .filter(|v| v.is_finite())
                .ok_or("Invalid threshold")?,
        };
        Ok(match op {
            "<" => value < threshold,
            ">" => value > threshold,
            "<=" => value <= threshold,
            ">=" => value >= threshold,
            "==" => value == threshold,
            "!=" => value != threshold,
            _ => return Err(format!("Unknown comparison '{op}'")),
        })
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
            let mut spent = ctx.prior.work;
            spent += self.work;
            if let Some(reason) = ctx.config.flight.stop(
                ctx.limit,
                spent.cache_ticks(),
                ctx.prior.selectors.saturating_add(self.selector_ticks),
            ) {
                self.stopped = true;
                self.stop_reason = Some(reason);
                break;
            }
            match self.fuel.checked_sub(1) {
                Some(f) => self.fuel = f,
                None if ctx.config.solo => {
                    self.stopped = true;
                    self.stop_reason = Some("fuel");
                    break;
                }
                None => return Err("Sequence exceeded 4096 instructions".into()),
            }
            if let Some(body) = ctx.macros.get(step).filter(|_| !step.contains('(')) {
                self.execute(ctx, body, depth + 1)?;
                continue;
            }
            if step.contains('(') && !step.contains(char::is_whitespace) {
                let body = params::bind(ctx.macros, step)?;
                self.execute(ctx, &body, depth + 1)?;
                continue;
            }
            let (op, args) = step.split_once(char::is_whitespace).unwrap_or((step, ""));
            let args = args.trim();
            let op = op.to_ascii_lowercase();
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
                "split" => {
                    let parts: Vec<_> = args.split_whitespace().collect();
                    let [selector, "recurse", name] = parts.as_slice() else {
                        return Err("Expected split LITERAL recurse NAME".into());
                    };
                    if name.contains('(') {
                        params::bind(ctx.macros, name)?;
                    } else if !ctx.macros.contains_key(*name) {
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
                    let arg = resolve_seq_selectors(
                        &self.formula,
                        ctx.config,
                        &op,
                        selector,
                        &mut self.selector_ticks,
                    )?;
                    if selector.contains('@') {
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
                    let lits = parse_assumptions(&arg, &self.formula)?;
                    if lits.len() != 1 {
                        return Err("Expected one split literal".into());
                    }
                    self.branch = Some(lits[0]);
                    self.recurse = Some(name.to_string());
                    let line = format!("split {arg} recurse {name}");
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
                "if" => {
                    let words: Vec<_> = args.split_whitespace().collect();
                    if words.len() < 5 || words[3] != "then" {
                        return Err("Expected if METRIC OP VALUE then STEP [else STEP]".into());
                    }
                    let mut arms = words[4..].split(|w| *w == "else");
                    let yes = arms.next().unwrap();
                    let no = arms.next();
                    if yes.is_empty()
                        || no.is_some_and(|a| a.is_empty())
                        || arms.next().is_some()
                        || yes[0] == "if"
                        || no.is_some_and(|a| a[0] == "if")
                    {
                        return Err("Use named macros for nested conditionals".into());
                    }
                    let arm = if self.condition(ctx, words[0], words[1], words[2])? {
                        Some(yes)
                    } else {
                        no
                    };
                    if let Some(arm) = arm {
                        self.execute(ctx, &arm.join(" "), depth + 1)?;
                    }
                }
                _ => {
                    let start = Instant::now();
                    let expanded = resolve_seq_selectors(
                        &self.formula,
                        ctx.config,
                        &op,
                        args,
                        &mut self.selector_ticks,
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
                        self.branch = Some(lits[0]);
                        self.steps.push(line);
                        continue;
                    }
                    self.exploratory |= matches!(op.as_str(), "assume" | "subst")
                        || (matches!(op.as_str(), "add-clause" | "del-clause")
                            && expanded.split_whitespace().next() != Some("--rup"));
                    match apply_seq_step(
                        &self.formula,
                        ctx.frame,
                        ctx.config,
                        &op,
                        &expanded,
                        &mut self.undo,
                        &mut self.model,
                    )? {
                        SeqStepOutcome::Next(f, w, label) => {
                            if op == "pass" {
                                self.removed +=
                                    self.formula.input_lits().saturating_sub(f.input_lits());
                            }
                            self.formula = f;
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

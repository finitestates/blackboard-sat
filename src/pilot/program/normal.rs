//! A normalization scope owns one board, scratch area and lift stack.
//! Compile the entire recipe before executing it, including unreachable arms.
use super::*;
use crate::reduce::{normalize_with, ReduceCtx, Tier0Step};
use crate::reduce::{ResidualCounts, SccMode};

enum Op {
    Guard(CondExpr, usize, Option<usize>),
    Compact(bool),
    Scc(SccMode),
    Fixpoint(usize),
    Macro(String, Vec<usize>),
}
impl Op {
    fn parse<'a>(
        text: &'a str,
        macros: &'a Macros,
        held: usize,
        limit: usize,
    ) -> Result<Vec<Self>, String> {
        enum Task<'a> {
            Read(&'a str, usize),
            Leave(&'a str),
        }
        reserve_slots(held + 1, limit)?;
        let mut active = BTreeSet::new();
        let mut queue = vec![Task::Read(text, 0)];
        let mut code = vec![Self::Compact(false)];
        let mut bytes = 0usize;
        let mut guard_slots = 0usize;
        while let Some(task) = queue.pop() {
            let (text, id) = match task {
                Task::Leave(name) => {
                    active.remove(name);
                    continue;
                }
                Task::Read(s, id) => (s.trim(), id),
            };
            // Prefix lowering only consumes the keyword and separator.
            let scanned = if text.starts_with("fixpoint ") {
                9
            } else {
                text.len()
            };
            bytes = bytes.saturating_add(scanned);
            if bytes > 67_108_864 {
                return Err(format!(
                    "Normalization requested {bytes} scan bytes, available 67108864"
                ));
            }
            if let Some((test, _)) = text
                .strip_prefix("if ")
                .and_then(|s| s.split_once(" then "))
            {
                guard_slots += test.len().div_ceil(4);
                reserve_slots(held + guard_slots + code.len(), limit)?;
            }
            let mut child = |s: &'a str| -> Result<usize, String> {
                let next = code.len();
                if next >= 262_144 {
                    return Err(format!(
                        "Normalization requested {} slots, available 262144",
                        next + 1
                    ));
                }
                reserve_slots(held + guard_slots + next + 1, limit)?;
                queue
                    .try_reserve(2)
                    .map_err(|_| "Normalization queue allocation failed")?;
                code.try_reserve(1)
                    .map_err(|_| "Normalization allocation failed")?;
                code.push(Self::Compact(false));
                queue.push(Task::Read(s, next));
                Ok(next)
            };
            let op = match text {
                "compact" => Self::Compact(true),
                "compact plain" => Self::Compact(false),
                "scc" => Self::Scc(SccMode::Full),
                "scc solve" => Self::Scc(SccMode::Solve),
                "scc equiv" => Self::Scc(SccMode::Equiv),
                _ if text.starts_with("if ") => {
                    let (test, arms) = text[3..]
                        .split_once(" then ")
                        .ok_or("Expected if METRIC OP VALUE then STEP")?;
                    let expr = parse_cond_expr(&test.split_whitespace().collect::<Vec<_>>())?;
                    validate(&expr)?;
                    let (yes, no) = arms
                        .split_once(" else ")
                        .map_or((arms, None), |(a, b)| (a, Some(b)));
                    let no = no.map(&mut child).transpose()?;
                    Self::Guard(expr, child(yes)?, no)
                }
                _ if text.starts_with("fixpoint ") => Self::Fixpoint(child(&text[9..])?),
                _ => {
                    let body=macros.get(text).ok_or_else(||format!("Expected compact, compact plain, scc, fixpoint STEP or a normalization macro, got '{text}'"))?;
                    if !active.insert(text) {
                        return Err(format!("Cyclic normalization macro: {:.96}", text));
                    }
                    let mut ids = vec![];
                    for part in body
                        .split(';')
                        .rev()
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                    {
                        ids.push(child(part)?)
                    }
                    if ids.is_empty() {
                        return Err("Empty normalization macro".into());
                    }
                    queue.insert(queue.len() - ids.len(), Task::Leave(text));
                    ids.reverse();
                    Self::Macro(text.into(), ids)
                }
            };
            code[id] = op;
        }
        Ok(code)
    }
}

#[derive(Clone, Copy, Default)]
struct Cache {
    active: bool,
    lengths: bool,
    binary: bool,
}
impl Cache {
    fn parse(spec: &str) -> Result<(Self, &str), String> {
        let mut c = Self::default();
        let Some((head, tail)) = spec.split_once(' ') else {
            return Ok((c, spec));
        };
        let fields = if head == "cached" {
            "active,lengths"
        } else if let Some(v) = head.strip_prefix("cached=") {
            v
        } else {
            return Ok((c, spec));
        };
        for field in fields.split(',') {
            match field {
                "active" => c.active = true,
                "lengths" => c.lengths = true,
                "binary" => c.binary = true,
                _ => return Err(format!("Unknown residual cache field '{field}'")),
            }
        }
        Ok((c, tail))
    }
}
pub(super) fn require(x: &str, m: &BTreeMap<String, f64>) -> Result<(), String> {
    if x.starts_with("residual_") && !m.contains_key(x) {
        return Err(format!(
            "{x} unavailable. Use normalize cached with the required fields"
        ));
    }
    Ok(())
}
struct Runner<'a> {
    memory: &'a memory::Memory,
    metrics: &'a mut BTreeMap<String, f64>,
    history: &'a mut adaptive::Window,
    track: bool,
    cached: Cache,
    node: u64,
    depth: usize,
    graph_node: &'a mut u64,
    graph_cost: &'a mut u64,
    selectors: &'a mut u64,
    prior: u64,
    limits: FlightLimits,
    profile: &'a mut flight::Profile,
    fuel: &'a mut usize,
    spent: Work,
    limit: Option<u64>,
    stopped: bool,
    clean: bool,
    cost: u64,
}
impl Runner<'_> {
    fn charge(&mut self, label: &str, owner: &str, w: Work) {
        let mut sum = self.spent;
        sum += w;
        let cost = sum.cost();
        self.profile.charge(label, owner, cost - self.cost);
        self.cost = cost;
        self.stopped = self
            .limits
            .stop(self.limit, cost, self.prior.saturating_add(*self.selectors))
            .is_some();
    }
    fn bill(&mut self, label: &str, owner: &str, w: Work) {
        self.profile.bill(label, owner, w, self.selectors, false);
        self.stopped = self
            .limits
            .stop(
                self.limit,
                self.cost,
                self.prior.saturating_add(*self.selectors),
            )
            .is_some();
    }
    fn run(
        &mut self,
        ctx: &mut ReduceCtx,
        code: &[Op],
        owner: &str,
    ) -> Result<Option<Tier0Step>, String> {
        let mut todo = Vec::new();
        todo.try_reserve_exact(code.len() + 1)
            .map_err(|_| "Normalization task allocation failed")?;
        todo.push((0, owner, false));
        while let Some((id, owner, recheck)) = todo.pop() {
            if recheck {
                if !self.clean {
                    todo.extend([(id, owner, true), (id, owner, false)])
                }
                continue;
            }
            let op = &code[id];
            if self.stopped || *self.fuel == 0 {
                return Ok(None);
            }
            *self.fuel -= 1;
            match op {
                Op::Guard(expr, yes, no) => {
                    if !self.clean {
                        return Err("Normalization conditions require stable compaction".into());
                    }
                    let ok = self.condition(ctx, expr, owner)?;
                    trace::record(self.node, self.depth, "branch", 0, || {
                        if self.stopped {
                            "budget"
                        } else if ok {
                            "then"
                        } else if no.is_some() {
                            "else"
                        } else {
                            "skip"
                        }
                        .into()
                    });
                    if self.stopped {
                        return Ok(None);
                    }
                    if ok {
                        todo.push((*yes, owner, false))
                    } else if let Some(other) = no {
                        todo.push((*other, owner, false))
                    }
                }
                Op::Macro(name, body) => {
                    *self.profile.invocations.entry(name.clone()).or_default() += 1;
                    todo.extend(body.iter().rev().map(|id| (*id, name.as_str(), false)))
                }
                Op::Fixpoint(body) => todo.extend([(*body, owner, true), (*body, owner, false)]),
                Op::Compact(_) | Op::Scc(_) => {
                    let mut counts = ResidualCounts::default();
                    counts.active = self.cached.active;
                    counts.binary = self.cached.binary;
                    counts.lengths = self.cached.lengths;
                    let before = ctx.epoch();
                    let (u, e) = ctx.publications();
                    let old = ctx.residual().input_lits();
                    let prior_cost = self.cost;
                    let scc_ran = match op {
                        Op::Scc(mode) => {
                            let cur = ctx.residual();
                            let all_bin = *mode != SccMode::Solve
                                || self
                                    .metrics
                                    .get("residual_all_binary")
                                    .map(|v| *v == 1.)
                                    .unwrap_or_else(|| {
                                        (0..cur.num_clauses()).all(|i| cur.clause(i).len() == 2)
                                    });
                            all_bin && (0..cur.num_clauses()).any(|i| cur.clause(i).len() == 2)
                        }
                        _ => false,
                    };
                    let (label, result) = match op {
                        Op::Compact(resolve) => (
                            if *resolve { "compact" } else { "compact:plain" },
                            ctx.compact_once(
                                *resolve,
                                (counts.active || counts.binary || counts.lengths)
                                    .then_some(&mut counts),
                            ),
                        ),
                        _ => {
                            if !self.clean {
                                return Err(
                                "scc requires a stable compact sweep. Use fixpoint compact first"
                                    .into(),
                            );
                            }
                            let Op::Scc(mode) = op else { unreachable!() };
                            (
                                "scc",
                                ctx.scc_once(
                                    *mode,
                                    self.metrics.get("residual_all_binary").map(|v| *v == 1.),
                                ),
                            )
                        }
                    };
                    self.charge(label, owner, ctx.normal_work());
                    let (nu, ne) = ctx.publications();
                    let cost = self.cost - prior_cost;
                    let step = match op {
                        Op::Scc(SccMode::Equiv) => "scc equiv",
                        Op::Scc(SccMode::Solve) => "scc solve",
                        _ => label,
                    };
                    trace::primitive(
                        self.node,
                        self.depth,
                        step,
                        cost,
                        nu - u,
                        ne - e,
                        ctx.residual().num_clauses(),
                    );
                    let units = nu - u;
                    let equivs = ne - e;
                    let mut add =
                        |k: &str, v: u64| *self.metrics.entry(k.into()).or_default() += v as f64;
                    if label == "scc" {
                        add("scc_calls", 1);
                        add("scc_cost", cost);
                        add("scc_equivs", equivs as u64);
                        add("scc_units", units as u64);
                        let (key, code) = match result {
                            Tier0Step::Sat(_) => ("models", 2),
                            Tier0Step::Unsat => ("conflicts", 1),
                            _ if !scc_ran => ("skipped", 3),
                            _ if equivs + units == 0 => ("idle", 4),
                            _ => ("productive", 5),
                        };
                        trace::record(self.node, self.depth, "outcome", 0, || key.into());
                        add(&format!("scc_{key}"), 1);
                        *self.profile.probes.entry(format!("scc_{key}")).or_default() += 1;
                        *self.profile.probes.entry("scc_equivs".into()).or_default() +=
                            equivs as u64;
                        if self.track {
                            let mut w = self.history.push(adaptive::Sample {
                                conflicts: code,
                                forced: units as u64,
                                removed: equivs as u64,
                                cost: cost,
                            });
                            w.tick(1);
                            if code != 3 {
                                *self.graph_node = self.node;
                                *self.graph_cost = self
                                    .cost
                                    .saturating_add(self.prior)
                                    .saturating_add(*self.selectors);
                                w.tick(1);
                            }
                            let before = *self.selectors;
                            self.bill("scc-history", owner, w);
                            trace::record(
                                self.node,
                                self.depth,
                                "history",
                                *self.selectors - before,
                                || format!("push {key} samples={}", self.history.0.len()),
                            );
                        }
                    } else {
                        add("compact_rounds", 1);
                        add("compact_cost", cost);
                        add("compact_units", units as u64);
                        add("compact_equivs", equivs as u64);
                        add(
                            "compact_removed",
                            old.saturating_sub(ctx.residual().input_lits()) as u64,
                        );
                    }
                    // As for cumulative profile counters, expose the already observed
                    // deltas. Reading the resulting metric is a charged operation.
                    let last: &[(&str, u64)] = if label == "scc" {
                        &[
                            ("last_scc_cost", cost),
                            ("last_scc_equivs", equivs as u64),
                            ("last_scc_units", units as u64),
                            (
                                "last_scc_productive",
                                u64::from(
                                    matches!(result, Tier0Step::Continue)
                                        && scc_ran
                                        && equivs + units > 0,
                                ),
                            ),
                        ]
                    } else {
                        &[
                            ("last_compact_cost", cost),
                            (
                                "last_compact_removed",
                                old.saturating_sub(ctx.residual().input_lits()) as u64,
                            ),
                            ("last_compact_units", units as u64),
                            ("last_compact_equivs", equivs as u64),
                        ]
                    };
                    for &(key, v) in last {
                        self.metrics.insert(key.into(), v as f64);
                    }
                    if label != "scc" {
                        if counts.active {
                            self.metrics.insert("residual_n".into(), counts.n as f64);
                        }
                        if counts.binary && !counts.lengths {
                            self.metrics
                                .insert("residual_all_binary".into(), (!counts.mixed) as u8 as f64);
                        }
                        if counts.lengths {
                            for (k, v) in [
                                ("residual_m2", counts.m2),
                                ("residual_m3", counts.m3),
                                ("residual_long", counts.long),
                                ("residual_all_binary", (counts.m3 + counts.long == 0) as u64),
                            ] {
                                self.metrics.insert(k.into(), v as f64);
                            }
                        }
                    }
                    // A publication invalidates earlier clauses even if none of
                    // their bytes changed. Never expose a dirty board to search.
                    self.clean = before == ctx.epoch();
                    if !matches!(result, Tier0Step::Continue) {
                        return Ok(Some(result));
                    }
                }
            }
        }
        Ok(Some(Tier0Step::Continue))
    }
}

impl Program {
    pub(super) fn normalize(
        &mut self,
        ctx: &Context,
        spec: &str,
        spent: Work,
        _depth: usize,
    ) -> Result<Option<SeqStepOutcome>, String> {
        let label = format!("normalize {spec}");
        let (track, spec) = spec
            .strip_prefix("track ")
            .map_or((false, spec), |s| (true, s));
        let (cached, spec) = Cache::parse(spec)?;
        self.metrics.retain(|k, _| !known(k));
        let op = Op::parse(spec, ctx.macros, self.bulk.held, self.bulk.slots)?;
        let mut runner = Runner {
            track,
            cached,
            node: ctx.prior.nodes,
            depth: ctx.frame.depth,
            graph_node: &mut self.graph_node,
            graph_cost: &mut self.graph_cost,
            memory: &self.memory,
            history: &mut self.scc_history,
            metrics: &mut self.metrics,
            selectors: &mut self.selector_cost,
            prior: ctx.prior.selectors,
            limits: ctx.config.flight,
            profile: &mut self.selector_cache.profile,
            fuel: &mut self.fuel,
            spent,
            limit: ctx.limit,
            stopped: false,
            clean: false,
            cost: spent.cost(),
        };
        let mut started = false;
        let (outcome, work) = normalize_with(&self.formula, |session| {
            started = true;
            runner.charge("normalize:init", &self.owner, session.normal_work());
            trace::record(
                runner.node,
                runner.depth,
                "init",
                runner.cost - spent.cost(),
                || "normalize".into(),
            );
            let result = runner.run(session, &op, &self.owner)?;
            if matches!(result, Some(Tier0Step::Continue)) && !runner.clean {
                if runner.stopped {
                    return Ok(None);
                }
                return Err("Uncommitted normalization facts. Wrap the recipe in fixpoint".into());
            }
            Ok(result)
        })?;
        if !started {
            runner.charge("normalize:init", &self.owner, work);
            trace::record(
                runner.node,
                runner.depth,
                "init",
                runner.cost - spent.cost(),
                || "terminal UNSAT".into(),
            );
        }

        Ok(Some(match outcome {
            None => {
                self.work += work;
                let mut after = spent;
                after += work;
                if !self.check_budget(ctx, &after) {
                    if !ctx.config.solo {
                        return Err(format!(
                            "Sequence exceeded {} instructions",
                            ctx.config.flight.control
                        ));
                    }
                    self.stopped = true;
                    self.stop_reason = Some("control_fuel");
                }
                return Ok(None);
            }
            Some(ReduceOutcome::Sat(m)) => {
                self.model = Some(m);
                SeqStepOutcome::Terminal("SAT", work, label)
            }
            Some(ReduceOutcome::Unsat) => SeqStepOutcome::Terminal("UNSAT", work, label),
            Some(ReduceOutcome::Reduced(f, undo)) => {
                self.undo.append(undo);
                SeqStepOutcome::Next(f, work, label)
            }
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(cnf: &str, step: &str) -> Result<Program, String> {
        let cfg = PilotConfig {
            solo: true,
            ..Default::default()
        };
        let frame = PilotFrame {
            formula: Formula::parse_dimacs(cnf).unwrap(),
            label: String::new(),
            work: Work::default(),
            depth: 0,
            subtree_flags: cfg.start_flags,
            siblings: Siblings::Empty,
            explored_siblings: vec![],
        };
        let macros = Macros::from([
            ("round".into(), "fixpoint compact ; scc".into()),
            ("mine".into(), "normalize fixpoint round".into()),
            ("bad".into(), "compact ; assume 1".into()),
            ("cycle".into(), "cycle".into()),
        ]);
        Program::run(&frame, &cfg, &macros, step, None)
    }
    #[test]
    fn operands_read_derived_clauses_directly() {
        let input = Formula::parse_dimacs("p cnf 4 3\n1 2 0\n-1 3 0\n-2 4 0").unwrap();
        let mut b = crate::reversible::UBoard::with_capacity(&input, 1, 2, 1).unwrap();
        b.bve_step_fwd(1).unwrap();
        let residual = Formula::parse_dimacs("p cnf 4 2\n2 3 0\n-2 4 0").unwrap();
        let metrics = BTreeMap::new();
        let history = adaptive::Window::default();
        for key in ["n", "m", "m2", "big_dual", "big_acyclic"] {
            let mut work = Work::default();
            let mut reference = Work::default();
            assert_eq!(
                operand(key, &b, &metrics, &history, &mut work),
                operand(key, &residual, &metrics, &history, &mut reference),
                "{key}"
            );
            assert_eq!(work, reference);
        }
    }

    #[test]
    fn bounded_active_is_exact_and_charges_the_prefix() {
        let f = Formula::parse_dimacs("p cnf 50 5\n1 0\n-2 0\n1 3 0\n-3 4 0\n4 5 0\n").unwrap();
        for k in 0..=51 {
            let mut w = Work::default();
            assert_eq!(active_at_most(&f, k, &mut w), f.active_vars() <= k);
            if k == 0 {
                assert!(w.cost() > 1);
            }
            if k >= 50 {
                assert_eq!(w.cost(), 1);
            }
        }
    }

    #[test]
    fn suffix_uses_newest_attempts_after_wrap() {
        let mut h = adaptive::Window::default();
        for i in 1..=69 {
            h.push(adaptive::Sample {
                cost: i,
                removed: i,
                conflicts: if i % 2 == 0 { 3 } else { 5 },
                forced: 1,
            });
            for k in [1, 4, 16, 32] {
                let mut w = Work::default();
                let n = i.min(k);
                let cost = read(
                    &format!("recent_scc_graph_cost({k})"),
                    &BTreeMap::new(),
                    &h,
                    &mut w,
                );
                assert_eq!(
                    cost,
                    (i + 1 - n..=i).filter(|v| v % 2 == 1).sum::<u64>() as f64
                );
                assert_eq!(w.cost(), 1 + n);
            }
        }
    }

    fn compare(cnf: &str) {
        let native = run(cnf, "pass t0").unwrap();
        let recipe = run(cnf, "mine").unwrap();
        assert_eq!(native.work, recipe.work, "{cnf}");
        assert_eq!(recipe.selector_cost, 0);
        assert_eq!(native.terminal, recipe.terminal);
        assert_eq!(native.model, recipe.model);
        assert_eq!(
            formula_fingerprint(&native.formula),
            formula_fingerprint(&recipe.formula)
        );
        let rows = &recipe.selector_cache.profile.rows;
        assert_eq!(
            rows.iter()
                .filter(|(k, _)| !k.starts_with("macro:"))
                .map(|(_, v)| v.cost)
                .sum::<u64>(),
            native.work.cost()
        );
    }

    #[test]
    fn native_parity_including_scc_restart_and_early_exits() {
        for cnf in [
            "p cnf 2 0\n",
            "p cnf 2 1\n0\n",
            "p cnf 3 3\n-2 3 0\n-1 2 0\n1 0\n",
            "p cnf 3 2\n1 2 0\n1 -2 0\n",
            "p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n",
            "p cnf 4 4\n1 2 3 0\n-1 2 4 0\n1 -2 4 0\n-1 -2 -3 0\n",
            "p cnf 3 6\n-1 2 0\n-2 3 0\n-3 -1 0\n1 -2 0\n2 -3 0\n3 1 0\n",
        ] {
            compare(cnf)
        }
        let cycle = "p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n";
        compare(cycle);
        let p = run(cycle, "mine").unwrap();
        assert_eq!(p.selector_cache.profile.rows["scc"].calls, 2);
        assert_eq!(p.selector_cache.profile.rows["compact"].calls, 2);
        assert!(!p.selector_cache.profile.rows.contains_key("pass:t0"));
    }
    #[test]
    fn plain_compaction_and_no_scc_are_genuine_ablations() {
        let f = "p cnf 3 2\n1 2 0\n1 -2 0\n";
        let p = run(f, "normalize fixpoint compact plain").unwrap();
        assert!(p.terminal.is_none());
        assert!(!p.selector_cache.profile.rows.contains_key("scc"));
        assert_eq!(p.formula.num_clauses(), 2);
        let full = run(f, "normalize fixpoint compact").unwrap();
        assert_eq!(full.terminal, Some("SAT"));
        assert!(!full.selector_cache.profile.rows.contains_key("scc"));
    }
    #[test]
    fn invalid_recipes_cannot_expose_a_dirty_board() {
        for step in [
            "normalize compact",
            "normalize scc",
            "normalize bad",
            "normalize cycle",
            "normalize fixpoint",
            "normalize pass t0",
            "normalize solve",
            "normalize split 1",
        ] {
            assert!(run("p cnf 3 2\n1 2 0\n1 -2 0\n", step).is_err(), "{step}");
        }
    }
    #[test]
    fn seeded_differential_work_vectors() {
        let mut seed = 173u32;
        let mut next = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            seed
        };
        for i in 0..128 {
            let count = 3 + i % 14;
            let mut cnf = format!("p cnf 7 {count}\n");
            for _ in 0..count {
                for _ in 0..(1 + next() % 4) {
                    let raw = next();
                    let lit = (1 + raw % 7) as i32;
                    cnf.push_str(&format!("{} ", if raw >> 31 == 0 { lit } else { -lit }));
                }
                cnf.push_str("0\n");
            }
            compare(&cnf)
        }
    }
}

fn suffix(x: &str) -> Option<(&str, usize)> {
    let (name, k) = x.strip_suffix(')')?.split_once('(')?;
    if !name.starts_with("recent_scc_") {
        return None;
    }
    Some((name, k.parse().ok()?))
}
pub(super) fn known(x: &str) -> bool {
    let x = suffix(x).map_or(x, |v| v.0);
    matches!(
        x,
        "last_scc_cost"
            | "last_scc_equivs"
            | "last_scc_units"
            | "last_scc_productive"
            | "last_compact_cost"
            | "last_compact_removed"
            | "last_compact_units"
            | "last_compact_equivs"
            | "nodes_since_scc"
            | "cost_since_scc"
            | "recent_scc_graphs"
            | "recent_scc_attempts"
            | "recent_scc_graph_cost"
            | "residual_n"
            | "residual_m2"
            | "residual_m3"
            | "residual_long"
            | "residual_all_binary"
            | "scc_models"
            | "scc_conflicts"
            | "scc_skipped"
            | "scc_idle"
            | "scc_productive"
            | "recent_scc_models"
            | "recent_scc_skipped"
            | "recent_scc_idle"
            | "recent_scc_productive"
            | "compact_rounds"
            | "compact_units"
            | "compact_equivs"
            | "compact_removed"
            | "compact_cost"
            | "scc_calls"
            | "scc_units"
            | "scc_equivs"
            | "scc_cost"
            | "recent_scc_calls"
            | "recent_scc_cost"
            | "recent_scc_units"
            | "recent_scc_equivs"
            | "recent_scc_conflicts"
    )
}
pub(super) fn read(x: &str, m: &BTreeMap<String, f64>, h: &adaptive::Window, w: &mut Work) -> f64 {
    if let Some((name, k)) = suffix(x) {
        let len = h.0.len();
        let n = len.min(k);
        if matches!(name, "recent_scc_calls" | "recent_scc_attempts") {
            w.tick(1);
            return n as f64;
        }
        w.tick(1 + n as u64);
        // Cursor is zero before the first wrap, otherwise points to oldest.
        let mut sum = 0.;
        for i in 0..n {
            let sample = &h.0[(h.1 + len - 1 - i) % len];
            let code = sample.conflicts;
            sum += match name {
                "recent_scc_equivs" => sample.removed,
                "recent_scc_units" => sample.forced,
                "recent_scc_cost" => sample.cost,
                "recent_scc_graph_cost" => {
                    if code != 3 {
                        sample.cost
                    } else {
                        0
                    }
                }
                "recent_scc_graphs" => u64::from(code != 3),
                "recent_scc_conflicts" => u64::from(code == 1),
                "recent_scc_models" => u64::from(code == 2),
                "recent_scc_skipped" => u64::from(code == 3),
                "recent_scc_idle" => u64::from(code == 4),
                "recent_scc_productive" => u64::from(code == 5),
                _ => unreachable!(),
            } as f64;
        }
        return sum;
    }
    let key = match x {
        "recent_scc_calls" | "recent_scc_attempts" => "recent_probe_calls",
        "recent_scc_graphs" | "recent_scc_graph_cost" => {
            w.tick(1 + h.0.len() as u64);
            return h
                .0
                .iter()
                .filter(|s| s.conflicts != 3)
                .map(|s| {
                    if x == "recent_scc_graphs" {
                        1.
                    } else {
                        s.cost as f64
                    }
                })
                .sum();
        }
        "recent_scc_cost" => "recent_probe_cost",
        "recent_scc_units" => "recent_probe_forced",
        "recent_scc_equivs" => "recent_probe_lits_removed",
        "recent_scc_conflicts"
        | "recent_scc_models"
        | "recent_scc_skipped"
        | "recent_scc_idle"
        | "recent_scc_productive" => {
            let code = match x {
                "recent_scc_conflicts" => 1,
                "recent_scc_models" => 2,
                "recent_scc_skipped" => 3,
                "recent_scc_idle" => 4,
                _ => 5,
            };
            w.tick(1 + h.0.len() as u64);
            return h.0.iter().filter(|s| s.conflicts == code).count() as f64;
        }
        _ => return m.get(x).copied().unwrap_or(0.),
    };
    h.metric(key, w)
}

pub(super) fn operand(
    x: &str,
    f: &impl crate::reversible::BoardView,
    m: &BTreeMap<String, f64>,
    h: &adaptive::Window,
    w: &mut Work,
) -> f64 {
    if let Ok(v) = x.parse::<u64>() {
        return v as f64;
    }
    if known(x) {
        return read(x, m, h, w);
    }
    let count = f.indexed_count();
    if x == "m" {
        return (count + f.separate_units().len()) as f64;
    }
    if x == "n" {
        return extra::Extra::default().active(f, w).len() as f64;
    }
    let graph = x != "m2";
    let mut bins = 0;
    let mut dual = 0;
    let mut flags = if graph {
        w.tick((f.num_vars() + 1) as u64);
        vec![0u8; f.num_vars() + 1]
    } else {
        vec![]
    };
    for i in 0..count {
        let c = f.indexed_clause(i);
        if c.len() != 2 {
            continue;
        }
        bins += 1;
        if graph {
            for &l in c {
                let slot = &mut flags[lit_var(l)];
                let before = *slot;
                *slot |= 1 << (l & 1);
                if before != 3 && *slot == 3 {
                    // A directed cycle needs an incoming and outgoing edge at
                    // every participating literal, hence both signs of its variable.
                    if x == "big_acyclic" {
                        w.tick(i as u64 + 1);
                        return 0.;
                    }
                    dual += 1;
                }
            }
        }
    }
    w.tick(count.max(1) as u64);
    match x {
        "big_acyclic" => 1.,
        "big_dual" => dual as f64,
        _ => bins as f64,
    }
}

pub(in crate::pilot) fn compare(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    args: &str,
) -> Result<String, String> {
    let mut rows = vec![];
    let macros = Macros::from([("round".into(), "fixpoint compact ; scc".into())]);
    let mut config = cfg.clone();
    config.flight = Default::default();
    let args = if args.is_empty() {
        "plain compact full"
    } else {
        args
    };
    for name in args.split_whitespace() {
        let spec = match name {
            "plain" => "normalize fixpoint compact plain",
            "compact" => "normalize fixpoint compact",
            "full" => "normalize fixpoint round",
            _ => return Err("Expected plain, compact or full".into()),
        };
        let p = Program::run(frame, &config, &macros, spec, None)?;
        if p.stopped {
            return Err("Normalization comparison stopped".into());
        }
        let sum = |k: &str| {
            ["compact", "scc"]
                .iter()
                .map(|s| p.metrics.get(&format!("{s}_{k}")).copied().unwrap_or(0.) as u64)
                .sum::<u64>()
        };
        let residual = if p.terminal.is_some() {
            "null".into()
        } else {
            format!(
                r#"{{"n":{},"lits":{},"hash":"{}"}}"#,
                p.formula.active_vars(),
                p.formula.input_lits(),
                formula_fingerprint(&p.formula)
            )
        };
        let verdict = p.terminal.unwrap_or("OPEN");
        if cfg.json_mode {
            let metrics = p
                .metrics
                .iter()
                .map(|(k, v)| format!(r#""{k}":{v}"#))
                .collect::<Vec<_>>()
                .join(",");
            rows.push(format!(r#"{{"name":"{name}","verdict":"{verdict}","units":{},"equivs":{},"residual":{residual},"metrics":{{{metrics}}},"cost":{},"work":{}}}"#,sum("units"),sum("equivs"),p.work.cost(),p.work.to_json_object()))
        } else {
            rows.push(format!(
                "{name} {verdict}  {} cost  {} units  {} equivalences  residual {residual}",
                p.work.cost(),
                sum("units"),
                sum("equivs")
            ))
        }
    }
    Ok(if cfg.json_mode {
        format!(
            r#"{{"event":"compare_normalize","rows":[{}]}}"#,
            rows.join(",")
        )
    } else {
        rows.join("\n")
    })
}

fn validate(expr: &CondExpr) -> Result<(), String> {
    fn valid(n: &Number) -> bool {
        match n {
            Number::Value(_) => true,
            Number::Metric(x) => {
                memory::feedback(x)
                    || x.starts_with("get(")
                    || known(x)
                    || matches!(x.as_str(), "m" | "m2" | "n" | "big_dual" | "big_acyclic")
            }
            Number::Binary(..) => true,
            Number::Code(items) => items.iter().all(valid),
        }
    }
    match expr {
        CondExpr::Compare { lhs, rhs, .. } if valid(lhs) && valid(rhs) => Ok(()),
        CondExpr::AtMost(_) => Ok(()),
        CondExpr::Code(items) => items.iter().try_for_each(validate),
        CondExpr::Not(_) | CondExpr::And(..) | CondExpr::Or(..) => Ok(()),
        _ => Err("Unsupported normalization predicate".into()),
    }
}
impl Runner<'_> {
    fn number(
        &self,
        f: &impl crate::reversible::BoardView,
        n: &Number,
        w: &mut Work,
    ) -> Result<f64, String> {
        let mut state = w;
        eval_number_with(
            n,
            &mut state,
            &mut |w, x| {
                if let Some(v) = self.memory.numeric(x, w)? {
                    return Ok(v);
                }
                require(x, self.metrics)?;
                if x == "nodes_since_scc" {
                    w.tick(1);
                    return Ok(self.node.saturating_sub(*self.graph_node) as f64);
                }
                if x == "cost_since_scc" {
                    w.tick(1);
                    return Ok(self
                        .cost
                        .saturating_add(self.prior)
                        .saturating_add(*self.selectors)
                        .saturating_sub(*self.graph_cost) as f64);
                }
                Ok(operand(x, f, self.metrics, self.history, w))
            },
            &mut |w| w.tick(1),
            |e| e,
        )
    }
    fn condition(&mut self, ctx: &ReduceCtx, e: &CondExpr, owner: &str) -> Result<bool, String> {
        eval_cond_with(
            e,
            self,
            &mut |p, c| p.condition_leaf(ctx, c, owner),
            &|p| p.stopped,
            &mut |p, op| trace::record(p.node, p.depth, "short_circuit", 0, || op.into()),
        )
    }

    fn condition_leaf(
        &mut self,
        ctx: &ReduceCtx,
        e: &CondExpr,
        owner: &str,
    ) -> Result<bool, String> {
        Ok(match e {
            CondExpr::AtMost(k) => {
                let mut w = Work::default();
                let ok = active_at_most(ctx.residual(), *k, &mut w);
                let before = *self.selectors;
                self.bill("normalize:guard", owner, w);
                trace::record(
                    self.node,
                    self.depth,
                    "guard",
                    *self.selectors - before,
                    || format!("active-at-most {k} = {ok} ticks={}", w.ticks),
                );
                ok
            }
            CondExpr::Compare { lhs, op, rhs } => {
                let mut w = Work::new(1);
                let a = self.number(ctx.residual(), lhs, &mut w)?;
                let b = self.number(ctx.residual(), rhs, &mut w)?;
                let before = *self.selectors;
                self.bill("normalize:guard", owner, w);
                trace::record(
                    self.node,
                    self.depth,
                    "guard",
                    *self.selectors - before,
                    || format!("{lhs:?}={a} {op:?} {rhs:?}={b}"),
                );
                match op {
                    CmpOp::Eq => a == b,
                    CmpOp::Ne => a != b,
                    CmpOp::Ge => a >= b,
                    CmpOp::Gt => a > b,
                    CmpOp::Lt => a < b,
                    CmpOp::Le => a <= b,
                }
            }
            _ => unreachable!(),
        })
    }
}

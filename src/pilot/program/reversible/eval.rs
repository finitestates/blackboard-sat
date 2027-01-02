use super::*;
use ast::{Count, ForBounds, IfCond, ModelSource};
use control::ExprAst;

impl Session<'_> {
    // Keep all expression reads and writes on the production evaluator.
    // A new cache per statement cannot outlive a board mutation.
    pub(super) fn evaluate(
        &mut self,
        locals: &mut Locals,
        expr: &ExprAst,
        target: Option<&str>,
    ) -> ResultStep<i64> {
        self.bulk.held =
            self.memory.slots() + self.undo.len() + memory::array_slots(locals.scratch.len());
        let mut extra = extra::Extra::default();
        let mut occ = None;
        let hook = self.mode == ExecMode::Hook;
        let mut env = control::EvalEnv {
            formula: (!hook).then_some(&self.board),
            scratch: Some(&mut locals.scratch),
            extra: Some(&mut extra),
            occ: Some(&mut occ),
            bulk: Some(&mut self.bulk),
            is_hook: hook,
            is_probe: self.mode == ExecMode::Probe,
            ..Default::default()
        };
        let mut metric = |key: &str, w: &mut Work| {
            if let Some(i) = REGISTERS.iter().position(|&r| r == key) {
                if hook && i >= 6 {
                    return control::unknown(key, w);
                }
                return Ok(match key {
                    "free_der_slots" => self.board.free_der_slots() as i64,
                    "free_der_lits" => self.board.free_der_lits() as i64,
                    "free_ext" => self.board.free_ext() as i64,
                    "used_der_slots" => self.board.used_der_slots() as i64,
                    "remaining_live_slots" | "used_live_slots" => {
                        unreachable!("handled by the shared expression evaluator")
                    }
                    _ => self.registers[i],
                });
            }
            if hook {
                return control::unknown(key, w);
            }
            if key == "depth" {
                return Ok(self.parents.len() as i64);
            }
            if let Some(&n) = locals.probe.get(key) {
                return Ok(n);
            }
            match key {
                "m" | "n" | "m2" | "big_dual" | "big_acyclic" => Ok(super::super::normal::operand(
                    key,
                    &self.board,
                    &BTreeMap::new(),
                    &Default::default(),
                    w,
                ) as i64),
                _ => control::unknown(key, w),
            }
        };
        let result = if let Some(lhs) = target {
            self.memory.assign(
                &self.policy.macros,
                lhs,
                expr,
                &locals.ints,
                &mut self.work,
                &mut self.undo,
                &mut env,
                &mut metric,
            )?;
            0
        } else {
            control::eval_expr(
                expr,
                &locals.ints,
                &self.memory,
                &mut env,
                &mut self.work,
                &mut metric,
            )?
        };
        self.flush_work()?;
        Ok(result)
    }

    pub(super) fn integer(&mut self, s: &str, l: &mut Locals) -> ResultStep<i64> {
        let trimmed = s.trim();
        if let Ok(v) = trimmed.parse::<i64>() {
            return Ok(v);
        }
        if self.mode != ExecMode::Hook && !l.ints.contains_key(trimmed) {
            match trimmed {
                "depth" => return Ok(self.parents.len() as i64),
                "n" => return Ok(self.scratch.metrics(&self.board)[0]),
                "m" => return Ok(self.board.indexed_count() as i64),
                _ => {}
            }
        }
        let expr = self.policy.macros.expression(trimmed)?;
        self.evaluate(l, &expr, None)
    }

    fn number(&mut self, n: &Number, l: &mut Locals) -> ResultStep<f64> {
        // Scalar operands need neither an evaluation stack nor a values stack.
        let scalar = match n {
            Number::Code(code) if code.len() == 1 => &code[0],
            other => other,
        };
        match scalar {
            Number::Value(v) => return Ok(*v),
            Number::Metric(key) => return Ok(self.integer(key, l)? as f64),
            _ => {}
        }
        let value = eval_number_with(
            n,
            self,
            &mut |s, key| Ok(s.integer(key, l)? as f64),
            &mut |s| s.work.tick(1),
            StepError::Fatal,
        )?;
        self.flush_work()?;
        Ok(value)
    }

    fn condition(&mut self, cond: &CondExpr, l: &mut Locals) -> ResultStep<bool> {
        eval_cond_tree(cond, &mut |c| {
            if self.mode == ExecMode::Hook && !matches!(c, CondExpr::Compare { .. }) {
                return Err("Board condition in hook".into());
            }
            Ok(match c {
                CondExpr::Compare { lhs, op, rhs } => {
                    let a = self.number(lhs, l)?;
                    let b = self.number(rhs, l)?;
                    match op {
                        CmpOp::Lt => a < b,
                        CmpOp::Gt => a > b,
                        CmpOp::Le => a <= b,
                        CmpOp::Ge => a >= b,
                        CmpOp::Eq => a == b,
                        CmpOp::Ne => a != b,
                    }
                }
                CondExpr::AtMost(k) => self.active()?.len() <= *k,
                CondExpr::Has { sel, rank } => match self.select(sel, *rank) {
                    Ok(_) => true,
                    Err(StepError::Target(..)) => false,
                    Err(e) => return Err(e),
                },
                CondExpr::Active { target } => {
                    self.operands(target, l)?.iter().all(|&v| self.live(v))
                }
                _ => return Err("Invalid condition leaf".into()),
            })
        })
    }

    fn active(&mut self) -> ResultStep<Arc<Vec<i64>>> {
        let vars = extra::Extra::default().active(&self.board, &mut self.work);
        self.flush_work()?;
        Ok(vars)
    }

    pub(super) fn arguments(
        &mut self,
        text: &str,
        l: &mut Locals,
    ) -> ResultStep<(String, Vec<i64>)> {
        let (name, params) = call(text)?;
        let args = params
            .iter()
            .map(|p| self.integer(p, l))
            .collect::<ResultStep<Vec<_>>>()?;
        let routine = self
            .policy
            .routines
            .get(name)
            .ok_or_else(|| format!("Unknown macro {name}"))?;
        if args.len() != routine.params.len() {
            return Err(format!("Wrong arity for {name}").into());
        }
        Ok((name.to_owned(), args))
    }

    fn invoke(&mut self, name: &str, args: &[i64], level: usize) -> ResultStep<Flow> {
        let r = self.policy.routines.get(name).ok_or("Unknown routine")?;
        let mut local = Locals {
            ints: r.params.iter().cloned().zip(args.iter().copied()).collect(),
            ..Default::default()
        };
        match self.block(&r.code, 0, &mut local, level)? {
            Flow::Return => Ok(Flow::Next),
            f => Ok(f),
        }
    }

    pub(super) fn hook(&mut self, name: &str, args: &[i64]) -> ResultStep<()> {
        let depth = self.enter(ExecMode::Hook)?;
        let result = self.invoke(name, args, 0).and_then(|flow| match flow {
            Flow::Next => Ok(()),
            _ => Err("Invalid hook exit".into()),
        });
        self.leave(depth, result.is_ok())?;
        result
    }

    fn probe(
        &mut self,
        code: &Code,
        body: usize,
        budget: Option<u64>,
        l: &mut Locals,
        level: usize,
    ) -> ResultStep<Flow> {
        let depth = self.enter(ExecMode::Probe)?;
        let handles = l.handles.clone();
        let before = self.scratch.metrics(&self.board);
        let prior = self.registers;
        let start = self.board.used_der_slots();
        self.probe_peak = start;
        let parent = self.fuel;
        let limit = budget.unwrap_or(parent).min(parent);
        self.fuel = limit;
        let result = self.block(code, body, l, level);
        let spent = limit - self.fuel;
        self.fuel = parent - spent;
        let after = self.scratch.metrics(&self.board);
        let outcome = match &result {
            Ok(Flow::Answer(None)) => 1,
            Err(StepError::Fatal(s)) if s == TIMEOUT => 2,
            Err(StepError::Target(..)) => 3,
            _ => 0,
        };
        let status = match &result {
            Ok(Flow::Answer(None)) => -1,
            Ok(_) if self.board.active_clause_count() == 0 => 1,
            _ => 0,
        };
        l.probe.insert("probe_status".into(), status);
        for (name, value) in [
            ("m", self.board.active_clause_count()),
            ("n", after[0] as usize),
            ("lits", after[2] as usize),
            (
                "m2",
                self.board.active_cnf().filter(|c| c.len() == 2).count(),
            ),
        ] {
            l.probe.insert(
                format!("probe_{name}_after"),
                if status == 0 { value as i64 } else { 0 },
            );
        }
        let delta = start as i64 - self.board.used_der_slots() as i64;
        self.leave(depth, false)?;
        l.handles = handles;
        self.registers = [
            outcome,
            spent as i64,
            before[0] - after[0],
            before[1] - after[1],
            before[2] - after[2],
            prior[5],
            self.probe_peak as i64,
            delta,
        ];
        if outcome >= 2 {
            return Ok(Flow::Next);
        }
        match result? {
            Flow::Next | Flow::Answer(_) | Flow::Return => Ok(Flow::Next),
            _ => Err("Invalid probe exit".into()),
        }
    }

    fn tick(&mut self) -> ResultStep<()> {
        self.charge(1)?;
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or("Reversible Pilot statement budget exhausted")?;
        Ok(())
    }

    pub(super) fn block(
        &mut self,
        code: &Code,
        id: usize,
        l: &mut Locals,
        level: usize,
    ) -> ResultStep<Flow> {
        if level >= 32 {
            return Err("Reversible Pilot block nesting exceeded".into());
        }
        let mut declared = Vec::new();
        let result = (|| {
            for stmt in &code[id] {
                self.tick()?;
                if let Stmt::Int { name, expr } = stmt {
                    let v = self.evaluate(l, expr, None)?;
                    harness::record("int", self.bulk.held, 0, self.peak_slots)?;
                    declared.push((name.clone(), l.ints.insert(name.clone(), v)));
                    continue;
                }
                let flow = self.statement(code, stmt, l, level + 1);
                self.sample();
                let flow = flow?;
                self.bulk.held =
                    self.memory.slots() + self.undo.len() + memory::array_slots(l.scratch.len());
                harness::record(
                    stmt.operation(),
                    self.bulk.held,
                    self.board.num_vars(),
                    self.peak_slots,
                )?;
                if !matches!(flow, Flow::Next) {
                    return Ok(flow);
                }
            }
            Ok(Flow::Next)
        })();
        for (name, old) in declared.into_iter().rev() {
            if let Some(v) = old {
                l.ints.insert(name, v);
            } else {
                l.ints.remove(&name);
            }
        }
        result
    }

    fn statement(
        &mut self,
        code: &Code,
        stmt: &Stmt,
        l: &mut Locals,
        level: usize,
    ) -> ResultStep<Flow> {
        use Stmt::*;
        let node = self.mode == ExecMode::Node;
        let hook = self.mode == ExecMode::Hook;
        match stmt {
            Noop => {}
            Return => return Ok(Flow::Return),
            Break => return Ok(Flow::Break),
            Continue => return Ok(Flow::Continue),
            Restart if node => return Ok(Flow::Restart),
            ClearScratch => l.scratch.clear(),
            Set { args, rhs } => {
                let lhs = args.split_once('=').ok_or("Invalid assignment")?.0.trim();
                if l.ints.contains_key(lhs) {
                    let value = self.evaluate(l, rhs, None)?;
                    l.ints.insert(lhs.into(), value);
                } else {
                    if self.mode == ExecMode::Probe && !lhs.starts_with("scratch[") {
                        return Err("Persistent write in probe".into());
                    }
                    self.evaluate(l, rhs, Some(lhs))?;
                }
            }
            Extra(op, args) if op == "decay" && self.mode != ExecMode::Probe => {
                let (t, ratio) = args
                    .split_once(char::is_whitespace)
                    .ok_or("Expected table and decay ratio")?;
                let name = t.strip_prefix("table.").ok_or("Expected table.NAME")?;
                let (a, b) = ratio.split_once('/').ok_or("Expected ratio")?;
                let ratio = (self.integer(a, l)?, self.integer(b, l)?);
                let len = self.memory.table_len(name, &mut self.work)?;
                self.bulk.held =
                    self.memory.slots() + self.undo.len() + memory::array_slots(l.scratch.len());
                self.memory.decay(
                    name,
                    ratio,
                    0..len,
                    &mut self.work,
                    &mut self.undo,
                    (self.bulk.held, self.bulk.slots),
                )?;
                self.flush_work()?;
            }
            Let { name, expr } if !hook => {
                let values = self.operands(expr, l)?;
                l.handles.insert(name.clone(), values);
            }
            If { cond, yes, no } => {
                let take = match cond {
                    IfCond::Compiled(c) => self.condition(c, l)?,
                    IfCond::Interpolated(text) => {
                        let s = self.interpolate(text, l)?;
                        self.condition(
                            &parse_cond_expr(&s.split_whitespace().collect::<Vec<_>>())?,
                            l,
                        )?
                    }
                };
                flow::record_guard(code, stmt, *yes, take);
                if let Some(i) = if take { Some(*yes) } else { *no } {
                    return self.block(code, i, l, level);
                }
            }
            Try { primary, fallback } => {
                return match self.block(code, *primary, l, level) {
                    Err(StepError::Target(..)) => self.block(code, *fallback, l, level),
                    result => result,
                }
            }
            Block(i) => return self.block(code, *i, l, level),
            Probe(i, k) if node => return self.probe(code, *i, *k, l, level),
            Loop(body) | While { body, .. } | Repeat { body, .. } | For { body, .. } => {
                let mut values: Box<dyn Iterator<Item = i64>> = match stmt {
                    Repeat { count, .. } => {
                        let n = match count {
                            Count::Compiled(e) => self.evaluate(l, e, None)?,
                            Count::Interpolated(s) => {
                                let s = self.interpolate(s, l)?;
                                self.integer(&s, l)?
                            }
                        };
                        Box::new(0..n)
                    }
                    For { bounds, .. } => match bounds {
                        ForBounds::Active if !hook => {
                            Box::new(self.active()?.as_ref().clone().into_iter())
                        }
                        ForBounds::Range(a, b) => {
                            Box::new(self.evaluate(l, a, None)?..=self.evaluate(l, b, None)?)
                        }
                        _ => return Err("Active domain in hook".into()),
                    },
                    _ => Box::new(std::iter::repeat(0)),
                };
                for v in values.by_ref() {
                    self.tick()?;
                    if let While { cond, .. } = stmt {
                        if !self.condition(cond, l)? {
                            break;
                        }
                    }
                    let saved = if let For { name, .. } = stmt {
                        Some((name, l.ints.insert(name.clone(), v)))
                    } else {
                        None
                    };
                    let result = self.block(code, *body, l, level);
                    if let Some((name, prev)) = saved {
                        if let Some(old) = prev {
                            l.ints.insert(name.clone(), old);
                        } else {
                            l.ints.remove(name);
                        }
                    }
                    match result? {
                        Flow::Next | Flow::Continue => {}
                        Flow::Break => break,
                        other => return Ok(other),
                    }
                }
            }
            ParamCall(text) => {
                let (name, args) = self.arguments(text, l)?;
                return self.invoke(&name, &args, level);
            }
            CallOrPrimitive { op, .. } if self.policy.routines.contains_key(op) => {
                return self.invoke(op, &[], level)
            }
            CallOrPrimitive { op, args, .. } => return self.primitive(op, args, l),
            Interpolated(s) if !hook => {
                let text = self.interpolate(s, l)?;
                let generated = ReversiblePilot::compile(&text).map_err(|e| e.to_string())?;
                return self.block(&generated.routines["rec"].code, 0, l, level);
            }
            Split(spec) if node => return self.partition(spec, l),
            Solve { leaf: true } if node => return self.dfs(),
            Solve2Sat | SolveHorn if node => {
                let solver = if matches!(stmt, Solve2Sat) {
                    poly::solve_2sat_formula(&self.board, &mut self.work)
                } else {
                    poly::solve_horn_formula(&self.board, &mut self.work)
                };
                self.flush_work()?;
                return match solver.map_err(miss)? {
                    Some(m) => self.finish(m),
                    None => Ok(Flow::Answer(None)),
                };
            }
            TryModel { source, range } if node => {
                let (a, b) = range.split_once("..").ok_or("Expected model range")?;
                let (a, b) = (self.integer(a, l)?, self.integer(b, l)?);
                if a < 0 || b < a || b - a >= memory::MAX_ARRAY_LEN as i64 {
                    return Err("Invalid model range".into());
                }
                let vals = (a..=b)
                    .map(|i| match source {
                        ModelSource::Scratch => memory::scratch_get(&l.scratch, i, &mut self.work),
                        ModelSource::Table(name) => self.memory.table_get(name, i, &mut self.work),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let candidate = poly::check_candidate_model(&self.board, &vals, &mut self.work).2;
                self.flush_work()?;
                if let Some(m) = candidate {
                    return self.finish(m);
                }
                return Err(miss("invalid_model"));
            }
            _ => return Err(format!("Statement unavailable in {:?}", self.mode).into()),
        }
        Ok(Flow::Next)
    }

    fn interpolate(&mut self, text: &str, l: &mut Locals) -> ResultStep<String> {
        let mut out = String::new();
        let mut rest = text;
        while let Some((prefix, expr)) = rest.split_once('{') {
            let (e, tail) = expr.split_once('}').ok_or("Unclosed expression")?;
            out.push_str(prefix);
            out.push_str(&self.integer(e, l)?.to_string());
            rest = tail;
        }
        out.push_str(rest);
        Ok(out)
    }
}

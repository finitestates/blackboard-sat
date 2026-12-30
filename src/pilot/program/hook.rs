//! Return-hook execution using the Pilot statement grammar and integer evaluator.
use super::*;

struct Hook<'a> {
    memory: &'a mut memory::Memory,
    macros: &'a Macros,
    ints: memory::IntScopes,
    scratch: Vec<i64>,
    locked: BTreeSet<String>,
    captures: BTreeSet<String>,
    stack: Vec<String>,
    loops: usize,
    fuel: usize,
    work: &'a mut Work,
    writes: Vec<String>,
    flow: Option<ControlExit>,
    error_stack: Option<Vec<String>>,
}

pub(in crate::pilot) fn run_hook(
    mem: &mut memory::Memory,
    macros: &Macros,
    call: &str,
    work: &mut Work,
) -> Result<Vec<String>, String> {
    let (name, args, body) = params::hook_call(call, macros)?;
    let formals = params::hook_formals(macros, name)?;
    let mut hook = Hook {
        memory: mem,
        macros,
        ints: Default::default(),
        scratch: Vec::new(),
        locked: BTreeSet::new(),
        captures: formals.iter().map(|s| (*s).to_owned()).collect(),
        stack: vec![name.to_owned()],
        loops: 0,
        fuel: 65_536,
        work,
        writes: Vec::new(),
        flow: None,
        error_stack: None,
    };
    for (formal, value) in formals.iter().zip(args) {
        let value = value
            .parse::<i64>()
            .map_err(|_| "Invalid stored hook capture")?;
        hook.ints.declare(formal, value)?;
    }
    let stmts = ast::parse_seq_with_locals(body, &hook.ints.keys_set())?;
    if let Err(error) = hook.exec(&stmts) {
        let stack = hook
            .error_stack
            .as_ref()
            .unwrap_or(&hook.stack)
            .join(" -> ");
        return Err(format!("in Hook [{stack}]: {error}"));
    }
    Ok(hook.writes)
}

fn consume_fuel(fuel: &mut usize, n: usize) -> Result<(), String> {
    *fuel = fuel
        .checked_sub(n)
        .ok_or("Hook exceeded 65536 operations")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn charge_accepts_exact_remaining_budget() {
        let mut fuel = 3;
        super::consume_fuel(&mut fuel, 3).unwrap();
        assert_eq!(fuel, 0);
        assert!(super::consume_fuel(&mut fuel, 1).is_err());
        assert_eq!(fuel, 0);
    }
}

impl Hook<'_> {
    fn charge(&mut self, n: usize) -> Result<(), String> {
        consume_fuel(&mut self.fuel, n)?;
        self.work.tick(n as u64);
        Ok(())
    }

    fn value(&mut self, text: &str) -> Result<i64, String> {
        let mut bulk = control::Bulk {
            fuel: self.fuel,
            remaining: None,
            interrupted: None,
        };
        let mut env = control::EvalEnv {
            scratch: Some(&mut self.scratch),
            is_hook: true,
            bulk: Some(&mut bulk),
            ..Default::default()
        };
        let result = control::value_in(
            text,
            self.ints.values(),
            self.memory,
            &mut env,
            self.work,
            &mut control::unknown,
        );
        if bulk.interrupted.is_some() {
            return Err("Hook exceeded 65536 operations".into());
        }
        self.fuel = bulk.fuel;
        result
    }

    fn scoped(&mut self, stmts: &[ast::Stmt]) -> Result<(), String> {
        self.ints.push();
        let result = self.exec(stmts);
        self.ints.pop();
        result
    }

    fn exec(&mut self, stmts: &[ast::Stmt]) -> Result<(), String> {
        for stmt in stmts {
            if self.flow.is_some() {
                break;
            }
            let result = self.charge(1).and_then(|_| {
                trace::hook_start(*self.work);
                self.step(stmt)
            });
            if let Err(error) = result {
                if self.error_stack.is_none() {
                    self.error_stack = Some(self.stack.clone());
                }
                return Err(error);
            }
        }
        Ok(())
    }

    fn number(&mut self, n: &Number) -> Result<f64, String> {
        match n {
            Number::Value(v) => Ok(*v),
            Number::Metric(s) => {
                let v = self.value(s)?;
                if v.unsigned_abs() > 1u64 << 53 {
                    return Err("Integer outside exact guard range".into());
                }
                Ok(v as f64)
            }
            Number::Binary(op, a, b) => {
                let a = self.number(a)?;
                let b = self.number(b)?;
                numeric_binary(*op, a, b)
            }
        }
    }

    fn condition(&mut self, c: &CondExpr) -> Result<bool, String> {
        match c {
            CondExpr::Compare { lhs, op, rhs } => {
                let a = self.number(lhs)?;
                let b = self.number(rhs)?;
                Ok(match op {
                    CmpOp::Lt => a < b,
                    CmpOp::Gt => a > b,
                    CmpOp::Le => a <= b,
                    CmpOp::Ge => a >= b,
                    CmpOp::Eq => a == b,
                    CmpOp::Ne => a != b,
                })
            }
            CondExpr::Not(c) => Ok(!self.condition(c)?),
            CondExpr::And(a, b) => Ok(self.condition(a)? && self.condition(b)?),
            CondExpr::Or(a, b) => Ok(self.condition(a)? || self.condition(b)?),
            _ => Err("Selector and formula conditions are unavailable in Hook".into()),
        }
    }

    fn iteration(&mut self, body: &[ast::Stmt]) -> Result<bool, String> {
        self.charge(1)?;
        self.scoped(body)?;
        match self.flow {
            Some(ControlExit::Break) => {
                self.flow = None;
                Ok(false)
            }
            Some(ControlExit::Continue) => {
                self.flow = None;
                Ok(true)
            }
            Some(ControlExit::Return) => Ok(false),
            None => Ok(true),
        }
    }

    fn call(&mut self, name: &str, body: &str) -> Result<(), String> {
        let name = name.split('(').next().unwrap_or(name);
        if self.stack.iter().any(|s| s == name) {
            return Err(format!(
                "Recursive hook helper: {} -> {name}",
                self.stack.join(" -> ")
            ));
        }
        if self.stack.len() >= 24 {
            return Err("Macro recursion or nesting exceeds 24 levels".into());
        }
        let stmts = ast::parse_seq_with_locals(body, &BTreeSet::new())?;
        let saved = std::mem::take(&mut self.ints);
        let locked = std::mem::take(&mut self.locked);
        let captures = std::mem::take(&mut self.captures);
        let loops = std::mem::replace(&mut self.loops, 0);
        self.stack.push(name.to_owned());
        let result = self.exec(&stmts);
        self.stack.pop();
        self.ints = saved;
        self.locked = locked;
        self.captures = captures;
        self.loops = loops;
        if self.flow == Some(ControlExit::Return) {
            self.flow = None;
        }
        result
    }

    fn step(&mut self, stmt: &ast::Stmt) -> Result<(), String> {
        if flow::dispatch(self, stmt)? {
            return Ok(());
        }
        match stmt {
            ast::Stmt::Noop => {}
            ast::Stmt::Interpolated(s) => {
                let op = s.split_whitespace().next().unwrap_or("");
                if matches!(
                    op,
                    "split"
                        | "eqsplit"
                        | "xorsplit"
                        | "clausesplit"
                        | "cubesplit"
                        | "choicesplit"
                        | "factor"
                        | "restart"
                        | "solve"
                        | "solve-leaf"
                        | "solve-2sat"
                        | "solve-horn"
                        | "probe"
                ) {
                    return Err(format!("{op} is unavailable in Hook"));
                }
                if op == "set"
                    && s.strip_prefix("set ").is_some_and(|s| {
                        s.trim_start().starts_with("path.") || s.trim_start().starts_with("path[")
                    })
                {
                    return Err("set path is unavailable in Hook".into());
                }
                let s = self.interpolate(s)?;
                let parsed = ast::parse_step(&s, self.stack.len(), &mut self.ints.keys_set())?;
                self.step(&parsed)?;
            }
            ast::Stmt::ParamCall(s) => {
                let body = params::bind(self.macros, s)?;
                self.call(s, &body)?;
            }
            ast::Stmt::CallOrPrimitive { raw, .. } => {
                let body = self
                    .macros
                    .get(raw)
                    .ok_or_else(|| format!("{raw} is unavailable in Hook"))?;
                self.call(raw, body)?;
            }
            ast::Stmt::Extra(op, args) if op == "decay" => {
                let (name, ratio) = args
                    .split_once(char::is_whitespace)
                    .ok_or("Expected decay table.NAME A/B")?;
                let name = name.strip_prefix("table.").ok_or("Expected table name")?;
                let (a, b) = ratio.trim().split_once('/').ok_or("Expected A/B")?;
                let a = self.value(a)?;
                let b = self.value(b)?;
                let len = self.memory.table_len(name, self.work)?;
                self.charge(len as usize)?;
                self.memory.decay(name, a, b, 0, len, self.work, true)?;
                self.writes.push(format!("decay table.{name} {a}/{b}"));
            }
            other => {
                let op = match other {
                    ast::Stmt::Solve { leaf: true } => "solve-leaf",
                    ast::Stmt::Solve { leaf: false } => "solve",
                    ast::Stmt::Solve2Sat => "solve-2sat",
                    ast::Stmt::SolveHorn => "solve-horn",
                    ast::Stmt::Restart => "restart",
                    ast::Stmt::Probe(_) => "probe",
                    ast::Stmt::Split(spec) => &spec.op,
                    ast::Stmt::Extra(op, _) => op,
                    ast::Stmt::SymChain { .. } => "sym-chain",
                    ast::Stmt::TryModel { .. } => "try-model",
                    _ => "statement",
                };
                return Err(format!("{op} is unavailable in Hook"));
            }
        }
        Ok(())
    }

    fn interpolate(&mut self, mut s: &str) -> Result<String, String> {
        let mut out = String::new();
        while let Some((a, b)) = s.split_once('{') {
            let (expr, tail) = b.split_once('}').ok_or("Missing '}' in interpolation")?;
            out.push_str(a);
            out.push_str(&self.value(expr)?.to_string());
            s = tail;
        }
        out.push_str(s);
        Ok(out)
    }

    fn loop_body(
        &mut self,
        body: &[ast::Stmt],
        cond: Option<&CondExpr>,
        count: Option<i64>,
    ) -> Result<(), String> {
        self.loops += 1;
        let result = (|| {
            let mut left = count;
            loop {
                if left == Some(0) {
                    break;
                }
                self.charge(1)?;
                if let Some(c) = cond {
                    if !self.condition(c)? {
                        break;
                    }
                }
                if let Some(n) = left.as_mut() {
                    *n -= 1;
                }
                if !self.iteration(body)? {
                    break;
                }
            }
            Ok(())
        })();
        self.loops -= 1;
        result
    }
}

impl flow::FlowRunner for Hook<'_> {
    type Error = String;
    fn declare(&mut self, name: &str, expr: &str) -> Result<(), String> {
        if self.locked.contains(name) {
            return Err(format!("Cannot overwrite read-only integer '{name}'"));
        }
        let v = self.value(expr)?;
        self.ints.declare(name, v)?;
        Ok(())
    }
    fn assign(&mut self, args: &str) -> Result<(), String> {
        let (lhs, rhs) = args
            .split_once('=')
            .ok_or("Expected set TARGET = integer")?;
        let lhs = lhs.trim();
        if control::identifier(lhs) {
            if self.locked.contains(lhs)
                || (self.captures.contains(lhs) && self.ints.is_root_declaration(lhs))
            {
                return Err(format!("Cannot overwrite read-only integer '{lhs}'"));
            }
            if !self.ints.contains_key(lhs) {
                return Err(format!("Unknown local integer '{lhs}'"));
            }
            let v = self.value(rhs)?;
            self.ints.assign(lhs, v)?;
        } else {
            // Permission is checked by assign before evaluating the index or RHS.
            let mut bulk = control::Bulk {
                fuel: self.fuel,
                remaining: None,
                interrupted: None,
            };
            let mut env = control::EvalEnv {
                scratch: Some(&mut self.scratch),
                is_hook: true,
                bulk: Some(&mut bulk),
                ..Default::default()
            };
            let result = self.memory.assign(
                args,
                self.ints.values(),
                self.work,
                true,
                &mut env,
                &mut control::unknown,
            );
            if bulk.interrupted.is_some() {
                return Err("Hook exceeded 65536 operations".into());
            }
            self.fuel = bulk.fuel;
            self.writes.push(result?);
        }
        Ok(())
    }
    fn clear(&mut self) -> Result<(), String> {
        self.scratch.clear();
        Ok(())
    }
    fn attempt(&mut self, primary: &[ast::Stmt], _fallback: &[ast::Stmt]) -> Result<(), String> {
        // Hook computations have no recoverable formula-target operations.
        self.scoped(primary)
    }
    fn scope(&mut self, body: &[ast::Stmt]) -> Result<(), String> {
        self.scoped(body)
    }
    fn test(&mut self, cond: &ast::IfCond) -> Result<bool, String> {
        match cond {
            ast::IfCond::Compiled(c) => self.condition(c),
            ast::IfCond::Interpolated(s) => {
                let s = self.interpolate(s)?;
                let c = parse_cond_expr_with_locals(
                    &s.split_whitespace().collect::<Vec<_>>(),
                    &self.ints.keys_set(),
                )?;
                self.condition(&c)
            }
        }
    }
    fn count(&mut self, expr: &str) -> Result<i64, String> {
        self.value(expr)
    }
    fn exit_negative_count(&mut self) -> Result<(), String> {
        Err("Repeat count must be nonnegative".into())
    }
    fn range(&mut self, name: &str, lo: &str, hi: &str, body: &[ast::Stmt]) -> Result<(), String> {
        if lo.is_empty() {
            return Err("for active is unavailable in Hook".into());
        }
        if self.locked.contains(name) {
            return Err(format!("Loop variable '{name}' already bound"));
        }
        let lo = self.value(lo)?;
        let hi = self.value(hi)?;
        if hi >= lo && hi.abs_diff(lo) >= control::MAX_FOR_ITERS {
            return Err("For range exceeds limit".into());
        }
        self.locked.insert(name.to_owned());
        self.loops += 1;
        let result: Result<(), String> = (|| {
            for i in lo..=hi {
                self.ints.push();
                let r = self
                    .ints
                    .declare(name, i)
                    .and_then(|_| self.iteration(body));
                self.ints.pop();
                if !r? {
                    break;
                }
            }
            Ok(())
        })();
        self.loops -= 1;
        self.locked.remove(name);
        result
    }
    fn repeat(
        &mut self,
        body: &[ast::Stmt],
        cond: Option<&CondExpr>,
        count: Option<i64>,
    ) -> Result<(), String> {
        self.loop_body(body, cond, count)
    }
    fn exit(&mut self, flow: ControlExit) -> Result<(), String> {
        if matches!(flow, ControlExit::Break | ControlExit::Continue) && self.loops == 0 {
            return Err("break and continue require a loop in this macro".into());
        }
        self.flow = Some(flow);
        Ok(())
    }
}

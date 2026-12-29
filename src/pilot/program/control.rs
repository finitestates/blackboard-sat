//! Metered integer expressions, factor-graph/trail/array introspection,
//! budget-governed loops, validated handles, and compact chain lowering.
use super::*;

pub(in crate::pilot) const MAX_FOR_ITERS: u64 = 65_536;

pub(in crate::pilot) fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic())
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Optional node-level evaluation context for factor-graph, binding, and scratch array reads.
/// Hooks pass `EvalEnv::default()` (all `None`), while `Program` populates formula, bindings,
/// cached active-variable bitmap, and node-local `scratch`.
#[derive(Default)]
pub(in crate::pilot) struct EvalEnv<'a> {
    pub formula: Option<&'a Formula>,
    pub active: Option<&'a mut Option<Vec<bool>>>,
    pub bindings: Option<&'a BTreeMap<String, Binding>>,
    pub scratch: Option<&'a mut Vec<i64>>,
}

fn isqrt_u64(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let mut x = 1u64 << ((64 - n.leading_zeros()).div_ceil(2));
    loop {
        let next = (x + n / x) >> 1;
        if next >= x {
            return x;
        }
        x = next;
    }
}

// Checked, integer-only Pratt parser. Never route IDs through f64.
struct Expr<'a, 'b> {
    tail: &'a str,
    vars: &'a BTreeMap<String, i64>,
    memory: &'a memory::Memory,
    env: &'a mut EvalEnv<'b>,
    metric: &'a mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
    work: Work,
    validate_only: bool,
    hook_mode: bool,
    hook_locals: Option<&'a BTreeSet<String>>,
}

impl Expr<'_, '_> {
    fn consume(&mut self, c: char) -> Result<(), String> {
        self.tail = self
            .tail
            .trim_start()
            .strip_prefix(c)
            .ok_or_else(|| format!("Expected '{c}'"))?;
        Ok(())
    }

    fn read_ident_arg(&mut self) -> Result<String, String> {
        self.tail = self.tail.trim_start();
        let len = self
            .tail
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let (word, rest) = self.tail.split_at(len);
        self.tail = rest;
        if !identifier(word) {
            return Err(format!("Expected identifier argument, got '{word}'"));
        }
        Ok(word.to_owned())
    }

    fn var_active_val(&mut self, v: i64) -> Result<i64, String> {
        if self.hook_mode {
            return Err("var_active is not available inside hooks".into());
        }
        if self.validate_only {
            return Ok(0);
        }
        let f = self
            .env
            .formula
            .ok_or("var_active requires an active formula")?;
        if v <= 0 || v as usize > f.num_vars {
            self.work.word_ops += 2;
            return Ok(0);
        }
        let slot = self
            .env
            .active
            .as_deref_mut()
            .ok_or("var_active requires active cache")?;
        if slot.is_none() {
            let mut seen = vec![false; f.num_vars + 1];
            self.work.bytes_copied += seen.len() as u64;
            for cid in 0..f.num_clauses() {
                self.work.clause_visits += 1;
                for &l in f.clause(cid) {
                    crate::lit::mark_active(l, &mut seen, &mut self.work);
                }
            }
            for &l in &f.unit_lits {
                crate::lit::mark_active(l, &mut seen, &mut self.work);
            }
            *slot = Some(seen);
        }
        self.work.word_ops += 2;
        Ok(i64::from(slot.as_ref().unwrap()[v as usize]))
    }

    fn binding_scalar(&mut self, name: &str, signed: bool) -> Result<i64, String> {
        if self.hook_mode {
            return Err("Binding accessors are not available inside hooks".into());
        }
        if self.validate_only {
            return Ok(0);
        }
        let bindings = self
            .env
            .bindings
            .ok_or("Binding accessors require node bindings")?;
        let b = bindings
            .get(name)
            .ok_or_else(|| format!("Unknown binding '{name}'"))?;
        self.work.word_ops += 2;
        self.work.bytes_copied += 8;
        let lit = match &b.value {
            Some(SelectorValue::Var(v)) => *v as i64,
            Some(SelectorValue::Lit(l)) => *l,
            Some(SelectorValue::Lits(xs)) if xs.len() == 1 => xs[0],
            _ => {
                return Err(format!(
                    "Binding '{name}' does not hold a single variable or literal"
                ))
            }
        };
        Ok(if signed { lit } else { lit.abs() })
    }

    fn parse(&mut self, min: u8, depth: u8) -> Result<i64, String> {
        if depth > 32 {
            return Err("Integer nesting exceeds 32".into());
        }
        self.tail = self.tail.trim_start();
        self.work.word_ops += 1;
        let mut x = if let Some(rest) = self.tail.strip_prefix('(') {
            self.tail = rest;
            let v = self.parse(0, depth + 1)?;
            self.tail = self
                .tail
                .trim_start()
                .strip_prefix(')')
                .ok_or("Missing ')' in integer")?;
            v
        } else if let Some(rest) = self.tail.strip_prefix('-') {
            self.tail = rest;
            let v = self.parse(3, depth + 1)?;
            if self.validate_only {
                0
            } else {
                v.checked_neg().ok_or("Integer overflow")?
            }
        } else {
            let len = self
                .tail
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count();
            let (word, rest) = self.tail.split_at(len);
            self.tail = rest;
            self.work.word_ops += len as u64;
            if word == "get" && self.tail.starts_with('(') {
                self.tail = &self.tail[1..];
                let i = self.tail.find([',', ')']).ok_or("Expected register")?;
                let scope = self.tail[..i].trim();
                self.tail = &self.tail[i..];
                if self.tail.starts_with(',') {
                    self.tail = &self.tail[1..];
                    let index = self.parse(0, depth + 1)?;
                    self.consume(')')?;
                    if scope == "scratch" {
                        if self.hook_mode {
                            return Err("scratch array is not available inside hooks".into());
                        }
                        if self.validate_only {
                            0
                        } else {
                            let buf = self
                                .env
                                .scratch
                                .as_deref()
                                .ok_or("scratch array is unavailable here")?;
                            memory::scratch_get(buf, index, &mut self.work)?
                        }
                    } else if let Some(tname) = scope.strip_prefix("table.") {
                        memory::table_name(tname)?;
                        if self.validate_only {
                            0
                        } else {
                            self.memory.table_get(tname, index, &mut self.work)?
                        }
                    } else if matches!(scope, "path" | "search") {
                        let key = if self.validate_only {
                            format!("{scope}._0")
                        } else {
                            memory::indexed(scope, index, &mut self.work)?
                        };
                        self.memory.get(&key, &mut self.work)?
                    } else {
                        return Err("Invalid indexed bank".into());
                    }
                } else {
                    self.consume(')')?;
                    self.memory.get(scope, &mut self.work)?
                }
            } else if word == "scratch" && self.tail.starts_with('[') {
                if self.hook_mode {
                    return Err("scratch array is not available inside hooks".into());
                }
                self.consume('[')?;
                let index = self.parse(0, depth + 1)?;
                self.consume(']')?;
                if self.validate_only {
                    0
                } else {
                    let buf = self
                        .env
                        .scratch
                        .as_deref()
                        .ok_or("scratch array is unavailable here")?;
                    memory::scratch_get(buf, index, &mut self.work)?
                }
            } else if word == "table" && self.tail.starts_with('.') {
                self.tail = &self.tail[1..];
                let tname = self.read_ident_arg()?;
                memory::table_name(&tname)?;
                self.consume('[')?;
                let index = self.parse(0, depth + 1)?;
                self.consume(']')?;
                if self.validate_only {
                    0
                } else {
                    self.memory.table_get(&tname, index, &mut self.work)?
                }
            } else if matches!(word, "path" | "search") && self.tail.starts_with('[') {
                self.consume('[')?;
                let index = self.parse(0, depth + 1)?;
                self.consume(']')?;
                let key = if self.validate_only {
                    format!("{word}._0")
                } else {
                    memory::indexed(word, index, &mut self.work)?
                };
                self.memory.get(&key, &mut self.work)?
            } else if word == "table_len" && self.tail.starts_with('(') {
                self.consume('(')?;
                let name = self.read_ident_arg()?;
                self.consume(')')?;
                memory::table_name(&name)?;
                if self.validate_only {
                    0
                } else {
                    self.memory.table_len(&name, &mut self.work)?
                }
            } else if word == "path_lit" && self.tail.starts_with('(') {
                self.consume('(')?;
                let idx = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    self.memory.trail_lit(idx, &mut self.work)?
                }
            } else if word == "clause_len" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("clause_len is not available inside hooks".into());
                }
                self.consume('(')?;
                let cid = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    let f = self.env.formula.ok_or("clause_len requires a formula")?;
                    if cid < 0 || cid as usize >= f.num_clauses() {
                        return Err("Clause index out of range".into());
                    }
                    self.work.clause_visits += 1;
                    self.work.word_ops += 2;
                    f.clause(cid as usize).len() as i64
                }
            } else if word == "clause_lit" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("clause_lit is not available inside hooks".into());
                }
                self.consume('(')?;
                let cid = self.parse(0, depth + 1)?;
                self.consume(',')?;
                let pos = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    let f = self.env.formula.ok_or("clause_lit requires a formula")?;
                    if cid < 0 || cid as usize >= f.num_clauses() {
                        return Err("Clause index out of range".into());
                    }
                    let cl = f.clause(cid as usize);
                    if pos < 0 || pos as usize >= cl.len() {
                        return Err("Clause literal index out of range".into());
                    }
                    self.work.literal_reads += 1;
                    self.work.word_ops += 3;
                    lit_to_dimacs(cl[pos as usize]) as i64
                }
            } else if word == "unit_lit" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("unit_lit is not available inside hooks".into());
                }
                self.consume('(')?;
                let idx = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    let f = self.env.formula.ok_or("unit_lit requires a formula")?;
                    if idx < 0 || idx as usize >= f.unit_lits.len() {
                        return Err("Unit literal index out of range".into());
                    }
                    self.work.literal_reads += 1;
                    self.work.word_ops += 2;
                    lit_to_dimacs(f.unit_lits[idx as usize]) as i64
                }
            } else if word == "var_active" && self.tail.starts_with('(') {
                self.consume('(')?;
                let v = self.parse(0, depth + 1)?;
                self.consume(')')?;
                self.var_active_val(v)?
            } else if matches!(word, "var" | "lit") && self.tail.starts_with('(') {
                self.consume('(')?;
                let name = self.read_ident_arg()?;
                self.consume(')')?;
                self.binding_scalar(&name, word == "lit")?
            } else if matches!(word, "lit_var" | "lit_sign" | "abs" | "isqrt")
                && self.tail.starts_with('(')
            {
                self.consume('(')?;
                let a = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    match word {
                        "lit_var" | "abs" => {
                            self.work.word_ops += 2;
                            a.checked_abs().ok_or("Integer overflow")?
                        }
                        "lit_sign" => {
                            self.work.word_ops += 2;
                            a.signum()
                        }
                        _ => {
                            self.work.word_ops += 8;
                            if a < 0 {
                                return Err("isqrt requires a non-negative integer".into());
                            }
                            isqrt_u64(a as u64) as i64
                        }
                    }
                }
            } else if matches!(word, "min" | "max" | "clamp") && self.tail.starts_with('(') {
                self.consume('(')?;
                let a = self.parse(0, depth + 1)?;
                self.consume(',')?;
                let b = self.parse(0, depth + 1)?;
                self.work.word_ops += 1;
                let result = match word {
                    "min" => a.min(b),
                    "max" => a.max(b),
                    _ => {
                        self.consume(',')?;
                        let c = self.parse(0, depth + 1)?;
                        self.work.word_ops += 2;
                        if !self.validate_only && b > c {
                            return Err("Invalid clamp bounds".into());
                        }
                        if self.validate_only { 0 } else { a.clamp(b, c) }
                    }
                };
                self.consume(')')?;
                result
            } else if word.starts_with("recent_scc_") && self.tail.starts_with('(') {
                let (window, rest) = self.tail[1..].split_once(')').ok_or("Missing SCC window")?;
                self.tail = rest;
                self.work.word_ops += window.len() as u64 + 2;
                self.work.bytes_copied += (word.len() + window.len() + 2) as u64;
                let k = window
                    .trim()
                    .parse::<usize>()
                    .ok()
                    .filter(|k| (1..=32).contains(k))
                    .ok_or("Expected SCC window of 1..32 attempts")?;
                (self.metric)(&format!("{word}({k})"), &mut self.work)?
            } else if matches!(word, "num_vars" | "clause_count" | "unit_count") {
                if self.hook_mode {
                    return Err(format!("{word} is not available inside hooks"));
                }
                if self.validate_only {
                    0
                } else {
                    let f = self
                        .env
                        .formula
                        .ok_or_else(|| format!("{word} requires a formula"))?;
                    self.work.word_ops += 1;
                    match word {
                        "num_vars" => f.num_vars as i64,
                        "clause_count" => f.num_clauses() as i64,
                        _ => f.unit_lits.len() as i64,
                    }
                }
            } else if word == "scratch_len" {
                if self.hook_mode {
                    return Err("scratch_len is not available inside hooks".into());
                }
                if self.validate_only {
                    0
                } else {
                    let buf = self
                        .env
                        .scratch
                        .as_deref()
                        .ok_or("scratch array is unavailable here")?;
                    self.work.word_ops += 1;
                    buf.len() as i64
                }
            } else if let Some(v) = self.memory.read(word, &mut self.work)? {
                v
            } else if identifier(word) {
                self.work.bytes_copied += 8;
                if self.validate_only
                    && self
                        .hook_locals
                        .is_some_and(|set| set.contains(word))
                {
                    0
                } else {
                    match self.vars.get(word) {
                        Some(v) => *v,
                        None => (self.metric)(word, &mut self.work)?,
                    }
                }
            } else {
                word.parse::<i64>()
                    .map_err(|_| "Expected signed integer expression")?
            }
        };
        loop {
            self.tail = self.tail.trim_start();
            let Some(op) = self.tail.bytes().next() else {
                break;
            };
            let p = match op {
                b'+' | b'-' => 1,
                b'*' | b'/' | b'%' => 2,
                _ => break,
            };
            if p < min {
                break;
            }
            self.tail = &self.tail[1..];
            let y = self.parse(p + 1, depth + 1)?;
            self.work.word_ops += 2;
            if self.validate_only {
                x = 0;
            } else {
                x = match op {
                    b'+' => x.checked_add(y),
                    b'-' => x.checked_sub(y),
                    b'*' => x.checked_mul(y),
                    b'/' => x.checked_div(y),
                    _ => x.checked_rem(y),
                }
                .ok_or("Integer overflow or division by zero")?;
            }
        }
        Ok(x)
    }
}

pub(in crate::pilot) fn validate_hook_expr(
    s: &str,
    locals: &BTreeSet<String>,
) -> Result<(), String> {
    let vars = BTreeMap::new();
    let mem = memory::Memory::default();
    let mut env = EvalEnv::default();
    let mut e = Expr {
        metric: &mut unknown,
        tail: s,
        vars: &vars,
        memory: &mem,
        env: &mut env,
        work: Work::default(),
        validate_only: true,
        hook_mode: true,
        hook_locals: Some(locals),
    };
    e.parse(0, 0)?;
    if !e.tail.is_empty() {
        return Err("Unexpected register expression suffix".into());
    }
    Ok(())
}

pub(in crate::pilot) fn validate_expr(
    s: &str,
    locals: &BTreeSet<String>,
    metric_ok: &mut dyn FnMut(&str) -> bool,
) -> Result<(), String> {
    let vars = BTreeMap::new();
    let mem = memory::Memory::default();
    let mut env = EvalEnv::default();
    let mut check = |word: &str, _: &mut Work| -> Result<i64, String> {
        if metric_ok(word) {
            Ok(0)
        } else {
            Err(format!("Unknown integer '{word}'"))
        }
    };
    let mut e = Expr {
        metric: &mut check,
        tail: s,
        vars: &vars,
        memory: &mem,
        env: &mut env,
        work: Work::default(),
        validate_only: true,
        hook_mode: false,
        hook_locals: Some(locals),
    };
    e.parse(0, 0)?;
    if !e.tail.is_empty() {
        return Err("Unexpected register expression suffix".into());
    }
    Ok(())
}

pub(in crate::pilot) fn value(
    s: &str,
    vars: &BTreeMap<String, i64>,
    memory: &memory::Memory,
    w: &mut Work,
) -> Result<i64, String> {
    let mut env = EvalEnv::default();
    value_in(s, vars, memory, &mut env, w, &mut unknown)
}

pub(in crate::pilot) fn unknown(word: &str, _: &mut Work) -> Result<i64, String> {
    Err(format!("Unknown integer '{word}'"))
}

pub(in crate::pilot) fn value_in(
    s: &str,
    vars: &BTreeMap<String, i64>,
    memory: &memory::Memory,
    env: &mut EvalEnv<'_>,
    w: &mut Work,
    metric: &mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
) -> Result<i64, String> {
    let mut e = Expr {
        metric,
        tail: s,
        vars,
        memory,
        env,
        work: Work::default(),
        validate_only: false,
        hook_mode: false,
        hook_locals: None,
    };
    let x = e.parse(0, 0)?;
    if !e.tail.is_empty() {
        return Err("Unexpected register expression suffix".into());
    }
    *w += e.work;
    Ok(x)
}

impl Program {
    pub(super) fn control_bill(&mut self, ctx: &Context, label: &str, ops: u64, bytes: u64) {
        self.selector_cache.profile.bill(
            label,
            &self.selector_cache.owner,
            Work {
                word_ops: ops,
                bytes_copied: bytes,
                ..Default::default()
            },
            &mut self.selector_ticks,
            false,
        );
        let mut spent = ctx.prior.work;
        spent += self.work;
        self.check_budget(ctx, &spent);
    }

    pub(super) fn bill_work(&mut self, ctx: &Context, label: &str, w: Work) {
        self.selector_cache.profile.bill(
            label,
            &self.selector_cache.owner,
            w,
            &mut self.selector_ticks,
            false,
        );
        let mut spent = ctx.prior.work;
        spent += self.work;
        self.check_budget(ctx, &spent);
    }

    pub(super) fn validate(&mut self, key: &str, w: &mut Work) -> Result<bool, String> {
        w.word_ops += 1;
        let cached = self.validated.get(key).copied();
        let alive = if let Some(value) = cached {
            w.bytes_copied += 1;
            value
        } else {
            let targets = if let Some(b) = self.bindings.get(key) {
                b.value.as_ref().map(|v| v.operands("active"))
            } else {
                Some(vec![key.parse::<i64>().map_err(|_| {
                    format!("Unknown binding '{key}' in active check")
                })?])
            };
            let value = targets.is_some_and(|ls| {
                w.bytes_copied += 8 * ls.len() as u64;
                live(&self.formula, &ls, w)
            });
            w.word_ops += 1;
            w.bytes_copied += key.len() as u64 + 1;
            self.validated.insert(key.into(), value);
            value
        };
        self.selector_cache.profile.bill(
            "active",
            &self.selector_cache.owner,
            *w,
            &mut self.selector_ticks,
            cached.is_some(),
        );
        Ok(alive)
    }

    pub(super) fn integer(&mut self, ctx: &Context, s: &str) -> Result<i64, String> {
        let mut w = Work::default();
        let x = {
            let mut env = EvalEnv {
                formula: Some(&self.formula),
                active: Some(&mut self.active_cache),
                bindings: Some(&self.bindings),
                scratch: Some(&mut self.scratch),
            };
            value_in(s, &self.integers, &self.memory, &mut env, &mut w, &mut unknown)?
        };
        self.bill_work(ctx, "integer", w);
        Ok(x)
    }

    pub(super) fn interpolate(&mut self, ctx: &Context, mut s: &str) -> Result<String, String> {
        let mut out = String::new();
        while let Some((a, b)) = s.split_once('{') {
            let (expr, tail) = b.split_once('}').ok_or("Missing '}' in target")?;
            let x = self.integer(ctx, expr)?;
            if self.stopped {
                return Ok(out);
            }
            out.push_str(a);
            out.push_str(&x.to_string());
            s = tail;
        }
        out.push_str(s);
        self.control_bill(ctx, "interpolate", 1, out.len() as u64);
        Ok(out)
    }

    pub(super) fn exec_int(
        &mut self,
        ctx: &Context,
        name: &str,
        expr: &str,
    ) -> Result<(), StepError> {
        if self.loop_vars.contains(name) {
            return Err("Cannot overwrite active loop variable".into());
        }
        let x = self.integer(ctx, expr)?;
        if self.stopped {
            return Ok(());
        }
        self.control_bill(ctx, "int", 1, 8 + name.len() as u64);
        if !self.stopped {
            self.integers.insert(name.into(), x);
            self.binding_writes += 1;
        }
        Ok(())
    }

    pub(super) fn exec_for(
        &mut self,
        ctx: &Context,
        name: &str,
        lo: &str,
        hi: &str,
        body: &[ast::Stmt],
        depth: usize,
    ) -> Result<(), StepError> {
        let lo = self.integer(ctx, lo)?;
        if self.stopped {
            return Ok(());
        }
        let hi = self.integer(ctx, hi)?;
        if self.stopped {
            return Ok(());
        }
        if self.integers.contains_key(name) || self.loop_vars.contains(name) {
            return Err("Loop variable already bound".into());
        }
        self.control_bill(ctx, "for", 4, name.len() as u64);
        if self.stopped || hi < lo {
            return Ok(());
        }
        if hi.abs_diff(lo) >= MAX_FOR_ITERS {
            return Err(format!("Expected at most {MAX_FOR_ITERS} loop iterations").into());
        }
        self.loop_vars.insert(name.to_owned());
        for i in lo..=hi {
            self.control_bill(ctx, "for", 3, 8);
            if self.stopped {
                break;
            }
            self.integers.insert(name.into(), i);
            let result = self.execute_stmts(ctx, body, depth + 1);
            self.integers.remove(name);
            if let Err(e) = result {
                self.loop_vars.remove(name);
                return Err(e);
            }
            if self.stopped
                || self.terminal.is_some()
                || self.branch.is_some()
                || self.finish.is_some()
            {
                break;
            }
        }
        self.loop_vars.remove(name);
        Ok(())
    }

    pub(super) fn exec_chain(
        &mut self,
        ctx: &Context,
        args: &str,
        depth: usize,
    ) -> Result<(), StepError> {
        self.chain(ctx, args, depth)
    }

    // At each stage discard the leading row and column. Remove excess
    // alternatives by individual swaps before the final <=8 comparisons.
    fn chain(&mut self, ctx: &Context, args: &str, depth: usize) -> Result<(), StepError> {
        let mut args = args.split_whitespace().peekable();
        if args.peek() == Some(&"mode=compact") {
            args.next();
        }
        let (rows, stride) = args
            .next()
            .and_then(|s| s.strip_prefix("blocks="))
            .and_then(|s| s.split_once('x'))
            .ok_or("Expected sym-chain blocks=COUNTxSTRIDE [leave=N] A:B:...")?;
        let positive = |s: &str| {
            s.parse::<usize>()
                .ok()
                .filter(|&v| v > 0)
                .ok_or("Expected positive chain value")
        };
        let rows = positive(rows)?;
        let stride = positive(stride)?;
        let leave = if let Some(s) = args.peek().and_then(|s| s.strip_prefix("leave=")) {
            let n = positive(s)?;
            args.next();
            n
        } else {
            3
        };
        let cycle = args.next().ok_or("Missing chain cycle")?;
        if args.next().is_some() {
            return Err("Expected one chain cycle".into());
        }
        if rows > self.formula.num_vars / stride {
            return Err("Invalid chain dimensions".into());
        }
        // Check dimensions and instruction bound before allocating a range.
        let ids: Vec<usize> = if let Some((start, end)) = cycle.split_once("..") {
            let start = positive(start)?;
            let end = positive(end)?;
            if start > end || end > stride || end - start >= 4096 {
                return Err("Expected an ascending range within the first block (max 4096)".into());
            }
            (start..=end).collect()
        } else {
            let mut ids = Vec::new();
            for token in cycle.split(':') {
                let v = positive(token)?;
                if v > stride || ids.len() >= stride || ids.len() >= 4096 {
                    return Err("Cycle must fit first block (max 4096)".into());
                }
                ids.push(v);
            }
            ids
        };
        let mut seen = std::collections::BTreeSet::new();
        if ids.iter().any(|&v| !seen.insert(v)) {
            return Err("Duplicate chain target".into());
        }
        let k = ids.len();
        if k <= leave || k - leave > rows {
            return Err("Invalid chain dimensions or leave count".into());
        }
        self.control_bill(
            ctx,
            "sym-chain",
            8 + (5 + k.ilog2() as u64) * k as u64,
            16 * k as u64,
        );
        for i in 0..k - leave {
            let base = i * stride;
            let mut j = i + 1;
            while j < k {
                if self.stopped || self.terminal.is_some() {
                    return Ok(());
                }
                let end = if k - j > 8 { j + 1 } else { k };
                let mut step = format!(
                    "sym-break mode=compact prefix={} blocks={}x{} {}",
                    end - j,
                    rows - i,
                    stride,
                    base + ids[i]
                );
                for v in &ids[j..end] {
                    step.push_str(&format!(":{}", base + v));
                }
                self.control_bill(
                    ctx,
                    "sym-chain",
                    10 + 3 * (end - j) as u64,
                    step.len() as u64,
                );
                if self.stopped {
                    return Ok(());
                }
                self.execute(ctx, &step, depth + 1)?;
                j = end;
            }
            if self.stopped || self.terminal.is_some() {
                break;
            }
            self.execute(ctx, "pass t0", depth + 1)?;
        }
        Ok(())
    }
}

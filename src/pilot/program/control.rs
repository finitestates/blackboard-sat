//! Bounded integer control, validated handles and compact chain lowering.
use super::*;

pub(in crate::pilot) fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic())
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
// Checked, integer-only Pratt parser. Never route IDs through f64.
struct Expr<'a> {
    tail: &'a str,
    vars: &'a BTreeMap<String, i64>,
    memory: &'a memory::Memory,
    metric: &'a mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
    work: Work,
    validate_only: bool,
}
impl Expr<'_> {
    fn consume(&mut self, c: char) -> Result<(), String> {
        self.tail = self
            .tail
            .trim_start()
            .strip_prefix(c)
            .ok_or_else(|| format!("Expected '{c}'"))?;
        Ok(())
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
                let key = if self.tail.starts_with(',') {
                    self.tail = &self.tail[1..];
                    if !matches!(scope, "path" | "search") {
                        return Err("Invalid indexed bank".into());
                    }
                    let index = self.parse(0, depth + 1)?;
                    if self.validate_only {
                        format!("{scope}._0")
                    } else {
                        memory::indexed(scope, index, &mut self.work)?
                    }
                } else {
                    scope.to_string()
                };
                self.consume(')')?;
                self.memory.get(&key, &mut self.work)?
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
            } else if let Some(v) = self.memory.read(word, &mut self.work)? {
                v
            } else if identifier(word) {
                self.work.bytes_copied += 8;
                match self.vars.get(word) {
                    Some(v) => *v,
                    None => (self.metric)(word, &mut self.work)?,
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

pub(in crate::pilot) fn validate_expr(s: &str) -> Result<(), String> {
    let vars = BTreeMap::new();
    let mem = memory::Memory::default();
    let mut e = Expr {
        metric: &mut unknown,
        tail: s,
        vars: &vars,
        memory: &mem,
        work: Work::default(),
        validate_only: true,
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
    value_with(s, vars, memory, w, &mut unknown)
}
pub(in crate::pilot) fn unknown(word: &str, _: &mut Work) -> Result<i64, String> {
    Err(format!("Unknown integer '{word}'"))
}
pub(in crate::pilot) fn value_with(
    s: &str,
    vars: &BTreeMap<String, i64>,
    memory: &memory::Memory,
    w: &mut Work,
    metric: &mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
) -> Result<i64, String> {
    let mut e = Expr {
        metric,
        tail: s,
        vars,
        memory,
        work: Work::default(),
        validate_only: false,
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
    pub(super) fn count(&self, ctx: &Context, key: &str, w: &mut Work) -> u64 {
        w.word_ops += 3;
        w.bytes_copied += 16 + key.len() as u64;
        let now = self.selector_cache.profile.rows.get(key).map_or(0, |row| {
            if key.starts_with('@') {
                row.misses
            } else {
                row.calls
            }
        });
        now.saturating_add(ctx.prior.counts.get(key).copied().unwrap_or(0))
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
    fn integer(&mut self, ctx: &Context, s: &str) -> Result<i64, String> {
        let mut expr = Expr {
            metric: &mut unknown,
            tail: s,
            vars: &self.integers,
            memory: &self.memory,
            work: Work::default(),
            validate_only: false,
        };
        let x = expr.parse(0, 0)?;
        if !expr.tail.is_empty() {
            return Err("Unexpected integer expression suffix".into());
        }
        self.control_bill(ctx, "integer", expr.work.word_ops, expr.work.bytes_copied);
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
        if hi < lo || hi.abs_diff(lo) >= 256 {
            return Err("Expected 1..256 ascending iterations".into());
        }
        if self.integers.contains_key(name) {
            return Err("Loop variable already bound".into());
        }
        self.control_bill(ctx, "for", 4, name.len() as u64);
        if self.stopped {
            return Ok(());
        }
        for i in lo..=hi {
            self.control_bill(ctx, "for", 3, 8);
            if self.stopped {
                break;
            }
            self.integers.insert(name.into(), i);
            let result = self.execute_stmts(ctx, body, depth + 1);
            self.integers.remove(name);
            result?;
            if self.stopped
                || self.terminal.is_some()
                || self.branch.is_some()
                || self.finish.is_some()
            {
                break;
            }
        }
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

//! Expression continuations. A return restores the previous local base.
//! A selected ternary arm inherits its caller's continuation directly.
use super::*;
use expr::{Domain, Node, Reduction};
use reductions::{Action, Fold};

pub(super) fn admit(request: usize, available: usize) -> Result<(), String> {
    if request > available {
        return Err(format!(
            "Expression storage requested {request} slots, available {available}"
        ));
    }
    Ok(())
}

type Code<'a> = &'a [Node];
enum Task<'a> {
    Eval(Code<'a>, usize),
    Unary(bool),
    Apply(BinOp),
    Choose(Code<'a>, usize, usize),
    Discard,
    Invoke(Code<'a>, &'a str, &'a [usize], usize),
    Return(Option<usize>),
    Tick,
    Read(&'a str),
    Table(ReduceKind, &'a str),
    Start(Code<'a>, &'a Reduction, usize),
    Visit,
}

impl Expr<'_, '_> {
    pub(super) fn eval(&mut self, ast: &ExprAst) -> Result<i64, String> {
        use Node::*;
        use Task::*;
        let defs = self.env.fns;
        let limit = self
            .env
            .bulk
            .as_ref()
            .map_or(262_144, |b| b.slots.min(262_144));
        let held = self.env.bulk.as_ref().map_or(0, |b| b.held);
        let mut unmetered = 262_144usize;
        let mut tasks = Vec::new();
        let mut locals: Vec<(&str, i64)> = vec![];
        let mut base = None;
        let mut values: Vec<i64> = vec![];
        let mut folds: Vec<Fold> = vec![];
        let mut keys = 0;
        let mut tokens = StackTokens::new(limit.saturating_sub(held));
        macro_rules! check {
            () => {
                tokens.check(tasks.len() + values.len() + locals.len())
            };
        }
        macro_rules! used {
            () => {
                tasks.capacity() + locals.capacity() + values.capacity() + folds.capacity() + keys
            };
        }
        // Preflight a whole group of pushes before changing any stack
        // lengths. Retained capacity, folds and ranking keys also cost slots.
        macro_rules! prepare {
            ($v:ident, $target:expr) => {{
                let target = $target;
                if target > $v.capacity() {
                    let growth = target.next_power_of_two() - $v.capacity();
                    reserve_slots(held + used!() + growth, limit)?;
                    $v.try_reserve_exact($v.capacity() + growth - $v.len())
                        .map_err(|_| "Expression allocation failed")?;
                }
            }};
        }
        macro_rules! push {
            ($v:ident,$x:expr) => {{
                prepare!($v, $v.len() + 1);
                tokens.take(1)?;
                $v.push($x);
                check!();
            }};
        }
        macro_rules! pop {
            ($v:ident) => {{
                let popped = $v.pop();
                tokens.give(usize::from(popped.is_some()));
                check!();
                popped
            }};
        }
        macro_rules! truncate {
            ($v:ident, $n:expr) => {{
                let n = $n;
                tokens.give($v.len() - n);
                $v.truncate(n);
                check!();
            }};
        }
        push!(tasks, Eval(&ast.0, ast.0.len() - 1));
        while let Some(task) = pop!(tasks) {
            let result = match task {
                Eval(code, i) => match &code[i] {
                    Int(x) => *x,
                    Ident(name) => {
                        if let Some((_, x)) = locals[base.unwrap_or(0)..]
                            .iter()
                            .rev()
                            .find(|(n, _)| n == name)
                        {
                            *x
                        } else if let Some(x) = self.vars.get(name).filter(|_| base.is_none()) {
                            *x
                        } else if name.starts_with("recent_scc_") && name.contains('(') {
                            if self.hook_mode {
                                return Err("SCC history is unavailable in Hook".into());
                            }
                            self.work.tick(1);
                            (self.metric)(name, &mut self.work)?
                        } else {
                            self.primary(name, None, &[])?
                        }
                    }
                    Neg(a) | Not(a) => {
                        prepare!(tasks, tasks.len() + 2);
                        push!(tasks, Unary(matches!(code[i], Not(_))));
                        push!(tasks, Eval(code, *a));
                        continue;
                    }
                    Node::Binary(a, op, b) => {
                        prepare!(tasks, tasks.len() + 3);
                        push!(tasks, Task::Apply(*op));
                        push!(tasks, Eval(code, *b));
                        push!(tasks, Eval(code, *a));
                        continue;
                    }
                    Ternary(c, a, b) => {
                        prepare!(tasks, tasks.len() + 2);
                        push!(tasks, Choose(code, *a, *b));
                        push!(tasks, Eval(code, *c));
                        continue;
                    }
                    Node::Call { name, args } => {
                        if builtin(name) {
                            self.permit(name)?
                        } else if !self.validate_only {
                            let def = defs
                                .and_then(|f| f.get(name))
                                .ok_or_else(|| format!("Unknown function '{name}'"))?;
                            if def.params.len() != args.len() {
                                return Err(format!(
                                    "Function '{name}' expects {} arguments, got {}",
                                    def.params.len(),
                                    args.len()
                                ));
                            }
                        }
                        let named = matches!(
                            name.as_str(),
                            "table_len" | "binding_len" | "binding_lit" | "var" | "lit"
                        );
                        let count = args.len() - usize::from(named && !args.is_empty())
                            + usize::from(name == "clamp" && args.len() >= 3);
                        prepare!(tasks, tasks.len() + 1 + count);
                        let offset = values.len();
                        push!(tasks, Task::Invoke(code, name, args, offset));
                        for (j, a) in args.iter().enumerate().rev() {
                            if j == 0 && named {
                                continue;
                            }
                            push!(tasks, Eval(code, *a));
                            if j == 2 && name == "clamp" {
                                push!(tasks, Tick)
                            }
                        }
                        continue;
                    }
                    Get {
                        scope,
                        index: Some(id),
                    } => {
                        prepare!(tasks, tasks.len() + 2);
                        push!(tasks, Read(scope));
                        push!(tasks, Eval(code, *id));
                        continue;
                    }
                    Get { scope, index: None } => self.get(scope, None)?,
                    TableReduce {
                        kind,
                        table,
                        range: None,
                    } => self.table_reduce(*kind, table, None)?,
                    TableReduce {
                        kind,
                        table,
                        range: Some((a, b)),
                    } => {
                        prepare!(tasks, tasks.len() + 3);
                        push!(tasks, Table(*kind, table));
                        push!(tasks, Eval(code, *b));
                        push!(tasks, Eval(code, *a));
                        continue;
                    }
                    Reduce(r) => {
                        if self.hook_mode && !matches!(r.domain, Domain::Range(..)) {
                            return Err("Formula reduction is unavailable in Hook".into());
                        }
                        let bounds = match r.domain {
                            Domain::Range(..) => 2,
                            Domain::Clause(_) | Domain::Occ(_) => 1,
                            _ => 0,
                        };
                        prepare!(tasks, tasks.len() + 1 + bounds);
                        push!(tasks, Start(code, r, values.len()));
                        match r.domain {
                            Domain::Range(a, b) => {
                                push!(tasks, Eval(code, b));
                                push!(tasks, Eval(code, a))
                            }
                            Domain::Clause(a) | Domain::Occ(a) => push!(tasks, Eval(code, a)),
                            _ => {}
                        }
                        continue;
                    }
                },
                Unary(not) => {
                    let x = pop!(values).unwrap();
                    self.work.tick(1);
                    if self.validate_only {
                        0
                    } else if not {
                        i64::from(x == 0)
                    } else {
                        x.checked_neg().ok_or("Integer overflow")?
                    }
                }
                Task::Apply(op) => {
                    let y = pop!(values).unwrap();
                    let x = pop!(values).unwrap();
                    self.work.tick(1);
                    if self.validate_only {
                        0
                    } else {
                        Self::binary(op, x, y)?
                    }
                }
                Tick => {
                    self.work.tick(1);
                    continue;
                }
                Discard => {
                    pop!(values);
                    continue;
                }
                Choose(code, a, b) => {
                    let x = pop!(values).unwrap();
                    self.work.tick(1);
                    if self.validate_only {
                        prepare!(tasks, tasks.len() + 3);
                        push!(tasks, Eval(code, b));
                        push!(tasks, Discard);
                        push!(tasks, Eval(code, a))
                    } else {
                        push!(tasks, Eval(code, if x != 0 { a } else { b }))
                    }
                    continue;
                }
                Task::Invoke(code, name, args, offset) => {
                    let x = if builtin(name) {
                        self.primary(name, Some((code, args)), &values[offset..])?
                    } else if self.validate_only {
                        0
                    } else {
                        let def = &defs.unwrap()[name];
                        if let Some(gate) = self.env.bulk.as_deref_mut() {
                            if gate.fuel == 0
                                || gate.remaining.is_some_and(|cap| self.work.cost() > cap)
                            {
                                gate.interrupted = true;
                                return Err("Interrupted function call".into());
                            }
                            gate.fuel -= 1;
                        } else {
                            unmetered = unmetered
                                .checked_sub(1)
                                .ok_or("Inspection compute fuel exhausted")?
                        }
                        self.work.tick(1);
                        let tail = matches!(tasks.last(), Some(Return(_)));
                        let start = if tail { base.unwrap() } else { locals.len() };
                        let end = start + def.params.len();
                        prepare!(tasks, tasks.len() + if tail { 1 } else { 2 });
                        prepare!(locals, end);
                        if !tail {
                            push!(tasks, Return(base));
                            base = Some(start);
                        }
                        // Equal-arity tail calls overwrite every local in place.
                        let prior = locals.len();
                        let free_before = tokens.stack_tokens_free;
                        for (i, (p, v)) in def.params.iter().zip(&values[offset..]).enumerate() {
                            if start + i < prior {
                                locals[start + i] = (p, *v);
                            } else {
                                push!(locals, (p, *v));
                            }
                        }
                        if end < prior {
                            truncate!(locals, end);
                        }
                        if tail && prior == end {
                            debug_assert_eq!(tokens.stack_tokens_free, free_before);
                        }
                        truncate!(values, offset);
                        push!(tasks, Eval(&def.body.0, def.body.0.len() - 1));
                        continue;
                    };
                    truncate!(values, offset);
                    x
                }
                Return(saved) => {
                    truncate!(locals, base.unwrap());
                    base = saved;
                    continue;
                }
                Read(scope) => self.get(scope, pop!(values))?,
                Table(kind, name) => {
                    let hi = pop!(values).unwrap();
                    let lo = pop!(values).unwrap();
                    self.table_reduce(kind, name, Some((lo, hi)))?
                }
                Start(code, r, offset) => {
                    let cursor = self.cursor(&r.domain, &values[offset..])?;
                    prepare!(folds, folds.len() + 1);
                    prepare!(locals, locals.len() + 1);
                    prepare!(values, offset + 1);
                    truncate!(values, offset);
                    folds.push(Fold::new(code, r, cursor));
                    push!(locals, (&r.var, 0));
                    push!(tasks, Visit);
                    push!(values, 0);
                    continue;
                }
                Visit => {
                    let x = pop!(values).unwrap();
                    let free = limit - held - used!();
                    let fold = folds.last_mut().unwrap();
                    keys -= fold.slots;
                    let action = fold.advance(self, x, free + fold.slots)?;
                    match action {
                        Action::Done(v) => {
                            folds.pop();
                            pop!(locals);
                            v
                        }
                        Action::Evaluate(i, v) => {
                            let code = fold.code;
                            keys += fold.slots;
                            reserve_slots(held + used!(), limit)?;
                            prepare!(tasks, tasks.len() + 2);
                            locals.last_mut().unwrap().1 = v;
                            push!(tasks, Visit);
                            push!(tasks, Eval(code, i));
                            continue;
                        }
                    }
                }
            };
            push!(values, result);
        }
        debug_assert_eq!(values.len(), 1);
        let result = pop!(values).unwrap();
        tokens.check(0);
        Ok(result)
    }
}

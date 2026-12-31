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
        macro_rules! used {
            () => {
                tasks.capacity() + locals.capacity() + values.capacity() + folds.capacity() + keys
            };
        }
        macro_rules! push {
            ($v:ident,$x:expr) => {{
                if $v.len() == $v.capacity() {
                    // Exact policy capacity, independent of allocator rounding.
                    let growth = $v.len().max(1);
                    reserve_slots(held + used!() + growth, limit)?;
                    $v.try_reserve_exact(growth)
                        .map_err(|_| "Expression allocation failed")?;
                }
                $v.push($x)
            }};
        }
        push!(tasks, Eval(&ast.0, ast.0.len() - 1));
        while let Some(task) = tasks.pop() {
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
                        push!(tasks, Unary(matches!(code[i], Not(_))));
                        push!(tasks, Eval(code, *a));
                        continue;
                    }
                    Node::Binary(a, op, b) => {
                        push!(tasks, Task::Apply(*op));
                        push!(tasks, Eval(code, *b));
                        push!(tasks, Eval(code, *a));
                        continue;
                    }
                    Ternary(c, a, b) => {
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
                        let offset = values.len();
                        push!(tasks, Task::Invoke(code, name, args, offset));
                        for (j, a) in args.iter().enumerate().rev() {
                            if j == 0
                                && matches!(
                                    name.as_str(),
                                    "table_len" | "binding_len" | "binding_lit" | "var" | "lit"
                                )
                            {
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
                        push!(tasks, Table(*kind, table));
                        push!(tasks, Eval(code, *b));
                        push!(tasks, Eval(code, *a));
                        continue;
                    }
                    Reduce(r) => {
                        if self.hook_mode && !matches!(r.domain, Domain::Range(..)) {
                            return Err("Formula reduction is unavailable in Hook".into());
                        }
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
                    let x = values.pop().unwrap();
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
                    let y = values.pop().unwrap();
                    let x = values.pop().unwrap();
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
                    values.pop();
                    continue;
                }
                Choose(code, a, b) => {
                    let x = values.pop().unwrap();
                    self.work.tick(1);
                    if self.validate_only {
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
                                gate.interrupted = Some(self.work);
                                return Err("Interrupted function call".into());
                            }
                            gate.fuel -= 1;
                        } else {
                            unmetered = unmetered
                                .checked_sub(1)
                                .ok_or("Inspection compute fuel exhausted")?
                        }
                        self.work.tick(1);
                        if matches!(tasks.last(), Some(Return(_))) {
                            locals.truncate(base.unwrap());
                        } else {
                            push!(tasks, Return(base));
                            base = Some(locals.len());
                        }
                        for (p, v) in def.params.iter().zip(&values[offset..]) {
                            push!(locals, (p, *v))
                        }
                        values.truncate(offset);
                        push!(tasks, Eval(&def.body.0, def.body.0.len() - 1));
                        continue;
                    };
                    values.truncate(offset);
                    x
                }
                Return(saved) => {
                    locals.truncate(base.unwrap());
                    base = saved;
                    continue;
                }
                Read(scope) => self.get(scope, values.pop())?,
                Table(kind, name) => {
                    let hi = values.pop().unwrap();
                    let lo = values.pop().unwrap();
                    self.table_reduce(kind, name, Some((lo, hi)))?
                }
                Start(code, r, offset) => {
                    let cursor = self.cursor(&r.domain, &values[offset..])?;
                    values.truncate(offset);
                    push!(folds, Fold::new(code, r, cursor));
                    push!(locals, (&r.var, 0));
                    push!(tasks, Visit);
                    push!(values, 0);
                    continue;
                }
                Visit => {
                    let x = values.pop().unwrap();
                    let free = limit - held - used!();
                    let fold = folds.last_mut().unwrap();
                    keys -= fold.slots;
                    let action = fold.advance(self, x, free + fold.slots)?;
                    match action {
                        Action::Done(v) => {
                            folds.pop();
                            locals.pop();
                            v
                        }
                        Action::Evaluate(i, v) => {
                            let code = fold.code;
                            keys += fold.slots;
                            reserve_slots(held + used!(), limit)?;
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
        Ok(values[0])
    }
}

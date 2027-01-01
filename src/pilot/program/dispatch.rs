//! Statement continuations. Cleanup entries run even on exceptional exits.
use super::*;

pub(super) enum Items {
    Active(Arc<Vec<i64>>, usize),
    Range(std::ops::RangeInclusive<i64>),
}
impl Items {
    fn next(&mut self) -> Option<i64> {
        match self {
            Self::Active(ids, i) => {
                let v = ids.get(*i).copied();
                *i += 1;
                v
            }
            Self::Range(r) => r.next(),
        }
    }
}
pub(super) struct Caller {
    integers: memory::IntScopes,
    loops: BTreeSet<String>,
    ranges: BTreeSet<String>,
    captures: BTreeSet<String>,
    depth: usize,
    owner: String,
    prior: usize,
    active_payload: usize,
    // A tail call in a final block inherits the outermost topic cleanup.
    tail_topic: Option<Option<Box<Binding>>>,
}

pub(super) enum Pending {
    Seq(ast::Code, usize, usize),
    Scope(Option<Binding>, usize),
    Local,
    Catch(ast::Code, usize),
    Back(ast::Code, usize, Option<CondExpr>, Option<i64>),
    For(ast::Code, usize, String, Items),
    LeaveLoop(Option<String>),
    Leave(Caller),
    Check,
}
use Pending::*;

pub(super) struct PendingStack {
    entries: Vec<Pending>,
    tokens: StackTokens,
}

impl PendingStack {
    pub(super) fn free(&self) -> usize {
        self.tokens.stack_tokens_free
    }
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(super) fn push(&mut self, task: Pending) -> Result<(), String> {
        // The dispatcher admits capacity for the entire transition first.
        self.tokens.take(1)?;
        debug_assert!(self.len() < self.entries.capacity());
        self.entries.push(task);
        self.tokens.check(self.len());
        Ok(())
    }

    fn pop(&mut self) -> Option<Pending> {
        let task = self.entries.pop()?;
        self.tokens.give(1);
        self.tokens.check(self.len());
        Some(task)
    }
}

impl Program {
    pub(super) fn schedule_scope(
        &mut self,
        stack: &mut PendingStack,
        code: ast::Code,
        id: usize,
    ) -> Result<(), StepError> {
        let topic = self.bindings.get("_");
        let extra = topic.map_or(0, |t| t.slots("_"));
        reserve_slots(self.bulk.held + extra + 2, self.bulk.slots)?;
        self.suspended += extra;
        stack.push(Scope(topic.cloned(), extra))?;
        self.integers.push();
        stack.push(Seq(code, id, 0))?;
        Ok(())
    }
    pub(super) fn enter_macro(
        &mut self,
        stack: &mut PendingStack,
        name: &str,
        code: ast::Code,
        code_slots: usize,
    ) -> Result<(), StepError> {
        let profile = if self.selector_cache.profile.invocations.contains_key(name) {
            0
        } else {
            1 + name.len().div_ceil(128)
        };
        let payload = name.len().div_ceil(64) + code_slots;
        reserve_slots(self.bulk.held + profile + payload + 2, self.bulk.slots)?;
        self.profile_slots += profile;
        *self
            .selector_cache
            .profile
            .invocations
            .entry(name.into())
            .or_default() += 1;
        // Only cleanup may follow a tail call. Never cross a catch, loop,
        // probe boundary or pending statement. The outermost topic wins.
        let mut end = stack.len();
        while matches!(&stack.entries[..end], [.., Scope(..), Check]) {
            end -= 2;
        }
        if matches!(&stack.entries[..end], [.., Leave(_), Check]) {
            let mut topic = None;
            while stack.len() > end {
                stack.pop();
                if let Some(Scope(old, extra)) = stack.pop() {
                    self.suspended -= extra;
                    topic = Some((old, extra));
                }
            }
            stack.pop();
            if let Some(Leave(saved)) = stack.entries.last_mut() {
                if let (None, Some((old, extra))) = (&saved.tail_topic, topic) {
                    saved.tail_topic = Some(old.map(Box::new));
                    self.suspended += extra;
                }
                self.suspended = self.suspended - saved.active_payload + payload;
                saved.active_payload = payload;
            }
            self.call_stack.pop();
            self.selector_cache.owner = name.into();
            self.integers = Default::default();
            self.loop_vars.clear();
            self.ranges.clear();
            self.loop_depth = 0;
        } else {
            let prior = self.suspended;
            self.suspended += self.integers.slots + payload;
            stack.push(Leave(Caller {
                prior,
                active_payload: payload,
                tail_topic: None,
                integers: std::mem::take(&mut self.integers),
                loops: std::mem::take(&mut self.loop_vars),
                ranges: std::mem::take(&mut self.ranges),
                captures: std::mem::take(&mut self.hook_captures),
                depth: std::mem::take(&mut self.loop_depth),
                owner: std::mem::replace(&mut self.selector_cache.owner, name.into()),
            }))?;
            self.macro_depth += 1;
        }
        self.call_stack.push(name.into());
        stack.push(Seq(code, 0, 0))?;
        Ok(())
    }
    fn transfer(&self) -> bool {
        self.stopped
            || self.terminal.is_some()
            || self.branch.is_some()
            || self.finish.is_some()
            || self.restart
            || self.flow.is_some()
    }
    fn settle(&mut self, ctx: &Context) -> Result<(), StepError> {
        if self.in_hook() {
            self.fuel = self.fuel.min(self.bulk.fuel)
        }
        self.compute_fuel = self.compute_fuel.min(self.bulk.fuel);
        if std::mem::take(&mut self.bulk.interrupted) {
            if self.in_hook() {
                return Err(self.hook_exhausted().into());
            }
            // The statement already posted its work. Only propagate the stop.
            // The combined cutoff check below retains precedence.
            if !self.stopped {
                self.stopped = true;
                self.stop_reason = Some("compute_fuel")
            }
        }
        let mut after = ctx.prior.work;
        after += self.work;
        if self.check_budget(ctx, &after) {
            self.terminal = None
        }
        Ok(())
    }
    pub(super) fn execute_stmts(
        &mut self,
        ctx: &Context,
        code: ast::Code,
        id: usize,
        depth: usize,
    ) -> Result<(), StepError> {
        let outer = self.suspended;
        let limit = ctx.config.live_slots.min(262_144);
        reserve_slots(
            outer + self.memory.slots() + self.memory_undo.len() + self.integers.slots + 1,
            limit,
        )?;
        let mut stack = PendingStack {
            entries: Vec::new(),
            tokens: StackTokens::new(limit - outer),
        };
        stack
            .entries
            .try_reserve_exact(1)
            .map_err(|_| "Statement allocation failed")?;
        stack.push(Seq(code, id, 0))?;
        let mut error = None;
        while let Some(task) = stack.pop() {
            if error.is_none() && !self.transfer() {
                let held = self.suspended
                    + stack.entries.capacity()
                    + self.integers.slots
                    + memory::array_slots(self.scratch.len())
                    + self.memory.slots()
                    + self.memory_undo.len()
                    + self.output_slots
                    + self.undo_slots
                    + self.binding_slots
                    + self.selector_cache.slots
                    + self.hook_writes.len()
                    + self.profile_slots;
                let needed = stack.len() + 6;
                let grow = if needed > stack.entries.capacity() {
                    needed.next_power_of_two() - stack.entries.capacity()
                } else {
                    0
                };
                self.bulk.held = held + grow;
                self.selector_cache.held = self.bulk.held;
                if let Err(msg) = reserve_slots(self.bulk.held, limit) {
                    error = Some(StepError::Fatal(msg))
                } else if grow > 0
                    && stack
                        .entries
                        .try_reserve_exact(stack.entries.capacity() + grow - stack.len())
                        .is_err()
                {
                    error = Some(StepError::Fatal("Statement allocation failed".into()))
                }
            }
            let result = (|| -> Result<(), StepError> {
                match task {
                    Leave(saved) => {
                        let name = self.call_stack.pop().unwrap();
                        self.macro_depth -= 1;
                        self.suspended = saved.prior;
                        if let Some(topic) = saved.tail_topic {
                            self.validated.remove("_");
                            self.restore_topic(topic.map(|value| *value));
                        }
                        self.integers = saved.integers;
                        self.hook_captures = saved.captures;
                        self.loop_vars = saved.loops;
                        self.ranges = saved.ranges;
                        self.loop_depth = saved.depth;
                        self.selector_cache.owner = saved.owner;
                        if error.is_some() {
                            self.last_error_owner.get_or_insert(name);
                            self.owner.clone_from(&self.selector_cache.owner)
                        }
                        if self.flow == Some(ControlExit::Return) {
                            self.flow = None
                        }
                    }
                    Scope(old, extra) => {
                        self.suspended -= extra;
                        self.validated.remove("_");
                        self.restore_topic(old);
                        self.integers.pop()
                    }
                    Local => self.integers.pop(),
                    LeaveLoop(name) => {
                        self.loop_depth -= 1;
                        if let Some(name) = name {
                            self.suspended -= name.len().div_ceil(32);
                            self.extra.cursor = None;
                            self.ranges.remove(&name);
                            self.loop_vars.remove(&name);
                        }
                    }
                    Catch(code, id) => {
                        if self.stopped && matches!(error, Some(StepError::Target(..))) {
                            error = None
                        }
                        if !self.stopped {
                            let result = error.take().map_or(Ok(()), Err);
                            self.finish_attempt(ctx, result, code, id, &mut stack)?;
                        }
                    }
                    _ if error.is_some() => {}
                    Check => self.settle(ctx)?,
                    Seq(code, id, pc) => {
                        if self.transfer() {
                            return Ok(());
                        }
                        let stmt = &code[id][pc];
                        let Some(spent) = (if self.is_compute_stmt(stmt) {
                            self.begin_compute_instruction(ctx)?
                        } else {
                            self.begin_instruction(ctx)?
                        }) else {
                            return Ok(());
                        };
                        if pc + 1 < code[id].len() {
                            stack.push(Seq(code.clone(), id, pc + 1))?
                        }
                        stack.push(Check)?;
                        self.bulk = control::Bulk {
                            slots: limit,
                            held: self.bulk.held,
                            fuel: if self.in_hook() {
                                self.fuel
                            } else {
                                self.compute_fuel
                            },
                            remaining: ctx.config.flight.budget(ctx.limit).map(|v| {
                                v.saturating_sub(spent.cost())
                                    .saturating_sub(ctx.prior.selectors + self.selector_cost)
                            }),
                            interrupted: false,
                        };
                        if self.in_hook() {
                            trace::hook_start(self.work)
                        }
                        let result = self.execute_stmt(ctx, stmt, spent, depth, &code, &mut stack);
                        let interrupted = self.bulk.interrupted;
                        if result.is_ok() && !interrupted {
                            harness::record(
                                stmt.operation(),
                                self.bulk.held,
                                self.formula.num_vars,
                                slot_peak(),
                            )?;
                        }
                        self.settle(ctx)?;
                        if !interrupted {
                            result?
                        }
                    }
                    Back(code, id, cond, mut count) => {
                        if self.end_loop() || count == Some(0) {
                            return Ok(());
                        }
                        let Some(spent) = self.begin_compute_instruction(ctx)? else {
                            return Ok(());
                        };
                        if let Some(c) = &cond {
                            self.bulk.fuel = self.compute_fuel;
                            self.bulk.remaining = ctx.config.flight.budget(ctx.limit).map(|v| {
                                v.saturating_sub(spent.cost())
                                    .saturating_sub(ctx.prior.selectors + self.selector_cost)
                            });
                            let test = self.eval_cond(ctx, &spent, c);
                            self.settle(ctx)?;
                            if self.stopped || !test? {
                                return Ok(());
                            }
                        }
                        if let Some(n) = &mut count {
                            *n -= 1
                        }
                        self.hook_iteration()?;
                        stack.push(Back(code.clone(), id, cond, count))?;
                        self.schedule_scope(&mut stack, code, id)?
                    }
                    For(code, id, name, mut iter) => {
                        if self.end_loop() {
                            return Ok(());
                        }
                        if let Some(i) = iter.next() {
                            self.hook_iteration()?;
                            self.control_bill(ctx, "for", 1);
                            if self.stopped {
                                return Ok(());
                            }
                            reserve_slots(self.bulk.held + 1 + name.len().div_ceil(128), limit)?;
                            self.integers.push();
                            stack.push(For(code.clone(), id, name.clone(), iter))?;
                            stack.push(Local)?;
                            self.integers.declare(&name, i)?;
                            stack.push(Seq(code, id, 0))?;
                        }
                    }
                }
                Ok(())
            })();
            if let Err(e) = result {
                error = Some(match e {
                    StepError::Fatal(msg)
                        if !msg.starts_with("Interpreter storage requested")
                            && !["in Node [", "in Probe [", "in Hook ["]
                                .iter()
                                .any(|s| msg.starts_with(s)) =>
                    {
                        let context = if self.in_hook() {
                            "Hook"
                        } else if self.in_probe() {
                            "Probe"
                        } else {
                            "Node"
                        };
                        let start = self.call_stack.len().saturating_sub(12);
                        let path = self.call_stack[start..]
                            .iter()
                            .map(|x| x.chars().take(128).collect::<String>())
                            .collect::<Vec<_>>()
                            .join(" -> ");
                        StepError::Fatal(format!("in {context} [{path}]: {msg}"))
                    }
                    e => e,
                })
            }
        }
        stack.tokens.check(0);
        self.suspended = outer;
        error.map_or(Ok(()), Err)
    }
    fn hook_iteration(&mut self) -> Result<(), StepError> {
        if self.in_hook() {
            self.fuel = self
                .fuel
                .checked_sub(1)
                .ok_or_else(|| self.hook_exhausted())?;
            self.compute_fuel = self.fuel;
            self.work.tick(1)
        }
        Ok(())
    }
    fn end_loop(&mut self) -> bool {
        match self.flow {
            Some(ControlExit::Break) => {
                self.flow = None;
                return true;
            }
            Some(ControlExit::Continue) => self.flow = None,
            _ => {}
        }
        self.transfer()
    }
}

//! A normalization scope owns one board, scratch area and lift stack.
//! Compile the entire recipe before executing it, including unreachable arms.
use super::*;
use crate::reduce::{normalize_with, ReduceCtx, Tier0Step};

enum Op {
    Compact(bool),
    Scc,
    Fixpoint(Box<Op>),
    Macro(String, Vec<Op>),
}
impl Op {
    fn parse(text: &str, macros: &Macros, depth: usize, left: &mut usize) -> Result<Self, String> {
        if depth > 24 {
            return Err("Normalization nesting exceeds 24 levels".into());
        }
        *left = left
            .checked_sub(1)
            .ok_or("Normalization expansion exceeds 4096 instructions")?;
        let text = text.trim();
        match text {
            "compact" => Ok(Self::Compact(true)),
            "compact plain" => Ok(Self::Compact(false)),
            "scc" => Ok(Self::Scc),
            _ => {
                if let Some(body) = text.strip_prefix("fixpoint ") {
                    return Ok(Self::Fixpoint(Box::new(Self::parse(
                        body,
                        macros,
                        depth + 1,
                        left,
                    )?)));
                }
                let body = macros.get(text).ok_or_else(|| {
                    format!("Expected compact, compact plain, scc, fixpoint STEP or a normalization macro, got '{text}'")
                })?;
                let items = body
                    .split(';')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(|s| Self::parse(s, macros, depth + 1, left))
                    .collect::<Result<Vec<_>, _>>()?;
                if items.is_empty() {
                    return Err("Empty normalization macro".into());
                }
                Ok(Self::Macro(text.into(), items))
            }
        }
    }
}

struct Runner<'a> {
    profile: &'a mut flight::Profile,
    fuel: &'a mut usize,
    spent: Work,
    limit: Option<u64>,
    stopped: bool,
    clean: bool,
    ticks: u64,
}
impl Runner<'_> {
    fn charge(&mut self, label: &str, owner: &str, w: Work) {
        let mut sum = self.spent;
        sum += w;
        let ticks = sum.cache_ticks();
        self.profile.charge(label, owner, ticks - self.ticks);
        self.ticks = ticks;
        self.stopped = self.limit.is_some_and(|cap| ticks >= cap);
    }
    fn run(
        &mut self,
        ctx: &mut ReduceCtx,
        op: &Op,
        owner: &str,
    ) -> Result<Option<Tier0Step>, String> {
        if self.stopped || *self.fuel == 0 {
            return Ok(None);
        }
        *self.fuel -= 1;
        match op {
            Op::Macro(name, body) => {
                *self.profile.invocations.entry(name.clone()).or_default() += 1;
                for step in body {
                    match self.run(ctx, step, name)? {
                        Some(Tier0Step::Continue) => (),
                        done => return Ok(done),
                    }
                }
            }
            Op::Fixpoint(body) => loop {
                match self.run(ctx, body, owner)? {
                    Some(Tier0Step::Continue) if self.clean => break,
                    Some(Tier0Step::Continue) => (),
                    done => return Ok(done),
                }
            },
            Op::Compact(_) | Op::Scc => {
                let before = ctx.epoch();
                let (label, result) = match op {
                    Op::Compact(resolve) => (
                        if *resolve { "compact" } else { "compact:plain" },
                        ctx.compact_once(*resolve),
                    ),
                    _ => {
                        if !self.clean {
                            return Err(
                                "scc requires a stable compact sweep. Use fixpoint compact first"
                                    .into(),
                            );
                        }
                        ("scc", ctx.scc_once())
                    }
                };
                self.charge(label, owner, ctx.normal_work());
                // A publication invalidates earlier clauses even if none of
                // their bytes changed. Never expose a dirty board to search.
                self.clean = before == ctx.epoch();
                return Ok(Some(result));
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
        depth: usize,
    ) -> Result<Option<SeqStepOutcome>, String> {
        let op = Op::parse(spec, ctx.macros, depth + 1, &mut 4096)?;
        let mut runner = Runner {
            profile: &mut self.selector_cache.profile,
            fuel: &mut self.fuel,
            spent,
            limit: ctx.config.flight.solver_limit(
                ctx.limit,
                ctx.prior.selectors.saturating_add(self.selector_ticks),
            ),
            stopped: false,
            clean: false,
            ticks: spent.cache_ticks(),
        };
        let mut started = false;
        let (outcome, work) = normalize_with(&self.formula, |session| {
            started = true;
            runner.charge("normalize:init", &self.owner, session.normal_work());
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
        }
        let label = format!("normalize {spec}");
        Ok(Some(match outcome {
            None => {
                self.work += work;
                let mut after = spent;
                after += work;
                if !self.check_budget(ctx, &after) {
                    if !ctx.config.solo {
                        return Err("Sequence exceeded 4096 instructions".into());
                    }
                    self.stopped = true;
                    self.stop_reason = Some("fuel");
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
    fn compare(cnf: &str) {
        let native = run(cnf, "pass t0").unwrap();
        let recipe = run(cnf, "mine").unwrap();
        assert_eq!(native.work, recipe.work, "{cnf}");
        assert_eq!(recipe.selector_ticks, 0);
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
                .map(|(_, v)| v.ticks)
                .sum::<u64>(),
            native.work.cache_ticks()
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
        assert_eq!(p.work.scc_vertices, 0);
        assert_eq!(p.formula.num_clauses(), 2);
        let full = run(f, "normalize fixpoint compact").unwrap();
        assert_eq!(full.terminal, Some("SAT"));
        assert_eq!(full.work.scc_vertices, 0);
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

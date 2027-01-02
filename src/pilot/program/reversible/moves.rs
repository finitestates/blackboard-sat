use super::*;
use std::cmp::Reverse;

impl Session<'_> {
    pub(super) fn live(&self, l: Lit) -> bool {
        self.board.lit_occ_count(l) + self.board.lit_occ_count(lit_neg(l)) != 0
    }

    fn checked(&self, x: i64) -> ResultStep<Lit> {
        if x == 0 || x.unsigned_abs() > self.board.num_vars() as u64 {
            return Err(miss("invalid_literal"));
        }
        Ok(lit_from_dimacs(x as i32))
    }

    pub(super) fn select(&mut self, key: &str, rank: usize) -> ResultStep<Vec<Lit>> {
        let i = rank.checked_sub(1).ok_or("Selector rank starts at one")?;
        let active_clauses = self.board.active_clause_count() as u64;
        let value = match key {
            "@top-var" | "@top-jw" => {
                self.charge(active_clauses)?;
                return self
                    .scratch
                    .ranked(&self.board, key == "@top-jw", i)
                    .map(|l| vec![l])
                    .ok_or_else(|| miss("no_target"));
            }
            "@tightest-eo" if i == 0 => {
                self.charge(active_clauses.saturating_mul(2))?;
                return self
                    .scratch
                    .tightest(&self.board)
                    .ok_or_else(|| miss("no_target"));
            }
            "@top-pair" if i == 0 => {
                let limit = self.board.indexed_count().min(4096);
                self.charge(limit as u64)?;
                return self
                    .scratch
                    .top_pair(&self.board, limit)
                    .map(|(a, b)| vec![a, b])
                    .ok_or_else(|| miss("no_target"));
            }
            "@top-bal-var" => {
                self.charge(active_clauses)?;
                discover_bal_vars(&self.board)
                    .get(i)
                    .copied()
                    .map(SelectorValue::Var)
            }
            "@top-big-var" => {
                self.charge(active_clauses)?;
                discover_big_vars(&self.board)
                    .get(i)
                    .copied()
                    .map(SelectorValue::Var)
            }
            "@top-bve-shrink" => {
                self.charge(active_clauses)?;
                discover_bve_vars(&self.board, true)
                    .get(i)
                    .copied()
                    .map(SelectorValue::Var)
            }
            "@top-amo-var" | "@top-eo-var" | "@smallest-eo" | "@tightest-eo" => {
                let out = flight::group(
                    &self.board,
                    key,
                    i,
                    &mut self.work,
                    &mut Default::default(),
                    selectors::DiscoveryLimit { remaining: None },
                );
                self.flush_work()?;
                out
            }
            "@top-sym" if i == 0 => {
                let out = symmetry::discover_pair_in(
                    &self.board,
                    32,
                    &mut self.work,
                    &mut self.scratch.sym,
                )
                .map(|(a, b)| SelectorValue::Lits(vec![a as i64, b as i64]));
                self.flush_work()?;
                out
            }
            _ => return Err(format!("Unsupported selector {key}").into()),
        };
        match value {
            Some(SelectorValue::Var(v)) => Ok(vec![lit_pos(v)]),
            Some(SelectorValue::Lit(x)) => Ok(vec![self.checked(x)?]),
            Some(SelectorValue::Lits(xs)) => xs.into_iter().map(|x| self.checked(x)).collect(),
            _ => Err(miss("no_target")),
        }
    }

    pub(super) fn operands(&mut self, text: &str, l: &mut Locals) -> ResultStep<Vec<Lit>> {
        let mut out = vec![];
        for word in text.split_whitespace() {
            let key = word.strip_prefix('-').unwrap_or(word);
            let mut values = if let Some(ls) = l.handles.get(key) {
                ls.clone()
            } else if key.starts_with('@') {
                let (sel, rank) = match key.split_once(':') {
                    Some((k, r)) => (k, r.parse().map_err(|_| "Invalid selector rank")?),
                    None => (key, 1),
                };
                self.select(sel, rank)?
            } else {
                let x = self.integer(word, l)?;
                out.push(self.checked(x)?);
                continue;
            };
            if word.starts_with('-') {
                for x in &mut values {
                    *x = lit_neg(*x);
                }
            }
            if out.is_empty() {
                out = values;
            } else {
                out.extend(values);
            }
        }
        Ok(out)
    }

    fn failed_literals(&mut self, args: &str, l: &mut Locals) -> ResultStep<bool> {
        let mut seeds = vec![];
        let (mut hops, mut limit) = (1, 8);
        for word in args.split_whitespace().skip(1) {
            if let Some(n) = word.strip_prefix("hops=") {
                hops = n.parse().map_err(|_| "Invalid hops")?;
            } else if let Some(n) = word.strip_prefix("limit=") {
                limit = n.parse().map_err(|_| "Invalid limit")?;
            } else {
                seeds.extend(self.operands(word, l)?);
            }
        }
        if seeds.is_empty() {
            return Err("Missing failed-literal seed".into());
        }
        self.board.neighborhood(
            &seeds,
            hops,
            limit,
            &mut self.scratch.seen,
            &mut self.scratch.queue,
        );
        let cand_count = self.scratch.queue.len();
        self.charge(cand_count as u64)?;
        for idx in 0..cand_count {
            let v = self.scratch.queue[idx];
            let p = lit_pos(v);
            if !self.live(p) {
                continue;
            }
            for test in [p, lit_neg(p)] {
                let visits = self.stats.clause_visits;
                let conflict = self.board.probe_conflict(&[test], &mut self.stats)?;
                self.charge(1 + self.stats.clause_visits.saturating_sub(visits))?;
                if conflict {
                    if !self.board.propagate(Some(lit_neg(test)), &mut self.stats) {
                        return Ok(false);
                    }
                    break;
                }
            }
        }
        Ok(true)
    }

    fn symmetry(&mut self, args: &str) -> ResultStep<()> {
        if args == "mode=compact auto" && !self.board.active_cnf().any(|c| c.len() == 2) {
            self.charge(self.board.active_clause_count() as u64)?;
            return Err(miss("missing_exclusion"));
        }
        let verified =
            symmetry::verified_pairs(&self.board, args, &mut self.work, &mut self.scratch.sym);
        let mut storage = [[0; 8]; 8];
        let count = match verified {
            Ok(symmetry::VerifiedSymmetry {
                pairs,
                original,
                compact,
            }) => {
                if !compact
                    || pairs.is_empty()
                    || pairs.len() > 8
                    || !pairs.iter().all(|&(x, y)| {
                        symmetry::has_binary_exclusion(original, x, y, &mut self.work)
                    })
                {
                    self.flush_work()?;
                    return Err(miss("missing_exclusion"));
                }
                // A compact prefix has at most eight rows of length at most eight.
                for (i, &(_, y)) in pairs.iter().enumerate() {
                    for j in 0..i {
                        storage[i][j] = pairs[j].0;
                    }
                    storage[i][i] = lit_neg(y);
                }
                pairs.len()
            }
            Err(err) => {
                self.flush_work()?;
                return Err(err);
            }
        };
        self.flush_work()?;
        let rows: [&[Lit]; 8] = std::array::from_fn(|i| &storage[i][..=i]);
        self.board
            .append_clauses(&rows[..count])
            .map_err(|_| miss("arena_full"))?;
        Ok(())
    }

    fn resolve_pair(&mut self, args: &str) -> ResultStep<()> {
        let ids = args
            .split_whitespace()
            .map(str::parse::<usize>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| "Invalid clause ID")?;
        let &[i, j] = ids.as_slice() else {
            return Err("Expected two clause IDs".into());
        };
        if i.max(j) >= self.board.indexed_count() {
            return Err(miss("missing_clause"));
        }
        let (a, b) = (self.board.indexed_clause(i), self.board.indexed_clause(j));
        let mut pivots = a.iter().copied().filter(|&l| b.contains(&lit_neg(l)));
        let x = pivots.next().ok_or(miss("no_pivot"))?;
        if pivots.any(|l| l != x) {
            return Err(miss("multiple_pivots"));
        }
        let mut row = a
            .iter()
            .chain(b)
            .copied()
            .filter(|&l| lit_var(l) != lit_var(x))
            .collect::<Vec<_>>();
        row.sort_unstable();
        row.dedup();
        self.board
            .append_clauses(&[row])
            .map_err(|_| miss("arena_full"))?;
        Ok(())
    }

    pub(super) fn primitive_guard(&self) -> ResultStep<()> {
        if self.mode == ExecMode::Hook {
            Err("Board mutation in hook".into())
        } else {
            Ok(())
        }
    }
    pub(super) fn primitive(&mut self, op: &str, args: &str, l: &mut Locals) -> ResultStep<Flow> {
        self.primitive_guard()?;
        match op {
            "compact" | "normalize" | "scc" | "pass" => return self.normalize(op, args),
            "subst" | "ext-def" | "ext-xor" => {
                let xs = self.operands(args, l)?;
                let &[a, b] = xs.as_slice() else {
                    return Err(miss("expected_pair"));
                };
                let (a, b) = (lit_to_dimacs(a), lit_to_dimacs(b));
                if op == "subst" {
                    let v = a.unsigned_abs();
                    if v != b.unsigned_abs() {
                        let p = lit_pos(v as usize);
                        let occ =
                            self.board.lit_occ_count(p) + self.board.lit_occ_count(lit_neg(p));
                        self.charge(occ as u64)?;
                    }
                    let result = self
                        .board
                        .subst_step_fwd(v, if a < 0 { -b } else { b })
                        .map_err(|_| miss("subst_rejected"))?;
                    if self.mode == ExecMode::Node {
                        self.restricted = true;
                    }
                    return Ok(if result.conflict {
                        Flow::Answer(None)
                    } else {
                        Flow::Next
                    });
                }
                self.charge(if op == "ext-xor" { 4 } else { 3 })?;
                let fresh = if op == "ext-def" {
                    self.board.ext_def_and(a, b)
                } else {
                    self.board.ext_def_xor(a, b)
                };
                self.registers[5] = fresh.map_err(|_| miss("extension_rejected"))? as i64;
                return Ok(Flow::Next);
            }
            "assume" => {
                let values = self.operands(args, l)?;
                if values.is_empty() {
                    return Err("Missing assumption".into());
                }
                if self.mode == ExecMode::Node {
                    self.restricted = true;
                }
                for x in values {
                    let props = self.stats.propagations;
                    let ok = self.board.propagate(Some(x), &mut self.stats);
                    let delta = self.stats.propagations.saturating_sub(props);
                    if delta > 0 {
                        self.charge(delta)?;
                    }
                    if !ok {
                        return Ok(Flow::Answer(None));
                    }
                }
                return Ok(Flow::Next);
            }
            "resolve" => {
                let mut words = args.split_whitespace();
                let xs = self.operands(words.next().ok_or("Missing pivot")?, l)?;
                if xs.len() != 1 || !self.live(xs[0]) {
                    return Err(miss("inactive"));
                }
                let cap = words
                    .next()
                    .unwrap_or("2048")
                    .parse::<usize>()
                    .map_err(|_| "Invalid resolvent limit")?;
                let v = lit_var(xs[0]);
                let p = lit_pos(v);
                let pos = self.board.lit_occ_count(p) as u64;
                let neg = self.board.lit_occ_count(lit_neg(p)) as u64;
                self.charge(
                    pos.saturating_add(neg)
                        .saturating_add(pos.saturating_mul(neg)),
                )?;
                let used = self.board.derived_count();
                self.board
                    .bve_step_fwd(v)
                    .map_err(|_| miss("bve_rejected"))?;
                if self.board.derived_count() - used > cap {
                    self.sample();
                    self.board.bve_step_bwd();
                    return Err(miss("resolvent_limit"));
                }
            }
            "fl-local" => {
                return Ok(if self.failed_literals(args, l)? {
                    Flow::Next
                } else {
                    Flow::Answer(None)
                })
            }
            "sym-break" => {
                if let Some((prefix, handle)) = args.rsplit_once(char::is_whitespace) {
                    if let Some(vars) = l.handles.get(handle) {
                        let cycle = vars
                            .iter()
                            .map(|&v| lit_var(v).to_string())
                            .collect::<Vec<_>>()
                            .join(":");
                        self.symmetry(&format!("{prefix} {cycle}"))?;
                    } else {
                        self.symmetry(args)?;
                    }
                } else {
                    return Err("Expected a symmetry candidate".into());
                }
            }
            "res-pair" => self.resolve_pair(args)?,
            "add-clause" => {
                let mut row =
                    self.operands(args.strip_prefix("--rup").ok_or("Expected --rup")?, l)?;
                row.sort_unstable();
                row.dedup();
                if row.iter().any(|&x| row.contains(&lit_neg(x))) {
                    return Ok(Flow::Next);
                }
                if row.iter().any(|&x| !self.live(x)) {
                    return Err(miss("inactive"));
                }
                let cube = row.iter().copied().map(lit_neg).collect::<Vec<_>>();
                let visits = self.stats.clause_visits;
                let conflict = self.board.probe_conflict(&cube, &mut self.stats)?;
                self.charge(self.stats.clause_visits.saturating_sub(visits))?;
                if !conflict {
                    return Err(miss("not_rup"));
                }
                self.board
                    .append_clauses(&[row])
                    .map_err(|_| miss("arena_full"))?;
            }
            "del-clause" => {
                let cid = self.integer(args.strip_prefix("--rup").ok_or("Expected --rup")?, l)?;
                let visits = self.stats.clause_visits;
                let deleted = cid >= 0
                    && self
                        .board
                        .delete_rup(cid as usize, &mut self.scratch.row, &mut self.stats)
                        .map_err(|_| miss("missing_clause"))?;
                self.charge(self.stats.clause_visits.saturating_sub(visits))?;
                if !deleted {
                    return Err(miss("not_rup"));
                }
            }
            _ => return Err(format!("Unsupported primitive {op}").into()),
        }
        Ok(if self.board.propagate(None, &mut self.stats) {
            Flow::Next
        } else {
            Flow::Answer(None)
        })
    }

    // Every uncovered truth-table row must itself conflict by propagation.
    fn cover(&mut self, cubes: &[Vec<Lit>]) -> ResultStep<()> {
        let vars = cubes
            .iter()
            .flatten()
            .map(|&x| lit_var(x))
            .collect::<BTreeSet<_>>();
        if vars.len() > 12 || cubes.len() > 16 {
            return Err("Cube cover exceeds 12 variables or 16 cubes".into());
        }
        let mut assignment = Vec::with_capacity(vars.len());
        for bits in 0..(1usize << vars.len()) {
            assignment.clear();
            assignment.extend(
                vars.iter()
                    .enumerate()
                    .map(|(i, &v)| lit_pos(v) | ((bits >> i) & 1) as u32),
            );
            if !cubes
                .iter()
                .any(|c| c.iter().all(|x| assignment.contains(x)))
            {
                let visits = self.stats.clause_visits;
                let conflict = self.board.probe_conflict(&assignment, &mut self.stats)?;
                self.charge(1 + self.stats.clause_visits.saturating_sub(visits))?;
                if !conflict {
                    return Err(miss("incomplete_cover"));
                }
            }
        }
        Ok(())
    }

    pub(super) fn partition(&mut self, s: &ast::SplitSpec, l: &mut Locals) -> ResultStep<Flow> {
        let after = s
            .after
            .as_deref()
            .map(|a| self.arguments(a, l))
            .transpose()?;
        let target = (s.target != "rec").then(|| s.target.clone());
        // Single ranked variables need no operand list or heap-backed branch.
        if s.op == "split"
            && matches!(s.raw_args_pre.as_str(), "@top-var" | "@top-jw")
            && !l.handles.contains_key(&s.raw_args_pre)
        {
            self.charge(self.board.active_clause_count() as u64)?;
            let x = self
                .scratch
                .ranked(&self.board, s.raw_args_pre == "@top-jw", 0)
                .ok_or_else(|| miss("no_target"))?;
            if !self.live(x) {
                return Err(miss("inactive"));
            }
            return Ok(Flow::Split(Branch {
                choices: Choices::Binary([x, lit_neg(x)].into_iter()),
                target,
                after,
            }));
        }
        let choices = if s.op == "cubesplit" {
            let cubes = s
                .raw_args_pre
                .split('|')
                .map(|c| self.operands(c, l))
                .collect::<ResultStep<Vec<_>>>()?;
            if cubes
                .iter()
                .any(|c| c.is_empty() || c.iter().any(|&x| !self.live(x)))
            {
                return Err(miss("inactive"));
            }
            self.cover(&cubes)?;
            cubes.into_iter().map(Choice::Cube).collect()
        } else {
            let mut ls = if let Some(expr) = &s.expr_operand {
                let v = self.evaluate(l, expr, None)?;
                vec![self.checked(v)?]
            } else {
                self.operands(&s.raw_args_pre, l)?
            };
            if ls.is_empty() || ls.iter().any(|&x| !self.live(x)) {
                return Err(miss("inactive"));
            }
            match s.op.as_str() {
                "split" if ls.len() == 1 => {
                    vec![Choice::Single(ls[0]), Choice::Single(lit_neg(ls[0]))]
                }
                "eqsplit" if ls.len() == 2 && lit_var(ls[0]) != lit_var(ls[1]) => {
                    let v = lit_var(ls[0]) as u32;
                    let r = lit_to_dimacs(ls[1]);
                    vec![Choice::Subst(v, r), Choice::Subst(v, -r)]
                }
                "clausesplit" => {
                    if ls.iter().any(|&x| ls.contains(&lit_neg(x))) {
                        return Err(miss("tautology"));
                    }
                    let neg = ls.iter().copied().map(lit_neg).collect();
                    vec![Choice::Clause(ls), Choice::Cube(neg)]
                }
                "choicesplit" => {
                    self.charge(self.board.active_clause_count() as u64)?;
                    // Revalidate a saved handle against the current residual.
                    let present = self
                        .board
                        .active_cnf()
                        .any(|c| c.len() == ls.len() && c.iter().all(|x| ls.contains(x)));
                    let exclusive = ls.iter().enumerate().all(|(i, &x)| {
                        ls[..i].iter().all(|&y| {
                            self.board.active_cnf().any(|c| {
                                c.len() == 2 && c.contains(&lit_neg(x)) && c.contains(&lit_neg(y))
                            })
                        })
                    });
                    if !present || !exclusive {
                        return Err(miss("not_exactly_one"));
                    }
                    match s.order_token.as_deref().unwrap_or("order=natural") {
                        "order=natural" => {}
                        "order=reverse" => ls.reverse(),
                        "order=degree" => ls.sort_by_key(|&x| {
                            Reverse(
                                self.board.lit_occ_count(x) + self.board.lit_occ_count(lit_neg(x)),
                            )
                        }),
                        "order=least-constraining" => {
                            ls.sort_by_key(|&x| self.board.lit_occ_count(lit_neg(x)))
                        }
                        _ => return Err("Invalid choicesplit order".into()),
                    }
                    ls.into_iter().map(Choice::Single).collect()
                }
                _ => return Err("Expected one split literal".into()),
            }
        };
        Ok(Flow::Split(Branch {
            choices: Choices::General(choices.into_iter()),
            target,
            after,
        }))
    }
}

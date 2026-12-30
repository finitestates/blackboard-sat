//! Structural choices and per-policy instrumentation.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Counter {
    pub calls: u64,
    pub cost: u64,
    pub hits: u64,
    pub misses: u64,
}
#[derive(Clone, Default)]
pub(super) struct Profile {
    pub control_used: u64,
    pub compute_used: u64,
    pub metered: Work,
    pub billed: u64,
    pub carry: u64,
    pub rows: BTreeMap<String, Counter>,
    pub invocations: BTreeMap<String, u64>,
    pub probes: BTreeMap<String, u64>,
    pub last: String,
    pub last_cost: u64,
}
impl Profile {
    pub fn bill(&mut self, name: &str, owner: &str, w: Work, total: &mut u64, hit: bool) {
        // Stream partial cache lines across operations and recursive nodes.
        self.metered += w;
        let cost = w.stream_cost(crate::work::CostModel::MemCost, &mut self.carry);
        self.billed += cost;
        *total += cost;
        self.charge(name, owner, cost);
        if hit {
            self.rows.get_mut(name).unwrap().hits += 1;
        }
    }
    pub fn charge(&mut self, name: &str, owner: &str, cost: u64) {
        for key in [name.to_owned(), format!("macro:{owner}")] {
            let c = self.rows.entry(key).or_default();
            c.calls += 1;
            c.cost += cost;
        }
        self.last = name.into();
        self.last_cost = cost;
    }
    pub fn merge(&mut self, other: &Self) {
        self.control_used += other.control_used;
        self.compute_used += other.compute_used;
        self.metered += other.metered;
        // bill() already streamed partial lines in execution order. A depth
        // aggregate is a report, never the owner of the next node's carry.
        self.billed += other.billed;
        for (key, v) in &other.rows {
            let c = self.rows.entry(key.clone()).or_default();
            c.cost += v.cost;
            c.calls += v.calls;
            c.hits += v.hits;
            c.misses += v.misses;
        }
        for (k, v) in &other.invocations {
            *self.invocations.entry(k.clone()).or_default() += v;
        }
        for (k, v) in &other.probes {
            *self.probes.entry(k.clone()).or_default() += v;
        }
        if !other.last.is_empty() {
            self.last.clone_from(&other.last);
            self.last_cost = other.last_cost;
        }
    }
    pub fn json(&self) -> String {
        let rows = self
            .rows
            .iter()
            .map(|(k, c)| {
                format!(
                    r#""{}":{{"calls":{},"cost":{},"cache_hits":{},"no_candidate":{}}}"#,
                    json_escape(k),
                    c.calls,
                    c.cost,
                    c.hits,
                    c.misses
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let calls = self
            .invocations
            .iter()
            .map(|(k, v)| format!(r#""{}":{v}"#, json_escape(k)))
            .collect::<Vec<_>>()
            .join(",");
        let probes = self
            .probes
            .iter()
            .map(|(k, v)| format!(r#""{}":{v}"#, json_escape(k)))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"costs":{{{rows}}},"macro_calls":{{{calls}}},"probing":{{{probes}}},"last_operation":"{}","policy_work":{},"billed_policy_cost":{},"control_fuel_used":{},"compute_fuel_used":{}}}"#,
            json_escape(&self.last),
            self.metered.to_json_object(),
            self.billed, self.control_used, self.compute_used
        )
    }
}

#[derive(Clone, Default)]
pub(super) struct Cache {
    // Ceiling for this node, after prior work and current solver work.
    pub ceiling: Option<u64>,
    pub scratch: adaptive::Scratch,
    pub values: BTreeMap<(String, usize), Option<SelectorValue>>,
    pub profile: Profile,
    pub owner: String,
}

// A binary (!a OR !b) is evidence of mutual exclusion, even for signed choices.
// Only a matching at-least-one clause and ALL pair edges permit a multiway split.
pub(super) fn group(
    f: &Formula,
    sel: &str,
    index: usize,
    work: &mut Work,
    scratch: &mut adaptive::Scratch,
    cap: selectors::DiscoveryLimit,
) -> Option<SelectorValue> {
    work.word_ops += 1;
    if sel != "@top-amo-var" {
        if let Some(g) = &scratch.groups {
            return g.pick(sel, index, work);
        }
    }
    work.bytes_copied += 8 * (f.num_vars + 1) as u64;
    let mut edges = BTreeSet::new();
    let mut degree = vec![0usize; f.num_vars + 1];

    let pair = |a: Lit, b: Lit| (a.min(b), a.max(b));
    for id in 0..f.num_clauses() {
        if cap.reached(*work) {
            return None;
        }
        let mut view = crate::lit::MeteredFormula::new(f, work);
        let mut cl = view.scan_clause(id);
        let mut len = 0usize;
        let mut first = 0;
        let mut second = 0;
        for l in cl.iter() {
            degree[lit_var(l)] += 1;
            if len == 0 {
                first = l;
            } else if len == 1 {
                second = l;
            }
            len += 1;
        }
        work.word_ops += len as u64;
        if len == 2 && lit_var(first) != lit_var(second) {
            work.tree_access(edges.len());
            if edges.insert(pair(lit_neg(first), lit_neg(second))) {
                work.bytes_copied += 8;
            }
        }
    }
    if edges.is_empty() {
        if sel != "@top-amo-var" {
            scratch.groups = Some(Arc::new(adaptive::Groups {
                degree,
                sets: Vec::new(),
            }));
        }
        return None;
    }
    let ranked = |scores: Vec<usize>| {
        let mut vars: Vec<_> = (1..scores.len()).filter(|&v| scores[v] > 0).collect();
        vars.sort_unstable_by_key(|&v| (std::cmp::Reverse(scores[v]), v));
        vars.get(index).copied().map(SelectorValue::Var)
    };
    if sel == "@top-amo-var" {
        // Orient the exclusion graph by literal ID to visit each triangle once.
        let mut forward = BTreeMap::<Lit, Vec<Lit>>::new();
        let mut amo = vec![0usize; f.num_vars + 1];
        for &(a, b) in &edges {
            if cap.reached(*work) {
                return None;
            }
            work.tree_access(forward.len());
            forward.entry(a).or_default().push(b);
            work.bytes_copied += 4;
        }
        work.bytes_copied += 16 * (f.num_vars + 1) as u64;
        for (&a, next) in &forward {
            for (i, &b) in next.iter().enumerate() {
                for &c in &next[i + 1..] {
                    if cap.reached(*work) {
                        return None;
                    }
                    work.binary_edges += 1;
                    work.tree_access(edges.len());
                    if lit_var(b) != lit_var(c) && edges.contains(&(b, c)) {
                        for l in [a, b, c] {
                            amo[lit_var(l)] += 1;
                        }
                    }
                }
            }
        }
        work.word_ops += amo.iter().sum::<usize>() as u64 + amo.len() as u64;
        adaptive::rank_work(work, amo.iter().filter(|&&v| v > 0).count(), 8);
        return ranked(amo);
    }
    let mut groups = BTreeSet::new();
    let mut buf = Vec::new();
    for id in 0..f.num_clauses() {
        if cap.reached(*work) {
            return None;
        }
        buf.clear();
        let mut is_eo = true;
        {
            let mut view = crate::lit::MeteredFormula::new(f, work);
            let mut cl = view.scan_clause(id);
            for a in cl.iter() {
                let mut ok = true;
                for &b in &buf {
                    if lit_var(a) == lit_var(b) || !edges.contains(&pair(a, b)) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    is_eo = false;
                    break;
                }
                buf.push(a);
            }
        }
        let pairs_checked = buf.len().saturating_mul(buf.len().saturating_sub(1)) / 2
            + usize::from(!is_eo && !buf.is_empty());
        work.binary_edges += pairs_checked as u64;
        for _ in 0..pairs_checked {
            work.tree_access(edges.len());
        }
        if is_eo && buf.len() >= 2 {
            work.bytes_copied += 4 * buf.len() as u64 + 24;
            work.sort_work(buf.len(), 4);
            let mut g = buf.clone();
            g.sort_unstable();
            work.tree_access(groups.len());
            groups.insert(g);
        }
    }
    let catalog = Arc::new(adaptive::Groups {
        degree,
        sets: groups.into_iter().collect(),
    });
    let val = catalog.pick(sel, index, work);
    scratch.groups = Some(catalog);
    val
}

fn positive_budget(s: &str) -> Result<u64, String> {
    s.parse()
        .ok()
        .filter(|&n| n > 0)
        .ok_or("Expected positive portfolio budget".into())
}
pub(super) fn portfolio<W: Write>(
    out: &mut W,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    limit: Option<u64>,
    mut rest: &str,
    checkpoints: &mut BTreeMap<String, Arc<Checkpoint>>,
) -> Result<(Option<Vec<u8>>, String), String> {
    let mut details = false;
    let mut keep_tables = false;
    let mut keep = None;
    while let Some(flag) = rest.split_whitespace().next() {
        if flag == "--stats" {
            details = true;
        } else if flag == "--keep-tables" {
            keep_tables = true;
        } else if let Some(value) = flag.strip_prefix("--keep=") {
            if !cfg.solo || keep.is_some() {
                return Err("Use one --keep=INDEX:NAME in Solo mode".into());
            }
            let (i, key) = value.split_once(':').ok_or("Expected --keep=INDEX:NAME")?;
            if key.is_empty() || checkpoints.contains_key(key) || checkpoints.len() >= 8 {
                return Err(
                    "Use a new checkpoint name with fewer than eight named snapshots".into(),
                );
            }
            keep = Some((
                i.parse::<usize>()
                    .map_err(|_| "Expected a 1-based attempt index")?,
                key.to_string(),
            ));
        } else {
            break;
        }
        rest = rest.trim_start()[flag.len()..].trim_start();
    }
    let mut retained = None;
    let mut plans = vec![];
    let mut planning = Work::default();
    let words = rest.split_whitespace();
    if words.clone().any(|t| t.contains('=')) {
        let mut schedule = None;
        let mut fields = Vec::new();
        for word in words {
            if let Some(spec) = word.strip_prefix("budget=") {
                if schedule.is_some() {
                    return Err("Duplicate portfolio budget".into());
                }
                schedule = Some(params::values(spec)?);
            } else {
                fields.push(word);
            }
        }
        let budgets = schedule.ok_or("Expected portfolio NAME PARAM=VALUES budget=COST")?;
        let names = params::grid(macros, fields.into_iter(), &mut planning)?;
        if names.len().saturating_mul(budgets.len()) > 1024 {
            return Err("Portfolio exceeds 1024 trials".into());
        }
        for n in budgets {
            let budget = positive_budget(&n)?;
            planning.bytes_copied += 24 + n.len() as u64;
            planning.word_ops += 2;
            for name in &names {
                planning.word_ops += 2;
                planning.bytes_copied += 32 + name.len() as u64;
                plans.push((name.clone(), budget));
            }
        }
    } else {
        for token in words {
            let (name, n) = token
                .rsplit_once(':')
                .ok_or("Expected portfolio CALL:COST ...")?;
            params::bind(macros, name)?;
            plans.push((name.to_string(), positive_budget(n)?));
        }
    }
    if plans.is_empty() {
        return Err("Expected portfolio CALL:COST ...".into());
    }
    if keep
        .as_ref()
        .is_some_and(|(i, _)| *i == 0 || *i > plans.len())
    {
        return Err("Attempt index outside portfolio".into());
    }
    let (mut solver, mut selectors, mut native) = (0u64, planning.mem_cost(), 0u64);
    let mut attempts_total = 0u64;
    let mut attempts_consistent = true;
    let mut verdict = "INCOMPLETE";
    let mut attempts = vec![];
    let mut model = None;
    let mut carried_tables = memory::Tables::new();
    let mut carried_search = memory::Bank::default();
    for (name, budget) in plans {
        if cfg.flight.stop(limit, solver, selectors).is_some() {
            verdict = "CUTOFF";
            break;
        }
        let mut local = cfg.clone();
        let lim = limit.map(|n| n.saturating_sub(solver));
        local.flight.selector = cfg.flight.selector.map(|n| n.saturating_sub(selectors));
        local.flight.total = Some(
            budget.min(
                cfg.flight
                    .total
                    .unwrap_or(u64::MAX)
                    .saturating_sub(solver.saturating_add(selectors)),
            ),
        );
        let start = Instant::now();
        let mut initial = memory::Memory::default();
        let p = if keep_tables && (!carried_tables.is_empty() || !carried_search.is_empty()) {
            let mut prior = History::default();
            prior.memory.tables = carried_tables.clone();
            prior.memory.search = carried_search.clone();
            initial = prior.memory.clone();
            program::Program::run_with_prior(frame, &local, macros, &name, lim, prior)?
        } else {
            program::Program::run(frame, &local, macros, &name, lim)?
        };
        if p.exploratory {
            return Err("Portfolio requires problem-preserving policies".into());
        }
        let mut run = search::Search::evaluate(&p, frame, &local, macros, lim, None, details)?;
        if keep_tables {
            carried_tables = run.memory.tables.clone();
            carried_search = run.memory.search.clone();
        }
        let cost = run.score.cost();
        let total = cost.saturating_add(run.selector_cost);
        let attempt_audit = run.audit_json(total);
        if !attempt_audit.contains(r#""consistent":true"#) {
            attempts_consistent = false;
        }
        attempts_total = attempts_total.saturating_add(total);
        solver = solver.saturating_add(cost);
        selectors = selectors.saturating_add(run.selector_cost);
        native += run.native_calls;
        verdict = run.score.verdict();
        let mut extra = if details {
            run.attempt_json(&local, lim)
        } else {
            String::new()
        };
        let wall_ns = start.elapsed().as_nanos();
        let selected = keep.as_ref().filter(|(i, _)| *i == attempts.len() + 1);
        if details {
            extra.push_str(&run.samples_json(local.flight.sample));
        }
        if cfg.solo
            && (verdict == "CUTOFF" || run.score.stop_reason.is_some_and(|r| r.ends_with("_fuel")))
            && (details || selected.is_some())
        {
            let summary = run.frontier_summary(&frame.formula);
            if details {
                extra.push_str(&format!(r#","frontier":{}"#, summary.json()));
            }
            if let Some((_, key)) = selected {
                extra.push_str(&format!(r#","checkpoint":"{}""#, json_escape(key)));
                retained = Some((
                    key.clone(),
                    Arc::new(Checkpoint {
                        replay: 0,
                        initial,
                        summary,
                        hash: formula_fingerprint(&frame.formula),
                        depth: frame.depth,
                        flags: frame.subtree_flags,
                        config: local.clone(),
                        macros: macros.clone(),
                        body: name.clone(),
                        root: run.paused.as_ref().map(|_| p),
                        frontier: run.paused.take(),
                        cost: cost,
                        selectors: run.selector_cost,
                        solver_budget: lim,
                        selector_ns: run.selector_ns,
                        wall_ns,
                    }),
                ));
            }
        }
        attempts.push(format!(r#"{{"call":"{}","budget":{},"verdict":"{}","logical_verdict":"{}","mem_cost":{},"solver_cost":{},"selector_cost":{},"total_cost":{},"policy_nodes":{}{extra},"profile":{}}}"#,json_escape(&name),local.flight.total.unwrap(),verdict,verdict,cost,cost,run.selector_cost,total,run.policy_nodes,run.profile_json(&local,lim)));
        model = run.witness;
        if model.is_some() {
            verdict = "SAT";
            break;
        }
        if matches!(verdict, "SAT" | "UNSAT") {
            break;
        }
    }
    let total = solver.saturating_add(selectors);
    let plan_cost = planning.mem_cost();
    let expected = plan_cost.saturating_add(attempts_total);
    let total_delta = total as i128 - expected as i128;
    let consistent = attempts_consistent && total_delta == 0;
    let audit = if cfg.json_mode {
        format!(
            r#"{{"event":"audit_work","accounting_version":"{}","consistent":{consistent},"total_cost":{total},"planning_cost":{plan_cost},"attempts_total_cost":{attempts_total},"total_delta":{total_delta},"policy_delta":0,"operation_delta":0,"macro_delta":0,"depth_delta":0}}"#,
            crate::work::ACCOUNTING_VERSION
        )
    } else {
        format!(
            "audit-work ({}) consistent={consistent} total={total} planning={plan_cost} attempts={attempts_total} total_delta={total_delta}",
            crate::work::ACCOUNTING_VERSION
        )
    };
    // Publish only after all attempted policies have succeeded.
    if let Some((key, cp)) = retained {
        checkpoints.insert(key, cp);
    }
    let attempts = attempts.join(",");
    let plan = planning.to_json_object();
    if cfg.json_mode {
        let _ = writeln!(
            out,
            r#"{{"event":"portfolio","verdict":"{verdict}","logical_verdict":"{verdict}","mem_cost":{solver},"solver_cost":{solver},"selector_cost":{selectors},"total_cost":{total},"native_calls":{native},"model_available":{},"planning_work":{plan},"attempts":[{attempts}]}}"#,
            model.is_some()
        );
    } else {
        let _ = writeln!(
            out,
            "portfolio -> {verdict} total={total} planning={plan} [{attempts}]"
        );
    }
    Ok((model, audit))
}
pub(super) fn neighborhood(
    cur: &Formula,
    spec: &FlLocalSpec,
    work: &mut Work,
) -> (Vec<u8>, Vec<bool>, Vec<u32>) {
    let (n, m) = (cur.num_vars, cur.num_clauses());
    work.bytes_copied += (5 * (n + 1) + m) as u64;
    work.word_ops += spec.seeds.len() as u64;
    let mut var_dist = vec![u8::MAX; n + 1];
    for &s in &spec.seeds {
        if s <= n {
            var_dist[s] = 0;
        }
    }
    let mut clause_in_cone = vec![false; m];
    let mut bin_deg = vec![0u32; n + 1];

    if spec.mode == FlLocalMode::Cands && spec.hops == 0 {
        for cid in 0..m {
            let cl = cur.clause(cid);
            work.word_ops += 1;
            if cl.len() == 2 {
                work.clause_scans += 1;
                work.literal_reads += 2;
                let v0 = lit_var(cl[0]);
                let v1 = lit_var(cl[1]);
                if v0 <= n {
                    bin_deg[v0] += 1;
                }
                if v1 <= n {
                    bin_deg[v1] += 1;
                }
            }
        }
    } else {
        let passes = if spec.hops == 0 { 1 } else { spec.hops };
        let mut newly_reached: Vec<usize> = Vec::new();
        for hop in 0..passes {
            newly_reached.clear();
            let frontier_max = hop as u8;
            for cid in 0..m {
                let cl = cur.clause(cid);
                work.clause_scans += 1;
                work.literal_reads += cl.len() as u64;
                if hop == 0 && cl.len() == 2 {
                    let v0 = lit_var(cl[0]);
                    let v1 = lit_var(cl[1]);
                    if v0 <= n {
                        bin_deg[v0] += 1;
                    }
                    if v1 <= n {
                        bin_deg[v1] += 1;
                    }
                }
                if !clause_in_cone[cid]
                    && cl.iter().any(|&l| {
                        let v = lit_var(l);
                        v <= n && var_dist[v] <= frontier_max
                    })
                {
                    clause_in_cone[cid] = true;
                    for &l in cl {
                        let v = lit_var(l);
                        if v <= n && var_dist[v] == u8::MAX {
                            work.bytes_copied += 8;
                            work.word_ops += 1;
                            newly_reached.push(v);
                        }
                    }
                }
            }
            let next_dist = (hop + 1) as u8;
            for &v in &newly_reached {
                if var_dist[v] == u8::MAX {
                    var_dist[v] = next_dist;
                }
            }
        }
    }

    (var_dist, clause_in_cone, bin_deg)
}
pub(super) fn cone_counts(
    cur: &Formula,
    spec: &FlLocalSpec,
    work: &mut Work,
    var_dist: &[u8],
    clause_in_cone: &mut [bool],
) -> (Vec<bool>, usize) {
    let (n, m) = (cur.num_vars, cur.num_clauses());
    // Induced H-hop subgraph closure: include any clause whose variables are all
    // within distance <= hops (e.g., catches 1-hop triangle contradictions (-2, -3)
    // between two 1-hop neighbors of seed 1 without expanding to hop H+1).
    if spec.hops >= 1 {
        let max_d = spec.hops as u8;
        for cid in 0..m {
            if clause_in_cone[cid] {
                continue;
            }
            let cl = cur.clause(cid);
            work.clause_scans += 1;
            work.literal_reads += cl.len() as u64;
            if !cl.is_empty()
                && cl.iter().all(|&l| {
                    let v = lit_var(l);
                    v <= n && var_dist[v] <= max_d
                })
            {
                clause_in_cone[cid] = true;
            }
        }
    }
    work.bytes_copied += (n + 1) as u64;
    work.word_ops += m as u64;
    let mut orig_in_cone = vec![false; n + 1];
    let mut cone_clauses = 0usize;
    for cid in 0..m {
        if clause_in_cone[cid] {
            cone_clauses += 1;
            work.clause_scans += 1;
            work.literal_reads += cur.clause(cid).len() as u64;
            for &l in cur.clause(cid) {
                let v = lit_var(l);
                if v <= n {
                    orig_in_cone[v] = true;
                }
            }
        }
    }
    (orig_in_cone, cone_clauses)
}

/// Each entry starts with a fresh history and the same frame and limits.
pub(super) fn compare_policy(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    args: &str,
    limit: Option<u64>,
) -> Result<String, String> {
    let names: Vec<_> = args.split_whitespace().collect();
    if names.len() < 2 {
        return Err("Expected compare-policy NAME NAME [...]".into());
    }
    let mut baseline = None;
    let mut decided = BTreeSet::new();
    let mut completed = 0;
    let mut base_nodes = None;
    let mut rows = vec![];
    for (i, name) in names.iter().enumerate() {
        if !macros.contains_key(*name) && !name.contains('(') {
            return Err(format!("Expected a named policy: {name}"));
        }
        let p = program::Program::run(frame, cfg, macros, name, limit)?;
        if p.exploratory {
            return Err("Cannot compare exploratory policies".into());
        }
        let run = search::Search::evaluate(&p, frame, cfg, macros, limit, None, true)?;
        let verdict = run.score.verdict();
        let solver = run.score.cost();
        let selectors = run.selector_cost;
        let total = solver.saturating_add(selectors);
        let complete = matches!(verdict, "SAT" | "UNSAT");
        if complete {
            completed += 1;
            decided.insert(verdict);
        }
        if i == 0 && complete && total > 0 {
            baseline = Some(total)
        }
        let ratio = baseline
            .filter(|_| complete)
            .map_or("null".to_string(), |b| {
                format!("{:.9}", total as f64 / b as f64)
            });
        let verified = if verdict == "SAT" {
            if run.witness.is_some() {
                "true"
            } else {
                "false"
            }
        } else {
            "null"
        };
        let nodes = run.score.nodes;
        let splits = run.score.splits;
        if i == 0 && complete && nodes > 0 {
            base_nodes = Some(nodes);
        }
        let node_ratio = base_nodes
            .filter(|_| complete)
            .map_or("null".to_string(), |b| {
                format!("{:.9}", nodes as f64 / b as f64)
            });
        if cfg.json_mode {
            rows.push(format!(r#"{{"policy":"{}","verdict":"{verdict}","verified":{verified},"nodes":{nodes},"splits":{splits},"solver_cost":{solver},"selector_cost":{selectors},"total_cost":{total},"ratio":{ratio},"node_ratio":{node_ratio},"native_calls":{},"profile":{},"audit":{}}}"#,json_escape(name),run.native_calls,run.profile_json(cfg,limit),run.audit_json(total)));
        } else {
            rows.push(format!("{name} {verdict} verified={verified} nodes={nodes} splits={splits} solver={solver} selectors={selectors} total={total} ratio={ratio} node_ratio={node_ratio}\n{}",run.profile_json(cfg,limit)))
        }
    }
    let complete_agreement = completed == names.len() && decided.len() == 1;
    let agree = if decided.len() > 1 {
        "false"
    } else if decided.is_empty() {
        "null"
    } else {
        "true"
    };
    Ok(if cfg.json_mode {
        format!(
            r#"{{"event":"compare_policy","agreement":{agree},"complete_agreement":{complete_agreement},"completed":{completed},"rows":[{}]}}"#,
            rows.join(",")
        )
    } else {
        format!(
            "Agreement among decided policies {agree} complete_agreement={complete_agreement} completed={completed}\n{}",
            rows.join("\n")
        )
    })
}

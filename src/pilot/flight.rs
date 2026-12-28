//! Structural choices and per-policy instrumentation.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Counter {
    pub calls: u64,
    pub ticks: u64,
    pub hits: u64,
    pub misses: u64,
}
#[derive(Clone, Default)]
pub(super) struct Profile {
    pub rows: BTreeMap<String, Counter>,
    pub invocations: BTreeMap<String, u64>,
    pub probes: BTreeMap<String, u64>,
    pub last: String,
}
impl Profile {
    pub fn charge(&mut self, name: &str, owner: &str, ticks: u64) {
        for key in [name.to_owned(), format!("macro:{owner}")] {
            let c = self.rows.entry(key).or_default();
            c.calls += 1;
            c.ticks += ticks;
        }
        self.last = name.into();
    }
    pub fn merge(&mut self, other: &Self) {
        for (key, v) in &other.rows {
            let c = self.rows.entry(key.clone()).or_default();
            c.ticks += v.ticks;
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
        }
    }
    pub fn json(&self) -> String {
        let rows = self
            .rows
            .iter()
            .map(|(k, c)| {
                format!(
                    r#""{}":{{"calls":{},"ticks":{},"cache_hits":{},"no_candidate":{}}}"#,
                    json_escape(k),
                    c.calls,
                    c.ticks,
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
            r#"{{"costs":{{{rows}}},"macro_calls":{{{calls}}},"probing":{{{probes}}},"last_operation":"{}"}}"#,
            json_escape(&self.last)
        )
    }
}

#[derive(Clone, Default)]
pub(super) struct Cache {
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
    ticks: &mut u64,
) -> Option<SelectorValue> {
    let mut edges = BTreeSet::new();
    let mut degree = vec![0usize; f.num_vars + 1];

    let pair = |a: Lit, b: Lit| (a.min(b), a.max(b));
    for id in 0..f.num_clauses() {
        let cl = f.clause(id);
        for &l in cl {
            degree[lit_var(l)] += 1;
        }
        if let &[a, b] = cl {
            if lit_var(a) != lit_var(b) {
                edges.insert(pair(lit_neg(a), lit_neg(b)));
            }
        }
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
            forward.entry(a).or_default().push(b);
        }
        let mut work = Work::default();
        for (&a, next) in &forward {
            for (i, &b) in next.iter().enumerate() {
                for &c in &next[i + 1..] {
                    work.binary_edges += 1;
                    if lit_var(b) != lit_var(c) && edges.contains(&(b, c)) {
                        for l in [a, b, c] {
                            amo[lit_var(l)] += 1;
                        }
                    }
                }
            }
        }
        *ticks += work.cache_ticks();
        return ranked(amo);
    }
    let mut groups = BTreeSet::new();
    let mut work = Work::default();
    for id in 0..f.num_clauses() {
        let cl = f.clause(id);
        if cl.len() < 2 {
            continue;
        }
        if cl.iter().enumerate().all(|(i, &a)| {
            cl[..i].iter().all(|&b| {
                work.binary_edges += 1;
                lit_var(a) != lit_var(b) && edges.contains(&pair(a, b))
            })
        }) {
            let mut g = cl.to_vec();
            g.sort_unstable();
            groups.insert(g);
        }
    }
    *ticks += work.cache_ticks();
    if sel == "@top-eo-var" {
        let mut counts = vec![0; f.num_vars + 1];
        for g in groups {
            for l in g {
                counts[lit_var(l)] += 1;
            }
        }
        return ranked(counts);
    }
    let mut groups: Vec<_> = groups.into_iter().collect();
    groups.sort_by_key(|g| {
        let pressure = if sel == "@tightest-eo" {
            g.iter().map(|&l| degree[lit_var(l)]).sum::<usize>()
        } else {
            0
        };
        (g.len(), std::cmp::Reverse(pressure))
    });
    groups
        .get(index)
        .map(|g| SelectorValue::Lits(g.iter().map(|&l| lit_to_dimacs(l) as i64).collect()))
}

pub(super) fn portfolio<W: Write>(
    out: &mut W,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    limit: Option<u64>,
    rest: &str,
) -> Result<Option<Vec<u8>>, String> {
    let mut plans = vec![];
    for token in rest.split_whitespace() {
        let (name, n) = token
            .rsplit_once(':')
            .ok_or("Expected portfolio CALL:TICKS ...")?;
        params::bind(macros, name)?;
        let budget = n
            .parse::<u64>()
            .ok()
            .filter(|&n| n > 0)
            .ok_or("Expected positive portfolio budget")?;
        plans.push((name, budget));
    }
    if plans.is_empty() {
        return Err("Expected portfolio CALL:TICKS ...".into());
    }
    let (mut solver, mut selectors, mut native) = (0u64, 0u64, 0u64);
    let mut verdict = "INCOMPLETE";
    let mut attempts = vec![];
    let mut model = None;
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
        let p = program::Program::run(frame, &local, macros, name, lim)?;
        if p.exploratory {
            return Err("Portfolio requires problem-preserving policies".into());
        }
        let run = search::Search::evaluate(&p, frame, &local, macros, lim, None)?;
        let cost = run.score.ticks();
        let total = cost.saturating_add(run.selector_ticks);
        solver = solver.saturating_add(cost);
        selectors = selectors.saturating_add(run.selector_ticks);
        native += run.native_calls;
        verdict = run.score.verdict();
        attempts.push(format!(r#"{{"call":"{}","budget":{},"verdict":"{}","cache_ticks":{},"selector_ticks":{},"total_ticks":{},"policy_nodes":{},"profile":{}}}"#,json_escape(name),local.flight.total.unwrap(),verdict,cost,run.selector_ticks,total,run.policy_nodes,run.profile_json(&local,lim)));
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
    let attempts = attempts.join(",");
    if cfg.json_mode {
        let _ = writeln!(
            out,
            r#"{{"event":"portfolio","verdict":"{verdict}","cache_ticks":{solver},"selector_ticks":{selectors},"total_ticks":{total},"native_calls":{native},"model_available":{},"attempts":[{attempts}]}}"#,
            model.is_some()
        );
    } else {
        let _ = writeln!(out, "portfolio -> {verdict} total={total} [{attempts}]");
    }
    Ok(model)
}
pub(super) fn neighborhood(
    cur: &Formula,
    spec: &FlLocalSpec,
    work: &mut Work,
) -> (Vec<u8>, Vec<bool>, Vec<u32>) {
    let (n, m) = (cur.num_vars, cur.num_clauses());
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
            work.clause_visits += 1;
            work.literal_reads += cl.len() as u64;
            if cl.len() == 2 {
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
                work.clause_visits += 1;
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
            work.clause_visits += 1;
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
    let mut orig_in_cone = vec![false; n + 1];
    let mut cone_clauses = 0usize;
    for cid in 0..m {
        if clause_in_cone[cid] {
            cone_clauses += 1;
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

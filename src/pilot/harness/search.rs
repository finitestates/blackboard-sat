use super::*;
fn generate(s: &Spec, i: usize, rng: &mut u64) -> String {
    let x = draw(rng);
    let selector = ["@top-var", "@top-jw", "@top-bal-var", "@top-bve-shrink"][(x % 4) as usize];
    let selector = if s.regular && selector == "@top-jw" {
        "@top-var"
    } else {
        selector
    };
    let bve = format!("try resolve {selector} else noop");
    let fl = format!(
        "try fl-local cands hops=1 limit={} @top-var else noop",
        1 + (x >> 8) % 8
    );
    let guard = if s.regular {
        "remaining_live_slots"
    } else {
        "free_der_slots"
    };
    let k = 1 + (x >> 16) % 16;
    let action = match i % 12 {
 8 if !s.regular=>format!("if free_ext > 0 and free_der_slots >= 3 then {{ try ext-def @top-pair else noop }} else {{ {fl} }}"),
 9 if !s.regular=>format!("probe budget=8 {{ {bve} }} ; if probe.peak_slots <= {k} then {{ {bve} }} else {{ {fl} }}"),
 10=>format!("try sym-break mode=compact auto else {{ {fl} }}"),
 11=>format!("try resolve @top-bve-shrink else {{ {fl} }}"),
 8|9=>format!("if remaining_live_slots >= {k} then {{ {bve} }} else {{ {fl} }}"),
        0 => format!("if {guard} >= {k} then {{ {bve} }} else noop"),
        1 => format!("if remaining_live_slots >= {k} then {{ {fl} }} else noop"),
        2 => bve,
        3 => fl,
        4 if !s.regular => format!(
            "probe budget={} {{ {bve} }} ; if probe.dslots >= -{k} then {{ {bve} }} else noop",
            2 + (x >> 24) % 16
        ),
        4 => format!("if remaining_compute_fuel >= {k} then {{ {bve} }} else noop"),
        5 => format!("repeat {} do {{ {bve} }}", 2 + x % 3),
        6 => format!("if used_live_slots < {k} then {{ {fl} }} else {{ {bve} }}"),
        _ => "noop".into(),
    };
    let split = if x & 16 == 0 { "@top-var" } else { "@top-jw" };
    if s.regular {
        format!("macro descend = if active-at-most 18 then solve-leaf else split {split} recurse descend\n{action} ; descend")
    } else if x & 32 == 0 {
        format!("{action} ; solve-leaf")
    } else {
        format!(
            "{action} ; if depth >= {} or n <= 12 then solve-leaf else split {split}",
            1 + x % 3
        )
    }
}
fn aggregate(s: &Spec, key: &str, rows: &[Metrics], cases: &[Case]) -> f64 {
    let mut v: Vec<_> = rows
        .iter()
        .map(|r| r.get(key).copied().unwrap_or(0) as f64)
        .collect();
    let n = v.len();
    match s.aggregate.as_str() {
        "sum" => v.iter().sum(),
        "median" => {
            v.sort_unstable_by(f64::total_cmp);
            (v[n / 2] + v[(n - 1) / 2]) / 2.0
        }
        "per_family_mean" => {
            let mut groups = BTreeMap::new();
            for (x, c) in v.iter().zip(cases) {
                let (total, count) = groups.entry(&c.family).or_insert((0.0, 0.0));
                *total += x;
                *count += 1.0;
            }
            groups.values().map(|(x, k)| x / k).sum::<f64>() / groups.len() as f64
        }
        // One unit of smoothing keeps zero decisions and zero-space solves finite.
        _ => (v
            .iter()
            .zip(cases)
            .map(|(x, c)| {
                ((x + 1.0) / (c.baseline.get(key).copied().unwrap_or(0) as f64 + 1.0)).ln()
            })
            .sum::<f64>()
            / n as f64)
            .exp(),
    }
}
#[derive(Default)]
struct Trial {
    train_ablation_gain: Option<f64>,
    program: Option<ir::Program>,
    parent: Option<usize>,
    id: usize,
    src: String,
    rejection: Option<String>,
    totals: Metrics,
    scores: Vec<f64>,
    tested: usize,
}
impl Trial {
    fn score(&self) -> f64 {
        self.scores.iter().sum()
    }
    fn dominates(&self, other: &Self) -> bool {
        dominates(&self.scores, &other.scores)
    }
}
fn dominates(a: &[f64], b: &[f64]) -> bool {
    a.iter().zip(b).all(|(x, y)| x <= y) && a.iter().zip(b).any(|(x, y)| x < y)
}
fn evaluate(s: &Spec, cases: &[Case], id: usize, src: String, train: bool) -> Result<Trial> {
    let mut t = Trial {
        id,
        src,
        totals: Metrics::from([
            ("active_branches".into(), 0),
            ("branch_balance_ppm".into(), 0),
        ]),
        ..Default::default()
    };
    let p = match Policy::compile(&t.src, s, train) {
        Ok(p) => p,
        Err(e) => {
            t.rejection = Some(e);
            return Ok(t);
        }
    };
    let mut rows = vec![];
    let mut branches = Branches::default();
    for c in cases {
        let cap = if train {
            s.limits
                .get("fuel")
                .map_or(s.cap, |n| s.cap.min(n.saturating_add(1)))
        } else {
            s.cap
        };
        let (status, row) = match p.measure(&c.f, s, cap, train, &mut branches) {
            Ok(pair) => pair,
            Err(e) if e.contains("witness") => return Err(format!("{}: {e}", c.name)),
            Err(e) => {
                t.rejection = Some(format!("{}: {e}", c.name));
                return Ok(t);
            }
        };
        if row["solved"] != 0 && status != c.truth {
            return Err(format!("verdict mismatch on {} for trial {id}", c.name));
        }
        let (active, balance) = branches.metrics();
        t.totals.insert("active_branches".into(), active);
        t.totals.insert("branch_balance_ppm".into(), balance);
        t.tested += 1;
        for (key, v) in &row {
            let total = t.totals.entry(key.clone()).or_default();
            if matches!(
                key.as_str(),
                "peak_slots" | "used_live_slots" | "ext_vars_used"
            ) {
                *total = (*total).max(*v)
            } else {
                *total = total.saturating_add(*v)
            }
        }
        if train {
            if let Some((k, _)) = s.limits.iter().find(|(k, v)| row[*k] > **v) {
                t.rejection = Some(format!("limit {k}"));
                return Ok(t);
            }
            if s.all && row["solved"] == 0 {
                t.rejection = Some(format!("require_solved_all {status}"));
                return Ok(t);
            }
        }
        rows.push(row);
    }
    if train {
        let (active, balance) = branches.metrics();
        if s.require_active && active == 0 {
            t.rejection = Some("require_active_branch".into());
            return Ok(t);
        }
        if balance < s.min_balance {
            t.rejection = Some("min_branch_balance".into());
            return Ok(t);
        }
        for (k, min) in &s.min {
            if t.totals.get(k).copied().unwrap_or(0) < *min {
                t.rejection = Some(format!("min_op_fires {k}"));
                return Ok(t);
            }
        }
    }
    t.scores = s
        .objectives
        .iter()
        .map(|(k, w)| {
            let v = match k.as_str() {
                "active_branches" | "branch_balance_ppm" => t.totals[k] as f64,
                _ => aggregate(s, k, &rows, cases),
            };
            v * w
        })
        .collect();
    if !t.score().is_finite() {
        return Err("objective overflow".into());
    }
    if train && s.require_gain && words(&t.src).any(telemetry) {
        let full = |x: &Trial| {
            x.rejection.is_none() && x.totals.get("solved") == Some(&(cases.len() as u64))
        };
        let mut complete = full(&t);
        let mut worst_gain = f64::INFINITY;
        for (name, src) in training_controls(&t.src) {
            let control = evaluate(s, cases, id, src, false)?;
            complete &= full(&control);
            let (passed, gain) = compare_control(s, &t, &control, s.margin);
            worst_gain = worst_gain.min(gain);
            if !complete || !passed {
                t.rejection
                    .get_or_insert_with(|| format!("require_ablation_gain {name}"));
            }
        }
        if complete && worst_gain.is_finite() {
            t.train_ablation_gain = Some(worst_gain);
        }
    }
    Ok(t)
}

fn perf_indices(s: &Spec) -> Vec<usize> {
    let idx: Vec<usize> = s
        .objectives
        .iter()
        .enumerate()
        .filter_map(|(i, (k, _))| {
            (!matches!(k.as_str(), "active_branches" | "branch_balance_ppm")).then_some(i)
        })
        .collect();
    if idx.is_empty() {
        (0..s.objectives.len()).collect()
    } else {
        idx
    }
}

fn perf_sum(scores: &[f64], idx: &[usize]) -> f64 {
    idx.iter().map(|&i| scores[i]).sum()
}

/// Compare candidate against a forced/bare ablation control on performance
/// objectives only (excluding active_branches / branch_balance_ppm so forcing
/// a guard cannot grant a spurious gain).
fn compare_control(s: &Spec, orig: &Trial, ctrl: &Trial, margin: f64) -> (bool, f64) {
    let idx = perf_indices(s);
    if !s.pareto || idx.len() <= 1 {
        let orig_sum = perf_sum(&orig.scores, &idx);
        let ctrl_sum = perf_sum(&ctrl.scores, &idx);
        let gain = ctrl_sum - orig_sum;
        return (gain > 0.0 && gain >= margin * ctrl_sum.abs(), gain);
    }
    let o: Vec<f64> = idx.iter().map(|&i| orig.scores[i]).collect();
    let c: Vec<f64> = idx.iter().map(|&i| ctrl.scores[i]).collect();
    let ctrl_dominates = dominates(&c, &o);
    let mut best_rel = f64::NEG_INFINITY;
    let mut improved_margin = false;
    for (&ov, &cv) in o.iter().zip(&c) {
        let diff = cv - ov;
        let denom = cv.abs().max(1.0);
        best_rel = best_rel.max(diff / denom);
        if diff > 0.0 && diff >= margin * cv.abs() {
            improved_margin = true;
        }
    }
    let passed = !ctrl_dominates && improved_margin;
    let gain = if ctrl_dominates {
        best_rel.min(-1e-9)
    } else {
        best_rel
    };
    (passed, gain)
}

fn strip_probes(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        let boundary = i == 0
            || (!bytes[i - 1].is_ascii_alphanumeric()
                && bytes[i - 1] != b'_'
                && bytes[i - 1] != b'.');
        if boundary
            && src[i..].starts_with("probe")
            && bytes
                .get(i + 5)
                .is_some_and(|b| b.is_ascii_whitespace() || *b == b'{')
        {
            let mut j = i + 5;
            while j < bytes.len() && bytes[j] != b'{' && bytes[j] != b';' {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'{' {
                let mut depth = 0usize;
                while j < bytes.len() {
                    if bytes[j] == b'{' {
                        depth += 1;
                    } else if bytes[j] == b'}' {
                        depth -= 1;
                        if depth == 0 {
                            j += 1;
                            break;
                        }
                    }
                    j += 1;
                }
                if depth == 0 {
                    out.push_str("noop");
                    i = j;
                    continue;
                }
            }
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn training_controls(src: &str) -> Vec<(&'static str, String)> {
    let mut out = Vec::with_capacity(4);
    for (name, code) in forced(src) {
        let bare = strip_probes(&code);
        let has_probe = bare != code;
        out.push((name, code));
        if has_probe {
            let bare_name = if name == "force_true" {
                "bare_true"
            } else {
                "bare_false"
            };
            out.push((bare_name, bare));
        }
    }
    out
}

fn controls(src: &str) -> Vec<(&'static str, String)> {
    if !words(src).any(telemetry) {
        return vec![];
    }
    let mut out = vec![];
    for (name, value) in [("zero", "0"), ("constant", "1")] {
        let mut code = String::new();
        for part in
            src.split_inclusive(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
        {
            let word = words(part).next().unwrap();
            code.push_str(if telemetry(word) { value } else { word });
            code.push_str(&part[word.len()..]);
        }
        out.push((name, code))
    }
    out.extend(training_controls(src));
    out
}
fn forced(src: &str) -> [(&'static str, String); 2] {
    [("force_true", "1 == 1"), ("force_false", "1 == 0")].map(|(name, cond)| {
        let mut code = String::new();
        let mut tail = src;
        while let Some((head, rest)) = tail.split_once("if ") {
            code.push_str(head);
            code.push_str("if ");
            let Some((guard, after)) = rest.split_once(" then") else {
                tail = rest;
                break;
            };
            code.push_str(if words(guard).any(telemetry) {
                cond
            } else {
                guard
            });
            code.push_str(" then");
            tail = after;
        }
        code.push_str(tail);
        (name, code)
    })
}
fn json(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c)
            }
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
fn csv(s: &str) -> String {
    format!("\"{}\"", s.replace('"', "\"\""))
}
fn metrics(m: &Metrics) -> String {
    format!(
        "{{{}}}",
        m.iter()
            .map(|(k, v)| format!("{}:{v}", json(k)))
            .collect::<Vec<_>>()
            .join(",")
    )
}
fn reason(t: &Trial) -> String {
    t.rejection.as_deref().map_or_else(|| "null".into(), json)
}
fn ablate(s: &Spec, held: &[Case], t: &Trial, md: &mut String) -> Result<(bool, f64, String)> {
    let idx = perf_indices(s);
    let orig_perf = perf_sum(&t.scores, &idx);
    let orig_complete =
        t.rejection.is_none() && t.totals.get("solved") == Some(&(held.len() as u64));
    let mut reports = vec![];
    let mut best_perf = f64::INFINITY;
    let mut all_complete = orig_complete;
    let mut beats_all = true;
    for (name, src) in controls(&t.src) {
        let control = evaluate(s, held, t.id, src, false)?;
        let ctrl_complete = control.rejection.is_none()
            && control.totals.get("solved") == Some(&(held.len() as u64));
        all_complete &= ctrl_complete;
        let ctrl_perf = perf_sum(&control.scores, &idx);
        let (passed, _) = compare_control(s, t, &control, 0.0);
        beats_all &= passed;
        md.push_str(&format!(
            "| {} | {name} | {} | {} | | |\n",
            t.id,
            control.score(),
            control.totals.get("solved").copied().unwrap_or(0)
        ));
        if ctrl_complete {
            best_perf = best_perf.min(ctrl_perf);
        }
        reports.push(format!(
            r#"{{"control":"{name}","score":{},"metrics":{},"error":{}}}"#,
            control.score(),
            metrics(&control.totals),
            reason(&control)
        ));
    }
    let delta = if reports.is_empty() || !orig_complete || !best_perf.is_finite() {
        0.0
    } else {
        best_perf - orig_perf
    };
    Ok((
        !reports.is_empty() && all_complete && beats_all,
        delta,
        reports.join(","),
    ))
}
fn save(out: &Path, name: &str, contents: &str) -> Result<()> {
    fs::write(out.join(name), contents).map_err(|e| e.to_string())
}
struct Candidate {
    id: usize,
    src: String,
    program: Option<ir::Program>,
    parent: Option<usize>,
}

fn suite_bounds(s: &Spec, train: &[Case]) -> ir::Bounds {
    let max_n = train.iter().map(|c| c.f.num_vars).max().unwrap_or(24) as u32;
    let max_m = train
        .iter()
        .map(|c| c.f.num_clauses() + c.f.unit_lits.len())
        .max()
        .unwrap_or(96) as u32;
    ir::Bounds {
        der_cap: s.der.unwrap_or(64).min(u32::MAX as usize) as u32,
        ext_cap: s.ext.unwrap_or(8),
        max_n,
        max_m,
    }
}

// Draw a complete generation from a frozen archive. The worker pool only
// controls how many of these independent evaluations run concurrently.
const GENERATION: usize = 8;
fn propose(
    s: &Spec,
    bounds: ir::Bounds,
    id: usize,
    parents: &[(usize, &ir::Program)],
    rng: &mut u64,
    seen: &mut BTreeSet<String>,
) -> Result<Candidate> {
    // Bound retries if the static requirements contradict one another.
    // In that case let normal validation report the constraint violation.
    let mut rejected = None;
    for attempt in 0..128 {
        let (program, parent) = if parents.is_empty() || attempt >= 96 {
            (ir::Program::random(rng, bounds), None)
        } else {
            let i = (draw(rng) % parents.len() as u64) as usize;
            let j = if parents.len() > 1 {
                (i + 1 + (draw(rng) % (parents.len() - 1) as u64) as usize) % parents.len()
            } else {
                i
            };
            (
                parents[i].1.mutate(parents[j].1, rng, bounds),
                Some(parents[i].0),
            )
        };
        let src = program.to_string();
        if seen.contains(&src) {
            continue;
        }
        let candidate = Candidate {
            id,
            src,
            program: Some(program),
            parent,
        };
        if Policy::compile(&candidate.src, s, true).is_ok() {
            seen.insert(candidate.src.clone());
            return Ok(candidate);
        }
        rejected = Some(candidate);
    }
    let candidate = rejected.ok_or("could not draw a distinct policy")?;
    seen.insert(candidate.src.clone());
    Ok(candidate)
}

fn warm_worker_tls() {
    let _ = std::collections::hash_map::RandomState::new();
    let _ = reserve_slots(0, 1);
    reset_slot_peak();
}

fn batch(s: &Spec, cases: &[Case], jobs: Vec<Candidate>) -> Result<Vec<Trial>> {
    let total = jobs.len();
    if total == 0 {
        return Ok(vec![]);
    }
    if s.threads <= 1 || total == 1 {
        warm_worker_tls();
        return jobs
            .into_iter()
            .map(|job| {
                let mut t = evaluate(s, cases, job.id, job.src, true)?;
                t.program = job.program;
                t.parent = job.parent;
                Ok(t)
            })
            .collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let workers = s.threads.min(total);
    let shards: Vec<Result<Vec<(usize, Trial)>>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| -> Result<Vec<(usize, Trial)>> {
                    warm_worker_tls();
                    let mut done = Vec::new();
                    loop {
                        let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= total {
                            break;
                        }
                        let job = &jobs[idx];
                        let mut t = evaluate(s, cases, job.id, job.src.clone(), true)?;
                        t.program = job.program.clone();
                        t.parent = job.parent;
                        done.push((idx, t));
                    }
                    Ok(done)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().map_err(|_| "trial worker panicked".to_string())?)
            .collect()
    });
    let mut indexed = Vec::with_capacity(total);
    for shard in shards {
        indexed.extend(shard?);
    }
    indexed.sort_unstable_by_key(|(idx, _)| *idx);
    Ok(indexed.into_iter().map(|(_, t)| t).collect())
}

/// Compile candidates independently on each worker. Commit results in trial
/// order, so thread scheduling never decides ties in the archive.
pub fn run(s: &Spec, out: &Path) -> Result<()> {
    fs::create_dir_all(out).map_err(|e| e.to_string())?;
    save(
        out,
        "spec.txt",
        &s.raw
            .iter()
            .map(|(k, v)| format!("{k} = {v}\n"))
            .collect::<String>(),
    )?;
    let base = match s.aggregate.strip_prefix("geomean_ratio:").unwrap_or("rfs") {
        "rfs" => Policy::Oracle,
        "dfs" => Policy::Dfs,
        path => Policy::compile(&read(path)?, s, false)?,
    };
    let mut cache = BTreeMap::new();
    let train = load(s, "train", &base, &mut cache)?;
    let held = load(s, "held_out", &base, &mut cache)?;
    drop(cache);
    let bounds = suite_bounds(s, &train);
    let mut baseline = format!("split,instance,family,truth,{}\n", METRICS.join(","));
    for (split, cases) in [("train", &train), ("held_out", &held)] {
        for c in cases {
            baseline.push_str(&format!(
                "{split},{},{},{},{}\n",
                csv(&c.name),
                csv(&c.family),
                c.truth,
                METRICS.map(|k| c.baseline[k].to_string()).join(",")
            ))
        }
    }
    save(out, "baseline.csv", &baseline)?;
    let mut log = fs::File::create(out.join("trials.jsonl")).map_err(|e| e.to_string())?;
    let mut archive: Vec<Trial> = vec![];
    // Only fully scored near misses may seed a generation without finalists.
    let mut bootstrap: Vec<Trial> = vec![];
    let mut rng = s.seed;
    let files = s
        .raw
        .get("policies")
        .map(|v| list(v).map(read).collect::<Result<Vec<_>>>())
        .transpose()?
        .unwrap_or_default();
    let mut seen = BTreeSet::new();
    let warmup = (s.trials / 4).min(16);
    let legacy = s.regular || (!s.evolve && s.trials <= 16);
    let mut start = 0;
    while start < s.trials {
        let end = if s.evolve && start < warmup {
            warmup
        } else {
            start.saturating_add(GENERATION).min(s.trials)
        };
        let bootstrapping = archive.is_empty();
        let pool = if bootstrapping { &bootstrap } else { &archive };
        let parents = pool
            .iter()
            .filter_map(|t| t.program.as_ref().map(|p| (t.id, p)))
            .collect::<Vec<_>>();
        let mut jobs = Vec::new();
        for id in start..end {
            let supplied = files
                .get(id)
                .filter(|src| legacy || seen.insert((*src).clone()));
            let job = if supplied.is_some() || legacy {
                let src = supplied
                    .cloned()
                    .unwrap_or_else(|| generate(s, id, &mut rng));
                Candidate {
                    id,
                    src,
                    program: None,
                    parent: None,
                }
            } else {
                let pool = if s.evolve && id >= warmup {
                    &parents[..]
                } else {
                    &[]
                };
                propose(s, bounds, id, pool, &mut rng, &mut seen)?
            };
            jobs.push(job);
        }
        start = end;
        for t in batch(s, &train, jobs)? {
            let parent = t.parent.map_or_else(|| "null".into(), |i| i.to_string());
            let bootstrap_parent = bootstrapping && t.parent.is_some();
            let gain = t
                .train_ablation_gain
                .map_or_else(|| "null".into(), |g| g.to_string());
            writeln!(log,
                r#"{{"trial":{},"parent":{parent},"bootstrap_parent":{bootstrap_parent},"train_ablation_gain":{gain},"policy":{},"tested":{},"accepted":{},"reason":{},"metrics":{},"objectives":{:?}}}"#,
                t.id,json(&t.src),t.tested,t.rejection.is_none(),reason(&t),metrics(&t.totals),t.scores
            ).map_err(|e|e.to_string())?;
            if t.rejection.is_some() {
                // Training gain is only populated after every other gate passes.
                if s.evolve
                    && archive.is_empty()
                    && t.program.is_some()
                    && t.train_ablation_gain.is_some()
                {
                    bootstrap.push(t);
                    bootstrap.sort_by(|a, b| {
                        b.train_ablation_gain
                            .unwrap()
                            .total_cmp(&a.train_ablation_gain.unwrap())
                            .then(a.id.cmp(&b.id))
                    });
                    bootstrap.truncate(s.top);
                }
                continue;
            }
            if s.pareto {
                if archive.iter().any(|a| a.dominates(&t)) {
                    continue;
                }
                if let Some(pos) = archive.iter().position(|a| a.scores == t.scores) {
                    if t.src.len() < archive[pos].src.len() {
                        archive[pos] = t;
                    }
                    continue;
                }
                archive.retain(|a| !t.dominates(a));
                archive.push(t);
            } else {
                archive.push(t);
                archive.sort_by(|a, b| a.score().total_cmp(&b.score()));
                archive.truncate(s.top);
            }
        }
    }
    let mut front = format!(
        "trial,policy,score,{},held_solved,telemetry_verified,telemetry_delta\n",
        s.objectives
            .iter()
            .map(|(k, _)| csv(k))
            .collect::<Vec<_>>()
            .join(",")
    );
    let mut md=String::from("# Held-out telemetry ablations\n\nPositive deltas favor the original policy over its best control. Verification requires every run to solve the full held-out suite.\n\n| Trial | Control | Score | Solved | Verified | Delta |\n|---|---|---:|---:|---|---:|\n");
    let mut summaries = vec![];
    for t in archive {
        let name = format!("finalist-{}.pilot", t.id);
        save(out, &name, &t.src)?;
        let original = evaluate(s, &held, t.id, t.src.clone(), false)?;
        let mut controls_md = String::new();
        let (verified, delta, reports) = ablate(s, &held, &original, &mut controls_md)?;
        let solved = original.totals.get("solved").copied().unwrap_or(0);
        front.push_str(&format!(
            "{},{name},{},{},{solved},{verified},{delta}\n",
            t.id,
            t.score(),
            t.scores
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",")
        ));
        md.push_str(&format!(
            "| {} | original | {} | {solved} | {verified} | {delta} |\n",
            t.id,
            original.score()
        ));
        md.push_str(&controls_md);
        summaries.push(format!(r#"{{"trial":{},"held_score":{},"error":{},"metrics":{},"telemetry_verified":{verified},"telemetry_delta":{delta},"controls":[{reports}]}}"#,t.id,original.score(),reason(&original),metrics(&original.totals)));
    }
    save(out, "pareto.csv", &front)?;
    save(out, "ablation.md", &md)?;
    save(
        out,
        "ablation.json",
        &format!("[{}]\n", summaries.join(",\n")),
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn spec(extra: &str) -> Spec {
        Spec::parse(&format!(
            "train = php:2..3\nheld_out = planted3:6:10:9..10\n{extra}"
        ))
        .unwrap()
    }
    #[test]
    fn constraints_are_checked_at_the_right_stage() {
        let s = spec("forbid_ops=bve");
        let cases = load(&s, "train", &Policy::Oracle, &mut BTreeMap::new()).unwrap();
        let test = |s: &Spec, src: &str| evaluate(s, &cases, 0, src.into(), true).unwrap();
        let dead = "if n < 0 then resolve 1 ; solve-leaf";
        let t = test(&s, dead);
        assert_eq!(t.tested, 0);
        assert_eq!(t.rejection.as_deref(), Some("forbid_ops bve"));
        for rule in [
            "max_ast_nodes=1",
            "require_ops=bve",
            "allow_introspect=false",
        ] {
            let t = test(&spec(rule), "if free_ext > 0 then noop ; solve-leaf");
            assert_eq!(t.tested, 0);
            assert!(t.rejection.is_some());
        }
        let t = test(&spec("require_ops=bve\nmin_op_fires=bve:1"), dead);
        assert_eq!(t.tested, 2);
        assert_eq!(t.rejection.as_deref(), Some("min_op_fires fires.bve"));
        let t = test(&spec("max_fuel=0"), "solve-leaf");
        assert_eq!(t.tested, 1);
        assert_eq!(t.rejection.as_deref(), Some("limit fuel"));
        let t = test(&spec("max_ext_vars=0"), "ext-def 1 2 ; solve-leaf");
        assert!(t.rejection.unwrap().contains("ext_vars_used"));
        let t = test(
            &spec("max_peak_slots=0"),
            "probe { ext-def 1 2 } ; solve-leaf",
        );
        assert!(t.rejection.unwrap().contains("peak_slots"));
        let t = test(
            &spec("engine=regular\nrequire_ops=bve\nmin_op_fires=bve:1"),
            "macro step = resolve 1\nstep ; solve-leaf",
        );
        assert!(t.rejection.is_none(), "{:?}", t.rejection);
    }
    #[test]
    fn pareto_and_aggregates() {
        assert!(dominates(&[1., 2.], &[1., 3.]));
        assert!(!dominates(&[1., 4.], &[2., 3.]));
        assert!(!dominates(&[1., 4.], &[1., 4.]));
        let s = spec("aggregate=geomean_ratio:dfs");
        let cases = load(&s, "train", &Policy::Dfs, &mut BTreeMap::new()).unwrap();
        let rows: Vec<_> = cases.iter().map(|c| c.baseline.clone()).collect();
        assert_eq!(aggregate(&s, "fuel", &rows, &cases), 1.);
        for method in ["median", "per_family_mean"] {
            assert_eq!(
                aggregate(
                    &spec(&format!("aggregate={method}")),
                    "solved",
                    &rows,
                    &cases
                ),
                1.
            )
        }
    }
    #[test]
    fn counterfactuals_replay_on_held_out() {
        let s = spec("der_cap=4");
        let held = load(&s, "held_out", &Policy::Oracle, &mut BTreeMap::new()).unwrap();
        let src="probe { ext-def 1 2 } ; if probe.peak_slots >= 3 then noop else { noop ; noop } ; solve-leaf";
        let t = evaluate(&s, &held, 0, src.into(), false).unwrap();
        assert!(t.rejection.is_none());
        let (verified, delta, reports) = ablate(&s, &held, &t, &mut String::new()).unwrap();
        assert!(!verified);
        // Bare controls strip the useless probe and strictly save fuel over original.
        assert!(
            delta < 0.0,
            "expected bare control to beat useless probe, delta={delta}"
        );
        assert_eq!(reports.matches("\"error\":null").count(), 6);
        assert!(reports.contains("\"control\":\"bare_true\""));
        assert!(reports.contains("\"control\":\"bare_false\""));
        assert!(controls("solve-leaf").is_empty());
    }
    #[test]
    fn strip_probes_preserves_nested_braces_and_probe_reads() {
        let src = "probe budget=32 { if n <= 10 then { compact } else { noop } } ; if probe.fuel <= 8 then { noop } else { compact } ; solve-leaf";
        assert_eq!(
            strip_probes(src),
            "noop ; if probe.fuel <= 8 then { noop } else { compact } ; solve-leaf"
        );
    }
    #[test]
    fn activity_objectives_cannot_forge_ablation_gain() {
        let s =
            spec("der_cap=512\nrequire_ablation_gain=true\nobjectives=fuel,active_branches:-1000");
        let cases = load(&s, "train", &Policy::Oracle, &mut BTreeMap::new()).unwrap();
        // Guard flips between php:2 (m=9) and php:3 (m=22) via probe.fuel, but both arms are noops.
        let src = "probe budget=64 { try pass t0 else noop } ; if probe.fuel <= 12 then { noop } else { noop ; noop } ; solve-leaf";
        let t = evaluate(&s, &cases, 0, src.into(), true).unwrap();
        assert_eq!(t.totals["active_branches"], 1);
        assert!(t
            .rejection
            .as_deref()
            .is_some_and(|r| r.starts_with("require_ablation_gain")));
    }
    #[test]
    fn pareto_ablation_recognizes_space_tradeoff() {
        let s = spec("mode=pareto\nobjectives=fuel,peak_slots\nmin_ablation_margin=0.05");
        let mk = |scores: Vec<f64>| Trial {
            scores,
            ..Default::default()
        };
        // Same fuel, 50% fewer peak slots -> accepted in Pareto mode.
        assert!(compare_control(&s, &mk(vec![1000., 2.]), &mk(vec![1000., 4.]), 0.05).0);
        // Identical vector -> rejected.
        assert!(!compare_control(&s, &mk(vec![1000., 2.]), &mk(vec![1000., 2.]), 0.05).0);
        // Dominated by control -> rejected.
        assert!(!compare_control(&s, &mk(vec![1050., 4.]), &mk(vec![1000., 2.]), 0.05).0);
    }
    #[test]
    fn branch_activity_combines_instances_without_merging_sites() {
        for engine in ["regular", "reversible"] {
            let s=spec(&format!("engine={engine}\nrequire_active_branch=true\nobjectives=active_branches:-1,branch_balance_ppm:-1"));
            let mut cases = load(&s, "train", &Policy::Oracle, &mut BTreeMap::new()).unwrap();
            let policy =
                "if n <= 6 then noop else noop ; if n <= 6 then noop else noop ; solve-leaf";
            let t = evaluate(&s, &cases, 0, policy.into(), true).unwrap();
            assert!(t.rejection.is_none(), "{:?}", t.rejection);
            assert_eq!(t.scores, [-2., -500000.]);
            let t = evaluate(
                &s,
                &cases,
                0,
                "if n >= 1 then noop ; if n <= 0 then noop ; solve-leaf".into(),
                true,
            )
            .unwrap();
            assert_eq!(t.rejection.as_deref(), Some("require_active_branch"));
            assert_eq!(t.totals["branch_balance_ppm"], 0);
            cases.extend(
                load(&s, "train", &Policy::Oracle, &mut BTreeMap::new())
                    .unwrap()
                    .into_iter()
                    .take(1),
            );
            let mut strict = s.clone();
            strict.min_balance = 333334;
            let t = evaluate(&strict, &cases, 0, policy.into(), true).unwrap();
            assert_eq!(t.totals["branch_balance_ppm"], 333333);
            assert_eq!(t.rejection.as_deref(), Some("min_branch_balance"));
        }
        assert!(Spec::parse("train=php:3\nheld_out=php:4\nmin_branch_balance=500001").is_err());
    }

    #[test]
    fn leaf_cutoff_cannot_rescue_a_dead_guard() {
        let s = Spec::parse("train=php:3..4\nheld_out=php:2\nrequire_active_branch=true").unwrap();
        let cases = load(&s, "train", &Policy::Oracle, &mut BTreeMap::new()).unwrap();
        for leaf in ["solve-leaf", "{ solve-leaf }"] {
            let src = format!("if remaining_live_slots == 18 then {{ pass t0 }} else noop ; if depth >= 2 or n <= 12 then {leaf} else split @top-jw");
            let t = evaluate(&s, &cases, 0, src, true).unwrap();
            assert_eq!(t.rejection.as_deref(), Some("require_active_branch"));
            assert_eq!(t.totals["active_branches"], 0);
            assert_eq!(t.totals["branch_balance_ppm"], 0);
            assert!(t.totals["fires.split"] > 0 && t.totals["fires.solve-leaf"] > 0);
            assert!(t.train_ablation_gain.is_none());
        }
    }

    #[test]
    fn training_controls_reject_a_tautological_space_guard() {
        let s = spec("der_cap=512\nrequire_ablation_gain=true\nmin_ablation_margin=0.02");
        let cases = load(&s, "train", &Policy::Oracle, &mut BTreeMap::new()).unwrap();
        let src = "if free_der_slots >= 8 then noop else { noop ; noop } ; solve-leaf";
        let t = evaluate(&s, &cases, 0, src.into(), true).unwrap();
        assert_eq!(t.totals["active_branches"], 0);
        assert!(t.train_ablation_gain.unwrap() <= 0.0);
        assert_eq!(
            t.rejection.as_deref(),
            Some("require_ablation_gain force_true")
        );
        assert!(evaluate(&s, &cases, 0, "solve-leaf".into(), true)
            .unwrap()
            .rejection
            .is_none());
    }
}

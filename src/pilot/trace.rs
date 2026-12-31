//! Scoped diagnostics for synchronous Pilot DFS. No trace state enters a search
//! checkpoint, a Work counter or a policy decision.
use super::*;
use std::{cell::RefCell, collections::VecDeque};

#[derive(Default)]
struct Node {
    path: String,
    input: String,
    state: String,
    prior: Work,
    direct: u64,
    depth: usize,
    before: u64,
    steps: Vec<&'static str>,
    residual: String,
    branch: String,
}
#[derive(Default)]
struct Log {
    learning: Option<Learning>,
    hook_previous: u64,
    returning: usize,
    path: Vec<String>,
    owners: Vec<u64>,
    from: u64,
    count: u64,
    tail: usize,
    filter: String,
    loop_guards: bool,
    rows: VecDeque<String>,
    truncated: bool,
    storage: usize,
    failure: Option<String>,
    node: u64,
    depth: usize,
    native: bool,
    compare: bool,
    nodes: Vec<Node>,
    scc: u64,
    scc_cost: u64,
    productive: u64,
    equivs: u64,
    conflicts: u64,
}
thread_local! {static LOG:RefCell<Option<Log>>=const{RefCell::new(None)};}
impl Log {
    fn admit(&mut self, n: usize) -> bool {
        if self.failure.is_some() {
            return false;
        }
        let free = (16usize * 1024 * 1024).saturating_sub(self.storage);
        if n > free {
            self.failure = Some(format!(
                "Trace storage requested {n} bytes, available {free}"
            ));
            return false;
        }
        self.storage += n;
        true
    }
}
struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        LOG.with(|l| l.replace(None));
    }
}
// Charge restrictions and hooks to their split, and leaf work to the
// requesting node. Ignore owners outside the diagnostic prefix.
pub(super) fn attribute(depth: usize, cost: u64) {
    LOG.with(|c| {
        let mut slot = c.borrow_mut();
        if let Some(log) = slot.as_mut() {
            if let Some(&owner) = log.owners.get(depth) {
                if let Some(n) = log.nodes.get_mut(owner as usize) {
                    n.direct += cost
                }
            }
        }
    })
}
pub(super) fn edge(depth: usize, step: &program::BranchStep) {
    LOG.with(|c| {
        let mut slot = c.borrow_mut();
        if let Some(l) = slot.as_mut() {
            l.owners.truncate(depth);
            if l.compare && l.nodes.len() < l.count as usize {
                l.path.truncate(depth - 1);
                l.path.push(step.label());
            }
        }
    })
}
pub(super) fn begin(node: u64, depth: usize, formula: &Formula, work: &Work, selectors: u64) {
    let emit_enter = LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(l) = slot.as_mut() else {
            return false;
        };
        if l.compare {
            l.owners.push(node);
        }
        l.node = node;
        l.depth = depth;
        if l.compare && node < l.count {
            if !l.admit(1024 + l.path.iter().map(|s| s.len() + 1).sum::<usize>()) {
                return false;
            }
            l.nodes.push(Node {
                path: l.path.join("/"),
                input: formula_fingerprint(formula),
                prior: *work,
                depth,
                before: work.cost().saturating_add(selectors),
                ..Default::default()
            });
            return false;
        }
        !l.compare && matches!(l.filter.as_str(), "search" | "node_enter")
    });
    if emit_enter {
        let vars = formula.num_vars;
        let clauses = formula.num_clauses();
        let units = formula.unit_lits.len();
        let lits = formula.input_lits();
        let bins = (0..clauses)
            .filter(|&i| formula.clause(i).len() == 2)
            .count();
        record_with_data(
            node,
            depth,
            "node_enter",
            0,
            || {
                format!(
                    r#"{{"vars":{vars},"clauses":{clauses},"units":{units},"lits":{lits},"bins":{bins}}}"#
                )
            },
            || format!("vars={vars} clauses={clauses} lits={lits} bins={bins}"),
        );
    }
}
pub(super) fn end(p: &program::Program) {
    LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(l) = slot.as_mut() else { return };
        if !l.compare || l.node >= l.count || !l.admit(4096 + p.memory.slots() * 1024) {
            return;
        }
        let n = l.nodes.last_mut().unwrap();
        let mut after = n.prior;
        after += p.work;
        n.direct = after.cost() - n.prior.cost() + p.selector_cost;
        n.state = format!(
            r#"{{"registers":{},"child":{},"graph_node":{},"graph_cost":{},"history":[{}]}}"#,
            p.memory.json(),
            p.memory.child.json(),
            p.graph_node,
            p.graph_cost,
            p.scc_history
                .0
                .iter()
                .map(|s| format!("[{},{},{},{}]", s.cost, s.removed, s.forced, s.conflicts))
                .collect::<Vec<_>>()
                .join(",")
        );
        n.residual = p
            .terminal
            .map(str::to_owned)
            .unwrap_or_else(|| formula_fingerprint(&p.formula));
        n.branch = if p.stopped {
            "cutoff".into()
        } else if let Some(split) = &p.branch {
            // Preserve ordered split arguments. Literal indices are displayed in DIMACS.
            match split {
                program::SplitKind::Lit(x) => format!("literal {}", lit_to_dimacs(*x)),
                program::SplitKind::Choice(xs) | program::SplitKind::Clause(xs) => {
                    let label = if matches!(split, program::SplitKind::Choice(_)) {
                        "choice"
                    } else {
                        "clause"
                    };
                    format!(
                        "{label} {:?}",
                        xs.iter().copied().map(lit_to_dimacs).collect::<Vec<_>>()
                    )
                }
                _ => format!("{split:?}"),
            }
        } else {
            match p.finish {
                Some(program::Finish::Leaf(_)) => "leaf",
                Some(program::Finish::Native) => "native",
                None => p.terminal.unwrap_or("open"),
            }
            .into()
        };
    })
}
pub(super) struct Native;
impl Drop for Native {
    fn drop(&mut self) {
        LOG.with(|c| {
            if let Some(l) = c.borrow_mut().as_mut() {
                l.native = false
            }
        })
    }
}
pub(super) fn native_scope(on: bool) -> Option<Native> {
    LOG.with(|c| {
        let mut slot = c.borrow_mut();
        let l = slot.as_mut()?;
        l.native = on;
        Some(Native)
    })
}
pub(crate) fn native_position() -> Option<(u64, usize)> {
    LOG.with(|c| {
        c.borrow()
            .as_ref()
            .filter(|l| l.native)
            .map(|l| (l.node, l.depth))
    })
}
pub(crate) fn primitive(
    node: u64,
    depth: usize,
    step: &'static str,
    cost: u64,
    units: usize,
    equivs: usize,
    clauses: usize,
) {
    let compare = LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(l) = slot.as_mut() else { return true };
        if !l.compare {
            return false;
        }
        if step.starts_with("scc") {
            l.scc += 1;
            l.scc_cost += cost;
            l.equivs += equivs as u64;
        }
        if node < l.count && l.admit(8) {
            l.nodes.last_mut().unwrap().steps.push(step)
        }
        true
    });
    if !compare {
        record(node, depth, "primitive", cost, || {
            format!("{step} units={units} equivs={equivs} clauses={clauses}")
        })
    }
}
pub(crate) fn record(
    node: u64,
    depth: usize,
    kind: &str,
    cost: u64,
    detail: impl FnOnce() -> String,
) {
    record_inner(
        node,
        depth,
        kind,
        cost,
        false,
        None::<fn() -> String>,
        detail,
    );
}

pub(crate) fn record_guard(
    node: u64,
    depth: usize,
    kind: &str,
    cost: u64,
    in_loop: bool,
    detail: impl FnOnce() -> String,
) {
    record_inner(
        node,
        depth,
        kind,
        cost,
        in_loop,
        None::<fn() -> String>,
        detail,
    );
}

pub(crate) fn record_with_data(
    node: u64,
    depth: usize,
    kind: &str,
    cost: u64,
    data_json: impl FnOnce() -> String,
    detail: impl FnOnce() -> String,
) {
    record_inner(node, depth, kind, cost, false, Some(data_json), detail);
}

fn record_inner(
    node: u64,
    depth: usize,
    kind: &str,
    cost: u64,
    in_loop: bool,
    data_json: Option<impl FnOnce() -> String>,
    detail: impl FnOnce() -> String,
) {
    LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(l) = slot.as_mut() else { return };
        if l.compare {
            if kind == "outcome" {
                match detail().as_str() {
                    "productive" => l.productive += 1,
                    "conflicts" => l.conflicts += 1,
                    _ => (),
                }
            }
            return;
        }
        if in_loop && !l.loop_guards {
            return;
        }
        if node < l.from || node - l.from >= l.count {
            l.truncated = true;
            return;
        }
        let mut msg = detail();
        let keep = match l.filter.as_str() {
            "scc" => {
                kind == "outcome"
                    || kind == "history"
                    || kind == "primitive" && msg.starts_with("scc")
            }
            "productive" => kind == "outcome" && msg == "productive",
            "guard" => matches!(kind, "guard" | "policy_guard" | "short_circuit" | "branch"),
            "search" => matches!(kind, "node_enter" | "split" | "factor" | "restart" | "after"),
            "all" => kind != "node_enter",
            other => kind == other,
        };
        if !keep {
            return;
        }
        if l.tail == 0 && l.rows.len() >= 4096 {
            l.truncated = true;
            return;
        }
        if l.tail > 0 && l.rows.len() == l.tail {
            if let Some(row)=l.rows.pop_front(){ l.storage-=row.len(); }
            l.truncated = true;
        }
        if msg.len() > 512 {
            let mut i = 512;
            while !msg.is_char_boundary(i) {
                i -= 1
            }
            msg.truncate(i);
            msg.push_str("…");
            l.truncated = true;
        }
        let data_suffix = match data_json {
            Some(make_data) => format!(r#","data":{}"#, make_data()),
            None => String::new(),
        };
        let row=format!(
            r#"{{"node":{node},"depth":{depth},"kind":"{kind}","cost":{cost},"detail":"{}"{data_suffix}}}"#,
            json_escape(&msg)
        );
        if l.admit(row.len()){l.rows.push_back(row)}
    })
}
fn evaluate(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    name: &str,
    limit: Option<u64>,
    log: Log,
) -> Result<(search::Search, Log), String> {
    if !macros.contains_key(name) && !name.contains('(') {
        return Err("Expected a named policy".into());
    }
    LOG.with(|c| c.replace(Some(log)));
    let _reset = Reset;
    let p = program::Program::run(frame, cfg, macros, name, limit)?;
    if p.exploratory {
        return Err("Cannot trace exploratory policies".into());
    }
    let run = search::Search::evaluate(&p, frame, cfg, macros, limit, None, true)?;
    let log = LOG.with(|c| c.take().unwrap());
    if let Some(err) = log.failure {
        return Err(err);
    }
    Ok((run, log))
}
fn count(s: &str) -> Result<u64, String> {
    s.parse()
        .ok()
        .filter(|v| (1..=1024).contains(v))
        .ok_or_else(|| "Expected 1..1024 policy nodes".into())
}
pub(super) fn run(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    args: &str,
    limit: Option<u64>,
) -> Result<String, String> {
    let mut parts = args.split_whitespace().peekable();
    let mut n = None;
    if parts
        .peek()
        .is_some_and(|x| x.bytes().all(|b| b.is_ascii_digit()))
    {
        n = Some(count(parts.next().unwrap())?)
    }
    let name = parts.next().ok_or("Missing policy")?;
    let mut log = Log {
        filter: "all".into(),
        ..Default::default()
    };
    let mut seen = std::collections::BTreeSet::new();
    for opt in parts {
        let (key, v) = opt.split_once('=').ok_or("Expected trace option")?;
        if !seen.insert(key) {
            return Err("Duplicate trace option".into());
        }
        match key {
            "from" => log.from = v.parse().map_err(|_| "Expected zero-based node index")?,
            "count" if n.is_none() => n = Some(count(v)?),
            "tail" => {
                log.tail = v
                    .parse()
                    .ok()
                    .filter(|v| (1..=4096).contains(v))
                    .ok_or("Expected 1..4096 tail events")?
            }
            "guards" if matches!(v, "top" | "all") => {
                log.loop_guards = v == "all";
            }
            "only"
                if matches!(
                    v,
                    "all"
                        | "search"
                        | "node_enter"
                        | "split"
                        | "factor"
                        | "restart"
                        | "scc"
                        | "productive"
                        | "guard"
                        | "primitive"
                        | "history"
                        | "outcome"
                        | "branch"
                        | "init"
                        | "short_circuit"
                        | "register"
                        | "after"
                        | "policy_guard"
                ) =>
            {
                log.filter = v.into()
            }
            _ => return Err(format!("Invalid trace option {opt}")),
        }
    }
    log.count = n.unwrap_or(if log.tail > 0 { u64::MAX } else { 1024 });
    let (run, log) = evaluate(frame, cfg, macros, name, limit, log)?;
    let truncated = log.truncated || run.policy_nodes > log.from.saturating_add(log.count);
    let verdict = run.score.verdict();
    let solver = run.score.cost();
    let selectors = run.selector_cost;
    let total = solver.saturating_add(selectors);
    let nodes = run.policy_nodes;
    let rows = log.rows.into_iter().collect::<Vec<_>>();
    Ok(if cfg.json_mode {
        format!(
            r#"{{"event":"trace_policy","policy":"{}","verdict":"{verdict}","policy_nodes":{nodes},"solver_cost":{solver},"selector_cost":{selectors},"total_cost":{total},"truncated":{truncated},"audit":{},"trace":[{}]}}"#,
            json_escape(name),
            run.audit_json(total),
            rows.join(",")
        )
    } else {
        format!(
            "{name} {verdict} cost={total} policy_nodes={nodes} truncated={truncated}\n{}",
            rows.join("\n")
        )
    })
}

fn quote(s: &str) -> String {
    format!(r#""{}""#, json_escape(s))
}
fn align(a: &Log, b: &Log, mode: &str) -> Vec<(usize, usize)> {
    if mode == "dfs" {
        return (0..a.nodes.len().min(b.nodes.len()))
            .map(|i| (i, i))
            .collect();
    }
    fn key<'a>(n: &'a Node, mode: &str) -> &'a str {
        if mode == "path" {
            &n.path
        } else {
            &n.input
        }
    }
    let mut right = BTreeMap::<&str, VecDeque<usize>>::new();
    for (i, n) in b.nodes.iter().enumerate() {
        right.entry(key(n, mode)).or_default().push_back(i);
    }
    a.nodes
        .iter()
        .enumerate()
        .filter_map(|(i, n)| Some((i, right.get_mut(key(n, mode))?.pop_front()?)))
        .collect()
}
fn first(a: &Log, b: &Log, pairs: &[(usize, usize)], field: &str) -> (Option<usize>, String) {
    for (index, &(i, j)) in pairs.iter().enumerate() {
        let (x, y) = (&a.nodes[i], &b.nodes[j]);
        let (left, right) = match field {
            "normalization" if x.steps != y.steps => {
                let pos = x
                    .steps
                    .iter()
                    .zip(&y.steps)
                    .take_while(|(a, b)| a == b)
                    .count();
                let step =
                    |n: &Node| format!("step {pos} {}", n.steps.get(pos).copied().unwrap_or("end"));
                (step(x), step(y))
            }
            "residual" if x.residual != y.residual => (x.residual.clone(), y.residual.clone()),
            "branch" if x.branch != y.branch || x.depth != y.depth => {
                (x.branch.clone(), y.branch.clone())
            }
            "state" if x.state != y.state => (x.state.clone(), y.state.clone()),
            _ => continue,
        };
        let (left, right) = if field == "state" {
            (left, right)
        } else {
            (quote(&left), quote(&right))
        };
        return (
            Some(index),
            format!(
                r#"{{"node":{i},"left_node":{i},"right_node":{j},"left_depth":{},"right_depth":{},"left":{left},"right":{right}}}"#,
                x.depth, y.depth
            ),
        );
    }
    (None, "null".into())
}
pub(super) fn diff(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    args: &str,
    limit: Option<u64>,
) -> Result<String, String> {
    let mut parts = args.split_whitespace();
    let (Some(a), Some(b)) = (parts.next(), parts.next()) else {
        return Err("Expected diff-policy LEFT RIGHT [count=N]".into());
    };
    let mut n = 1024;
    let mut mode = "dfs";
    let mut seen = BTreeSet::new();
    for opt in parts {
        let (k, v) = opt
            .split_once('=')
            .ok_or("Expected count=N or align=dfs|path|residual")?;
        if !seen.insert(k) {
            return Err("Duplicate diff option".into());
        }
        match k {
            "count" => n = count(v)?,
            "align" if matches!(v, "dfs" | "path" | "residual") => mode = v,
            _ => return Err("Invalid diff option".into()),
        }
    }
    let fly = |name| {
        evaluate(
            frame,
            cfg,
            macros,
            name,
            limit,
            Log {
                compare: true,
                count: n,
                ..Default::default()
            },
        )
    };
    let (ra, la) = fly(a)?;
    let (rb, lb) = fly(b)?;
    let pairs = align(&la, &lb, mode);
    let (i, normal) = first(&la, &lb, &pairs, "normalization");
    let (j, residual) = first(&la, &lb, &pairs, "residual");
    let (k, branch) = first(&la, &lb, &pairs, "branch");
    let (_, state) = first(&la, &lb, &pairs, "state");
    let paired = pairs.len();
    let common = pairs
        .iter()
        .filter(|&&(i, j)| {
            let (x, y) = (&la.nodes[i], &lb.nodes[j]);
            x.input == y.input && x.residual == y.residual && x.branch == y.branch
        })
        .copied()
        .collect::<Vec<_>>();
    let truncated = ra.policy_nodes > n || rb.policy_nodes > n;
    let divergence = [i, j, k].into_iter().flatten().min();
    let same = if k.is_some() {
        "false"
    } else if truncated
        || paired != la.nodes.len()
        || paired != lb.nodes.len()
        || ![ra.score.verdict(), rb.score.verdict()]
            .iter()
            .all(|v| matches!(*v, "SAT" | "UNSAT"))
    {
        "null"
    } else if ra.policy_nodes != rb.policy_nodes {
        "false"
    } else {
        "true"
    };
    let side = |name: &str, r: &search::Search, l: &Log, right: bool| {
        let at = |(x, y): (usize, usize)| if right { y } else { x };
        let shared: u64 = common.iter().map(|p| l.nodes[at(*p)].direct).sum();
        let direct: u64 = l.nodes.iter().map(|n| n.direct).sum();
        let divergent = direct - shared;
        let breakdown = r.breakdown();
        let outside = r
            .score
            .cost()
            .saturating_add(r.selector_cost)
            .saturating_sub(direct);
        let total = r.score.cost().saturating_add(r.selector_cost);
        let (before, after) = divergence.map_or(("null".into(), "null".into()), |idx| {
            let t = l.nodes[at(pairs[idx])].before;
            (t.to_string(), total.saturating_sub(t).to_string())
        });
        format!(
            r#"{{"policy":{},"verdict":"{}","policy_nodes":{},"outside_node_cost":{outside},"common_node_cost":{shared},"other_node_cost":{divergent},{breakdown},"total_cost":{total},"before_cost":{before},"from_divergence_cost":{after},"scc_calls":{},"scc_cost":{},"scc_productive":{},"scc_equivs":{},"scc_conflicts":{},"leaf_calls":{},"leaf_cost":{},"audit":{}}}"#,
            quote(name),
            r.score.verdict(),
            r.policy_nodes,
            l.scc,
            l.scc_cost,
            l.productive,
            l.equivs,
            l.conflicts,
            r.leaf_calls,
            r.score.leaf.work.cost(),
            r.audit_json(total)
        )
    };
    let aops = ra.operations();
    let bops = rb.operations();
    let names: BTreeSet<_> = aops.keys().chain(bops.keys()).collect();
    let deltas = names
        .into_iter()
        .map(|k| {
            format!(
                "{}:{}",
                quote(k),
                bops.get(k).copied().unwrap_or(0) as i128
                    - aops.get(k).copied().unwrap_or(0) as i128
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    let selector_delta = rb.selector_cost as i128 - ra.selector_cost as i128;
    Ok(format!(
        r#"{{"event":"diff_policy","selector_delta":{selector_delta},"operation_deltas":{{{deltas}}},"alignment":"{mode}","first_state":{state},"paired_nodes":{paired},"common_nodes":{},"truncated":{truncated},"same_decisions":{same},"first_normalization":{normal},"first_residual":{residual},"first_branch":{branch},"left":{},"right":{}}}"#,
        common.len(),
        side(a, &ra, &la, false),
        side(b, &rb, &lb, true)
    ))
}

#[derive(Default)]
struct Learning {
    filter: Option<String>,
    arm: String,
    registers: BTreeMap<String, RegisterStats>,
    strategies: BTreeMap<i64, Strategy>,
    owners: Vec<i64>,
    nested: Vec<u64>,
    last: Option<i64>,
    transitions: u64,
}
#[derive(Default)]
struct RegisterStats {
    writes: u64,
    changes: u64,
    min: i64,
    max: i64,
    last: i64,
    hook_cost: u64,
}
#[derive(Default)]
struct Strategy {
    decisions: u64,
    children: u64,
    work: u128,
    direct: u128,
    reward: u128,
}

pub(super) fn decision(mem: &memory::Memory, d: usize) {
    LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(log) = slot.as_mut() else { return };
        let Some(l) = log.learning.as_ref() else {
            return;
        };
        let arm = mem
            .get(&l.arm, &mut Work::default())
            .expect("validated arm");
        if !l.strategies.contains_key(&arm) && !log.admit(256) {
            return;
        }
        let l = log.learning.as_mut().unwrap();
        // A previous sibling can have left undecided descendants.
        l.nested.truncate(d + 1);
        l.owners.truncate(d);
        l.owners.push(arm);
        l.transitions += u64::from(l.last.replace(arm).is_some_and(|old| old != arm));
        l.strategies.entry(arm).or_default().decisions += 1;
    })
}
pub(super) fn returned(depth: usize, c: &memory::Child) {
    LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(log) = slot.as_mut() else { return };
        log.hook_previous = 0;
        log.returning = depth;
        let Some(l) = log.learning.as_mut() else {
            return;
        };
        let Some(&arm) = l.owners.get(depth - 1) else {
            return;
        };
        let s = l.strategies.entry(arm).or_default();
        s.children += 1;
        s.work += c.cost as u128;
        s.reward += c.removed as u128;
        l.nested.resize(depth + 1, 0);
        s.direct += c.cost.saturating_sub(l.nested[depth]) as u128;
        l.nested[depth] = 0;
        l.nested[depth - 1] += c.cost;
    })
}
pub(super) fn hook_start(work: Work) {
    LOG.with(|cell| {
        if let Some(log) = cell.borrow_mut().as_mut() {
            log.hook_previous = work.cost();
        }
    })
}
pub(super) fn write(key: &str, old: i64, v: i64, hook: bool, work: Work) {
    LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(log) = slot.as_mut() else { return };
        let depth = if hook { log.returning } else { log.depth };
        let cost = if hook {
            let now = work.cost();
            let delta = now.saturating_sub(log.hook_previous);
            log.hook_previous = now;
            delta
        } else {
            0
        };
        if log.learning.as_ref().is_some_and(|l|!l.registers.contains_key(key)) && !log.admit(256+key.len()){return}
        if let Some(l) = log.learning.as_mut() {
            let r = l.registers.entry(key.into()).or_default();
            if r.writes == 0 {
                r.min = v;
                r.max = v;
            }
            r.writes += 1;
            r.changes += u64::from(old != v);
            r.min = r.min.min(v);
            r.max = r.max.max(v);
            r.last = v;
            r.hook_cost += cost;
            if l.filter.as_ref().is_none_or(|filter| filter == key) {
                if log.rows.len() == log.tail {
                    log.rows.pop_front();
                    log.truncated = true;
                }
                let row = format!(
                    r#"{{"node":{},"depth":{depth},"register":{},"old":{old},"value":{v},"hook":{hook},"hook_cost":{cost}}}"#,
                    log.node,
                    quote(key)
                );
                log.rows.push_back(row);
            }
        } else if hook && log.filter == "register" {
            let node = log.node;
            drop(slot);
            record(node, depth, "register", cost, || format!("after {key} {old} -> {v}"));
        }
    })
}
pub(super) fn inspect(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    args: &str,
    limit: Option<u64>,
) -> Result<String, String> {
    let mut parts = args.split_whitespace();
    let name = parts.next().ok_or("Missing policy")?;
    let mut l = Learning {
        arm: "path.arm".into(),
        ..Default::default()
    };
    let mut tail = 32;
    for arg in parts {
        let (k, v) = arg.split_once('=').ok_or("Expected learning option")?;
        match k {
            "register" => {
                memory::key(v)?;
                l.filter = Some(v.into())
            }
            "arm" => {
                memory::key(v)?;
                l.arm = v.into()
            }
            "tail" => tail = count(v)? as usize,
            _ => return Err("Expected register, arm or tail".into()),
        }
    }
    let (run, log) = evaluate(
        frame,
        cfg,
        macros,
        name,
        limit,
        Log {
            learning: Some(l),
            tail,
            ..Default::default()
        },
    )?;
    let l = log.learning.unwrap();
    let registers = l
        .registers
        .iter()
        .map(|(k, r)| {
            format!(
                r#"{}:{{"writes":{},"changes":{},"min":{},"max":{},"last":{},"hook_cost":{}}}"#,
                quote(k),
                r.writes,
                r.changes,
                r.min,
                r.max,
                r.last,
                r.hook_cost
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    let strategies = l.strategies.iter().map(|(k,s)| {
        format!(
            r#""{k}":{{"decisions":{},"children":{},"total_cost":{},"direct_cost":{},"mean_reward":{}}}"#,
            s.decisions,s.children,s.work,s.direct,s.reward as f64/s.children.max(1) as f64
        )
    }).collect::<Vec<_>>().join(",");
    let total = run.score.cost() + run.selector_cost;
    let hooks = run.operations().get("after").copied().unwrap_or(0);
    let overhead = hooks.saturating_sub(l.registers.values().map(|r| r.hook_cost).sum::<u64>());
    let rows = log.rows.into_iter().collect::<Vec<_>>().join(",");
    Ok(format!(
        r#"{{"event":"inspect_learning","policy":{},"verdict":"{}","total_cost":{total},"audit":{},"arm":{},"transitions":{},"hook_cost":{hooks},"hook_overhead":{overhead},"hook_overhead_cost":{overhead},"registers":{{{registers}}},"strategies":{{{strategies}}},"truncated":{},"trajectory":[{rows}]}}"#,
        quote(name),
        run.score.verdict(),
        run.audit_json(total),
        quote(&l.arm),
        l.transitions,
        log.truncated
    ))
}

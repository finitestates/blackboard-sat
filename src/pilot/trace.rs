//! Scoped diagnostics for synchronous Pilot DFS. No trace state enters a search
//! checkpoint, a Work counter or a policy decision.
use super::*;
use std::cell::RefCell;

struct Log {
    limit: u64,
    rows: Vec<String>,
    truncated: bool,
}
thread_local! {
    static LOG:RefCell<Option<Log>>=const {RefCell::new(None)};
}
struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        LOG.with(|log| log.replace(None));
    }
}
pub(super) fn record(
    node: u64,
    depth: usize,
    kind: &str,
    ticks: u64,
    detail: impl FnOnce() -> String,
) {
    LOG.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(log) = slot.as_mut() else { return };
        if node >= log.limit || log.rows.len() >= 4096 {
            log.truncated = true;
            return;
        }
        let mut msg = detail();
        if msg.len() > 512 {
            let mut i = 512;
            while !msg.is_char_boundary(i) {
                i -= 1
            }
            msg.truncate(i);
            msg.push_str("…");
            log.truncated = true;
        }
        log.rows.push(format!(
            r#"{{"node":{node},"depth":{depth},"kind":"{kind}","ticks":{ticks},"detail":"{}"}}"#,
            json_escape(&msg)
        ));
    })
}

pub(super) fn run(
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &program::Macros,
    args: &str,
    limit: Option<u64>,
) -> Result<String, String> {
    let mut parts = args.split_whitespace();
    let n = parts
        .next()
        .and_then(|x| x.parse::<u64>().ok())
        .filter(|n| (1..=1024).contains(n))
        .ok_or("Expected trace-policy N NAME (1..1024)")?;
    let name = parts.next().ok_or("Missing policy")?;
    if parts.next().is_some() || (!macros.contains_key(name) && !name.contains('(')) {
        return Err("Expected one named policy".into());
    }
    LOG.with(|log| {
        log.replace(Some(Log {
            limit: n,
            rows: vec![],
            truncated: false,
        }))
    });
    let _reset = Reset;
    let p = program::Program::run(frame, cfg, macros, name, limit)?;
    if p.exploratory {
        return Err("Cannot trace exploratory policies".into());
    }
    let run = search::Search::evaluate(&p, frame, cfg, macros, limit, None, true)?;
    let log = LOG.with(|log| log.take().unwrap());
    let truncated = log.truncated || run.policy_nodes > n;
    let verdict = run.score.verdict();
    let solver = run.score.ticks();
    let selectors = run.selector_ticks;
    let total = solver.saturating_add(selectors);
    let nodes = run.policy_nodes;
    Ok(if cfg.json_mode {
        format!(
            r#"{{"event":"trace_policy","policy":"{}","verdict":"{verdict}","policy_nodes":{nodes},"solver_ticks":{solver},"selector_ticks":{selectors},"total_ticks":{total},"truncated":{truncated},"audit":{},"trace":[{}]}}"#,
            json_escape(name),
            run.audit_json(total),
            log.rows.join(",")
        )
    } else {
        format!(
            "{name} {verdict} ticks={total} policy_nodes={nodes} truncated={truncated}\n{}",
            log.rows.join("\n")
        )
    })
}

//! Persistent policy state. Banks are immutable snapshots, shared across DFS edges.
use super::*;
pub(super) type Bank = Arc<BTreeMap<String, i64>>;
#[derive(Clone, Default)]
pub(super) struct Memory {
    pub path: Bank,
    pub search: Bank,
    pub child: Child,
}
#[derive(Default, Clone)]
pub(super) struct Child {
    pub ticks: u64,
    pub solver_ticks: u64,
    pub selector_ticks: u64,
    pub leaf_ticks: u64,
    pub scc_ticks: u64,
    pub equivs: u64,
    pub splits: u64,
    pub leaf_calls: u64,

    pub removed: u64,
    pub conflict: bool,
    pub nodes: u64,
    pub imbalance: u64,
    pub depth: usize,
}
pub(super) fn feedback(x: &str) -> bool {
    matches!(
        x,
        "last_child_ticks"
            | "last_child_solver_ticks"
            | "last_child_selector_ticks"
            | "last_child_leaf_ticks"
            | "last_child_scc_ticks"
            | "last_child_equivs"
            | "last_child_splits"
            | "last_child_leaf_calls"
            | "last_child_nodes"
            | "last_child_removed"
            | "last_child_conflict"
            | "last_split_imbalance"
            | "last_child_depth"
    )
}
pub(super) fn indexed(scope: &str, index: i64, w: &mut Work) -> Result<String, String> {
    w.word_ops += 3;
    if !(0..16).contains(&index) {
        return Err("Register index outside 0..15".into());
    }
    Ok(format!("{scope}._{index}"))
}
fn target(lhs: &str) -> Result<(&str, Option<&str>), String> {
    if let Some((scope, index)) = lhs.split_once('[') {
        if !matches!(scope, "path" | "search") {
            return Err("Invalid indexed bank".into());
        }
        Ok((
            scope,
            Some(index.strip_suffix(']').ok_or("Expected closing index")?),
        ))
    } else {
        Ok((key(lhs)?.0, None))
    }
}
pub(super) fn key(k: &str) -> Result<(&str, &str), String> {
    let (scope, name) = k
        .split_once('.')
        .ok_or("Expected path.NAME or search.NAME")?;
    if !matches!(scope, "path" | "search")
        || name.len() > 32
        || !(program::control::identifier(name)
            || name
                .strip_prefix('_')
                .and_then(|x| x.parse::<u8>().ok())
                .is_some_and(|i| i < 16 && name == format!("_{i}")))
    {
        return Err(format!("Invalid register {k}"));
    }
    Ok((scope, name))
}
impl Memory {
    pub fn get(&self, k: &str, w: &mut Work) -> Result<i64, String> {
        let (scope, name) = key(k)?;
        let bank = if scope == "path" {
            &self.path
        } else {
            &self.search
        };
        w.word_ops += 2 + k.len() as u64;
        w.bytes_copied += 8;
        Ok(bank.get(name).copied().unwrap_or(0))
    }
    pub fn numeric(&self, k: &str, w: &mut Work) -> Result<Option<f64>, String> {
        self.read(k, w)?
            .map(|v| {
                if v.unsigned_abs() > 1u64 << 53 {
                    return Err("Integer outside exact guard range".into());
                }
                Ok(v as f64)
            })
            .transpose()
    }
    pub fn read(&self, k: &str, w: &mut Work) -> Result<Option<i64>, String> {
        if let Some(name) = k.strip_prefix("get(").and_then(|s| s.strip_suffix(')')) {
            if name.contains(',') {
                return program::control::value(k, &BTreeMap::new(), self, w).map(Some);
            }
            return self.get(name, w).map(Some);
        }
        let c = &self.child;
        let n = match k {
            "last_child_ticks" => c.ticks,
            "last_child_solver_ticks" => c.solver_ticks,
            "last_child_selector_ticks" => c.selector_ticks,
            "last_child_leaf_ticks" => c.leaf_ticks,
            "last_child_scc_ticks" => c.scc_ticks,
            "last_child_equivs" => c.equivs,
            "last_child_splits" => c.splits,
            "last_child_leaf_calls" => c.leaf_calls,

            "last_child_nodes" => c.nodes,
            "last_child_removed" => c.removed,
            "last_child_conflict" => c.conflict as u64,
            "last_split_imbalance" => c.imbalance,
            "last_child_depth" => c.depth as u64,
            _ => return Ok(None),
        };
        w.word_ops += 1;
        w.bytes_copied += 8;
        Ok(Some(
            i64::try_from(n).map_err(|_| "Feedback outside signed integer range")?,
        ))
    }
    pub fn assign(
        &mut self,
        args: &str,
        vars: &BTreeMap<String, i64>,
        w: &mut Work,
        hook: bool,
        metric: &mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
    ) -> Result<String, String> {
        let (lhs, rhs) = args
            .split_once('=')
            .ok_or("Expected set scope.NAME = integer")?;
        let lhs = lhs.trim();
        let slot;
        let lhs = if let (scope, Some(expr)) = target(lhs)? {
            let index = program::control::value_with(expr, vars, self, w, metric)?;
            slot = indexed(scope, index, w)?;
            &slot
        } else {
            lhs
        };
        let (scope, name) = key(lhs)?;
        if hook && scope != "search" {
            return Err("Hooks may only update search registers".into());
        }
        let v = program::control::value_with(rhs, vars, self, w, metric)?;
        let bank = if scope == "path" {
            &mut self.path
        } else {
            &mut self.search
        };
        let old = bank.get(name).copied();
        if old.is_none() && bank.len() >= 16 {
            return Err("Register bank exceeds 16 names".into());
        }
        // Always copy on write, independent of Arc reference counts or checkpoint replay.
        w.word_ops += 3 + lhs.len() as u64 + bank.len() as u64;
        w.bytes_copied += bank.keys().map(|k| k.len() as u64 + 8).sum::<u64>() + 8;
        if old.is_none() {
            w.bytes_copied += name.len() as u64;
        }
        let mut next = (**bank).clone();
        next.insert(name.to_owned(), v);
        *bank = Arc::new(next);
        trace::write(lhs, old.unwrap_or(0), v, hook, *w);
        Ok(format!("{lhs} {} -> {v}", old.unwrap_or(0)))
    }
    pub fn json(&self) -> String {
        fn bank(b: &Bank) -> String {
            format!(
                "{{{}}}",
                b.iter()
                    .map(|(k, v)| format!(r#""{}":{v}"#, json_escape(k)))
                    .collect::<Vec<_>>()
                    .join(",")
            )
        }
        format!(
            r#"{{"path":{},"search":{}}}"#,
            bank(&self.path),
            bank(&self.search)
        )
    }
}
// Hooks are deliberately non-recursive. No general Pilot dispatch occurs here.
pub(super) fn validate_hook(body: &str) -> Result<(), String> {
    if body.len() > 4096 {
        return Err("Hook exceeds 4096 bytes".into());
    }
    let mut n = 0;
    for step in body.split(';').map(str::trim).filter(|s| !s.is_empty()) {
        n += 1;
        if step.matches(" else ").count() > usize::from(step.starts_with("if ")) {
            return Err("Unexpected hook else".into());
        }
        let step = if let Some(cond) = step.strip_prefix("if ") {
            let (test, rest) = cond
                .split_once(" then ")
                .ok_or("Expected hook condition then set")?;
            for clause in test.split(" and ") {
                let (_, a, b) = ["==", "!=", ">=", "<=", ">", "<"]
                    .iter()
                    .find_map(|op| clause.split_once(op).map(|(a, b)| (*op, a, b)))
                    .ok_or("Expected integer comparison in hook")?;
                program::control::validate_expr(a)?;
                program::control::validate_expr(b)?;
            }
            rest
        } else {
            step
        };
        for arm in step.split(" else ") {
            let (lhs, rhs) = arm
                .trim()
                .strip_prefix("set ")
                .and_then(|s| s.split_once('='))
                .ok_or("Hook requires set search.NAME = expression")?;
            let (scope, idx) = target(lhs.trim())?;
            if scope != "search" {
                return Err("Hooks may only update search registers".into());
            }
            if let Some(expr) = idx {
                program::control::validate_expr(expr)?;
            }
            program::control::validate_expr(rhs)?;
        }
    }
    if !(1..=32).contains(&n) {
        return Err("Hooks require 1..32 assignments".into());
    }
    Ok(())
}
pub(super) fn hook(mem: &mut Memory, body: &str, w: &mut Work) -> Result<Vec<String>, String> {
    validate_hook(body)?;
    let vars = BTreeMap::new();
    let mut writes = vec![];
    for step in body.split(';').map(str::trim).filter(|s| !s.is_empty()) {
        trace::hook_start(*w);
        w.word_ops += 1;
        let step = if let Some(cond) = step.strip_prefix("if ") {
            let (test, step) = cond.split_once(" then ").unwrap();
            let (yes, no) = step
                .split_once(" else ")
                .map_or((step, None), |(a, b)| (a, Some(b)));
            let mut take = true;
            for (i, test) in test.split(" and ").enumerate() {
                if i > 0 {
                    w.word_ops += 1;
                }
                let (op, a, b) = ["==", "!=", ">=", "<=", ">", "<"]
                    .iter()
                    .find_map(|op| test.split_once(op).map(|(a, b)| (*op, a, b)))
                    .ok_or("Expected integer comparison in hook")?;
                let a = program::control::value(a, &vars, mem, w)?;
                let b = program::control::value(b, &vars, mem, w)?;
                w.word_ops += 1;
                if !(match op {
                    "==" => a == b,
                    "!=" => a != b,
                    ">=" => a >= b,
                    "<=" => a <= b,
                    ">" => a > b,
                    _ => a < b,
                }) {
                    take = false;
                    break;
                }
            }
            if no.is_some() {
                w.word_ops += 1;
            }
            if take {
                yes
            } else if let Some(no) = no {
                no
            } else {
                continue;
            }
        } else {
            step
        };
        writes.push(mem.assign(&step[4..], &vars, w, true, &mut program::control::unknown)?);
    }
    Ok(writes)
}
impl Child {
    pub fn json(&self) -> String {
        format!(
            r#"{{"depth":{},"ticks":{},"nodes":{},"removed":{},"conflict":{},"imbalance":{},"solver_ticks":{},"selector_ticks":{},"leaf_ticks":{},"scc_ticks":{},"equivs":{},"splits":{},"leaf_calls":{}}}"#,
            self.depth,
            self.ticks,
            self.nodes,
            self.removed,
            self.conflict,
            self.imbalance,
            self.solver_ticks,
            self.selector_ticks,
            self.leaf_ticks,
            self.scc_ticks,
            self.equivs,
            self.splits,
            self.leaf_calls
        )
    }
}

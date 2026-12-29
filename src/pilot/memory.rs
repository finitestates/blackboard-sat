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
            | "last_child_nodes"
            | "last_child_removed"
            | "last_child_conflict"
            | "last_split_imbalance"
            | "last_child_depth"
    )
}
pub(super) fn key(k: &str) -> Result<(&str, &str), String> {
    let (scope, name) = k
        .split_once('.')
        .ok_or("Expected path.NAME or search.NAME")?;
    if !matches!(scope, "path" | "search") || name.len() > 32 || !program::control::identifier(name)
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
            return self.get(name, w).map(Some);
        }
        let c = &self.child;
        let n = match k {
            "last_child_ticks" => c.ticks,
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
    ) -> Result<String, String> {
        let (lhs, rhs) = args
            .split_once('=')
            .ok_or("Expected set scope.NAME = integer")?;
        let lhs = lhs.trim();
        let (scope, name) = key(lhs)?;
        if hook && scope != "search" {
            return Err("Hooks may only update search registers".into());
        }
        let v = program::control::value(rhs, vars, self, w)?;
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
        let step = if let Some(cond) = step.strip_prefix("if ") {
            cond.split_once(" then ")
                .ok_or("Expected hook condition then set")?
                .1
        } else {
            step
        };
        let lhs = step
            .strip_prefix("set ")
            .and_then(|s| s.split_once('='))
            .ok_or("Hook requires set search.NAME = expression")?
            .0;
        if key(lhs.trim())?.0 != "search" {
            return Err("Hooks may only update search registers".into());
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
        w.word_ops += 1;
        let step = if let Some(cond) = step.strip_prefix("if ") {
            let (test, step) = cond.split_once(" then ").unwrap();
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
                continue;
            }
            step
        } else {
            step
        };
        writes.push(mem.assign(&step[4..], &vars, w, true)?);
    }
    Ok(writes)
}
impl Child {
    pub fn json(&self) -> String {
        format!(
            r#"{{"depth":{},"ticks":{},"nodes":{},"removed":{},"conflict":{},"imbalance":{}}}"#,
            self.depth, self.ticks, self.nodes, self.removed, self.conflict, self.imbalance
        )
    }
}

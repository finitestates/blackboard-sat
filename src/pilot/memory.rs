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
    if index < 0 {
        return Err("Register index must be non-negative".into());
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
                .and_then(|x| x.parse::<u64>().ok())
                .is_some_and(|i| name == format!("_{i}")))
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
        if bank.len() > 16 {
            let depth = (usize::BITS - bank.len().leading_zeros()) as u64;
            w.word_ops += depth;
            w.bytes_copied += 8 * depth;
        }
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
        // Always copy on write, independent of Arc reference counts or checkpoint replay.
        // Cost scales linearly with bank size so large register banks are budgeted accurately.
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

#[derive(Clone, Debug)]
enum HookCond {
    Cmp(&'static str, String, String),
    And(Box<HookCond>, Box<HookCond>),
    Or(Box<HookCond>, Box<HookCond>),
}

fn split_top_level<'a>(s: &'a str, sep: char) -> Result<Vec<&'a str>, String> {
    let mut out = Vec::new();
    let mut brace = 0usize;
    let mut start = 0;
    for (i, ch) in s.char_indices() {
        match ch {
            '{' => brace += 1,
            '}' => {
                if brace == 0 {
                    return Err("Unmatched '}' in hook".into());
                }
                brace -= 1;
            }
            c if c == sep && brace == 0 => {
                let piece = s[start..i].trim();
                if !piece.is_empty() {
                    out.push(piece);
                }
                start = i + c.len_utf8();
            }
            _ => {}
        }
    }
    if brace != 0 {
        return Err("Unclosed '{' in hook".into());
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    Ok(out)
}

fn split_hook_else(s: &str) -> Result<(&str, Option<&str>), String> {
    let mut brace = 0usize;
    let bytes = s.as_bytes();
    let mut found = None;
    for i in 0..bytes.len() {
        match bytes[i] {
            b'{' => brace += 1,
            b'}' => {
                if brace == 0 {
                    return Err("Unmatched '}' in hook".into());
                }
                brace -= 1;
            }
            _ if brace == 0 && s[i..].starts_with(" else ") => {
                if found.is_some() {
                    return Err("Unexpected hook else".into());
                }
                found = Some(i);
            }
            _ => {}
        }
    }
    if brace != 0 {
        return Err("Unclosed '{' in hook".into());
    }
    Ok(match found {
        Some(pos) => (s[..pos].trim(), Some(s[pos + 6..].trim())),
        None => (s.trim(), None),
    })
}

fn strip_outer_parens(mut s: &str) -> Result<&str, String> {
    loop {
        s = s.trim();
        if !(s.starts_with('(') && s.ends_with(')')) {
            return Ok(s);
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (i, ch) in s.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    if depth == 0 {
                        return Err("Unmatched ')' in hook condition".into());
                    }
                    depth -= 1;
                    if depth == 0 && i + 1 < s.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if depth != 0 {
            return Err("Unclosed '(' in hook condition".into());
        }
        if wraps_all {
            s = &s[1..s.len() - 1];
        } else {
            return Ok(s);
        }
    }
}

fn find_top_level_kw(s: &str, kw: &str) -> Result<Option<usize>, String> {
    let mut depth = 0usize;
    let mut last = None;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                if depth == 0 {
                    return Err("Unmatched ')' in hook condition".into());
                }
                depth -= 1;
            }
            _ if depth == 0 && s[i..].starts_with(kw) => {
                last = Some(i);
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err("Unclosed '(' in hook condition".into());
    }
    Ok(last)
}

fn parse_hook_cond(raw: &str) -> Result<HookCond, String> {
    let s = strip_outer_parens(raw)?;
    if let Some(pos) = find_top_level_kw(s, " or ")? {
        return Ok(HookCond::Or(
            Box::new(parse_hook_cond(&s[..pos])?),
            Box::new(parse_hook_cond(&s[pos + 4..])?),
        ));
    }
    if let Some(pos) = find_top_level_kw(s, " and ")? {
        return Ok(HookCond::And(
            Box::new(parse_hook_cond(&s[..pos])?),
            Box::new(parse_hook_cond(&s[pos + 5..])?),
        ));
    }
    let (op, a, b) = ["==", "!=", ">=", "<=", ">", "<"]
        .iter()
        .find_map(|op| s.split_once(op).map(|(a, b)| (*op, a, b)))
        .ok_or("Expected integer comparison in hook")?;
    program::control::validate_expr(a)?;
    program::control::validate_expr(b)?;
    Ok(HookCond::Cmp(op, a.trim().to_owned(), b.trim().to_owned()))
}

fn eval_hook_cond(
    cond: &HookCond,
    vars: &BTreeMap<String, i64>,
    mem: &Memory,
    w: &mut Work,
) -> Result<bool, String> {
    match cond {
        HookCond::Cmp(op, a, b) => {
            let a = program::control::value(a, vars, mem, w)?;
            let b = program::control::value(b, vars, mem, w)?;
            w.word_ops += 1;
            Ok(match *op {
                "==" => a == b,
                "!=" => a != b,
                ">=" => a >= b,
                "<=" => a <= b,
                ">" => a > b,
                _ => a < b,
            })
        }
        HookCond::And(lhs, rhs) => {
            if !eval_hook_cond(lhs, vars, mem, w)? {
                return Ok(false);
            }
            w.word_ops += 1;
            eval_hook_cond(rhs, vars, mem, w)
        }
        HookCond::Or(lhs, rhs) => {
            if eval_hook_cond(lhs, vars, mem, w)? {
                return Ok(true);
            }
            w.word_ops += 1;
            eval_hook_cond(rhs, vars, mem, w)
        }
    }
}

fn parse_hook_arm(arm: &str) -> Result<Vec<&str>, String> {
    let arm = arm.trim();
    let inner = if let Some(rest) = arm.strip_prefix('{') {
        rest.strip_suffix('}')
            .ok_or("Unclosed '{' in hook arm")?
            .trim()
    } else {
        arm
    };
    let steps = split_top_level(inner, ';')?;
    if steps.is_empty() {
        return Err("Hook requires set search.NAME = expression".into());
    }
    let mut assigns = Vec::with_capacity(steps.len());
    for s in steps {
        let rest = s
            .strip_prefix("set ")
            .ok_or("Hook requires set search.NAME = expression")?;
        let (lhs, rhs) = rest
            .split_once('=')
            .ok_or("Hook requires set search.NAME = expression")?;
        let (scope, idx) = target(lhs.trim())?;
        if scope != "search" {
            return Err("Hooks may only update search registers".into());
        }
        if let Some(expr) = idx {
            program::control::validate_expr(expr)?;
        }
        program::control::validate_expr(rhs)?;
        assigns.push(rest);
    }
    Ok(assigns)
}

// Hooks are deliberately non-recursive. No general Pilot dispatch occurs here.
pub(super) fn validate_hook(body: &str) -> Result<(), String> {
    if body.len() > 4096 {
        return Err("Hook exceeds 4096 bytes".into());
    }
    let steps = split_top_level(body, ';')?;
    let mut total_assigns = 0usize;
    for step in steps {
        if let Some(cond) = step.strip_prefix("if ") {
            let (test, rest) = cond
                .split_once(" then ")
                .ok_or("Expected hook condition then set")?;
            parse_hook_cond(test)?;
            let (yes, no) = split_hook_else(rest)?;
            total_assigns += parse_hook_arm(yes)?.len();
            if let Some(no) = no {
                total_assigns += parse_hook_arm(no)?.len();
            }
        } else {
            if step.contains(" else ") {
                return Err("Unexpected hook else".into());
            }
            total_assigns += parse_hook_arm(step)?.len();
        }
    }
    if !(1..=64).contains(&total_assigns) {
        return Err("Hooks require 1..64 assignments".into());
    }
    Ok(())
}
pub(super) fn hook(mem: &mut Memory, body: &str, w: &mut Work) -> Result<Vec<String>, String> {
    validate_hook(body)?;
    let vars = BTreeMap::new();
    let mut writes = vec![];
    for step in split_top_level(body, ';')? {
        trace::hook_start(*w);
        w.word_ops += 1;
        let assigns = if let Some(cond) = step.strip_prefix("if ") {
            let (test, rest) = cond.split_once(" then ").unwrap();
            let parsed = parse_hook_cond(test)?;
            let (yes, no) = split_hook_else(rest)?;
            let take = eval_hook_cond(&parsed, &vars, mem, w)?;
            if no.is_some() {
                w.word_ops += 1;
            }
            if take {
                parse_hook_arm(yes)?
            } else if let Some(no) = no {
                parse_hook_arm(no)?
            } else {
                continue;
            }
        } else {
            parse_hook_arm(step)?
        };
        for assign in assigns {
            writes.push(mem.assign(assign, &vars, w, true, &mut program::control::unknown)?);
        }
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

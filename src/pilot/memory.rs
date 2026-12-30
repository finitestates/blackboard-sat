//! Persistent policy state, O(1) metered dense arrays (`scratch` / `table`),
//! decision trails, and structured non-recursive `after` return hooks.
use super::*;

pub(super) type Bank = Arc<BTreeMap<String, i64>>;
pub(super) type Tables = BTreeMap<String, Arc<Vec<i64>>>;
pub(super) type TrailLits = Arc<Vec<i64>>;

pub(super) const MAX_ARRAY_LEN: usize = 1_048_576;
pub(super) const MAX_TABLES: usize = 64;
const MAX_HOOK_OPS: usize = 65_536;

#[derive(Clone, Default)]
pub(super) struct Decision {
    pub kind: u8,
    pub cube: TrailLits,
    pub ids: TrailLits,
}
#[derive(Clone, Debug)]
pub(in crate::pilot) struct IntScopes {
    values: BTreeMap<String, i64>,
    frames: Vec<BTreeMap<String, Option<i64>>>,
}

impl Default for IntScopes {
    fn default() -> Self {
        Self::new()
    }
}

impl IntScopes {
    pub(in crate::pilot) fn new() -> Self {
        Self {
            values: BTreeMap::new(),
            frames: vec![BTreeMap::new()],
        }
    }

    pub(in crate::pilot) fn values(&self) -> &BTreeMap<String, i64> {
        &self.values
    }

    pub(in crate::pilot) fn get(&self, name: &str) -> Option<&i64> {
        self.values.get(name)
    }

    pub(in crate::pilot) fn contains_key(&self, name: &str) -> bool {
        self.values.contains_key(name)
    }

    pub(in crate::pilot) fn is_declared_in_current_scope(&self, name: &str) -> bool {
        self.frames
            .last()
            .is_some_and(|frame| frame.contains_key(name))
    }

    pub(in crate::pilot) fn keys_set(&self) -> BTreeSet<String> {
        self.values.keys().cloned().collect()
    }

    pub(in crate::pilot) fn clear(&mut self) {
        self.values.clear();
        self.frames.clear();
        self.frames.push(BTreeMap::new());
    }

    pub(in crate::pilot) fn push(&mut self) {
        self.frames.push(BTreeMap::new());
    }

    pub(in crate::pilot) fn pop(&mut self) {
        if self.frames.len() > 1 {
            if let Some(frame) = self.frames.pop() {
                for (name, prev) in frame {
                    match prev {
                        Some(old) => {
                            self.values.insert(name, old);
                        }
                        None => {
                            self.values.remove(&name);
                        }
                    }
                }
            }
        }
    }

    pub(in crate::pilot) fn declare(&mut self, name: &str, val: i64) -> Result<(), String> {
        let frame = self.frames.last_mut().expect("root scope exists");
        if frame.contains_key(name) {
            return Err(format!(
                "Integer '{name}' is already declared in this scope; use 'set {name} = ...' to update it"
            ));
        }
        let prev = self.values.insert(name.to_owned(), val);
        frame.insert(name.to_owned(), prev);
        Ok(())
    }

    pub(in crate::pilot) fn assign(&mut self, name: &str, val: i64) -> Result<(), String> {
        if !self.values.contains_key(name) {
            return Err(format!(
                "Unknown local integer '{name}' (declare it first with 'int {name} = ...')"
            ));
        }
        self.values.insert(name.to_owned(), val);
        Ok(())
    }
}

#[derive(Clone, Default)]
pub(super) struct Memory {
    pub path: Bank,
    pub search: Bank,
    pub tables: Tables,
    pub trail: TrailLits,
    pub child: Child,
    pub frames: Vec<Decision>,
}

#[derive(Default, Clone)]
pub(super) struct Child {
    pub work: Work,
    pub decision: Decision,
    pub cost: u64,
    pub solver_cost: u64,
    pub selector_cost: u64,
    pub leaf_cost: u64,
    pub scc_cost: u64,
    pub equivs: u64,
    pub splits: u64,
    pub leaf_calls: u64,
    pub removed: u64,
    pub conflict: bool,
    pub nodes: u64,
    pub imbalance: u64,
    pub depth: usize,
    pub lit: i64,
}

pub(super) fn feedback(x: &str) -> bool {
    matches!(
        x,
        "last_child_cost"
            | "last_child_solver_cost"
            | "last_child_selector_cost"
            | "last_child_leaf_cost"
            | "last_child_scc_cost"
            | "last_child_equivs"
            | "last_child_splits"
            | "last_child_leaf_calls"
            | "last_child_nodes"
            | "last_child_ticks"
            | "last_child_work"
            | "last_child_removed"
            | "last_child_conflict"
            | "last_split_imbalance"
            | "last_child_depth"
            | "last_child_kind"
            | "last_child_cube_len"
            | "last_child_lit"
            | "last_child_var"
            | "path_depth"
    )
}

pub(super) fn indexed(scope: &str, index: i64, w: &mut Work) -> Result<String, String> {
    w.tick(1);
    if index < 0 {
        return Err("Register index must be non-negative".into());
    }
    Ok(format!("{scope}._{index}"))
}

pub(super) fn table_name(name: &str) -> Result<&str, String> {
    if name.is_empty() || name.len() > 32 || !program::control::identifier(name) {
        return Err(format!("Invalid table name '{name}'"));
    }
    Ok(name)
}

pub(super) fn scratch_get(scratch: &[i64], index: i64, w: &mut Work) -> Result<i64, String> {
    if index < 0 || index as usize >= MAX_ARRAY_LEN {
        return Err(format!("scratch index out of range 0..{}", MAX_ARRAY_LEN));
    }
    w.tick(1);
    Ok(scratch.get(index as usize).copied().unwrap_or(0))
}

pub(super) fn scratch_set(
    scratch: &mut Vec<i64>,
    index: i64,
    val: i64,
    w: &mut Work,
) -> Result<String, String> {
    if index < 0 || index as usize >= MAX_ARRAY_LEN {
        return Err(format!("scratch index out of range 0..{}", MAX_ARRAY_LEN));
    }
    let idx = index as usize;
    if idx >= scratch.len() {
        let grow = (idx + 1 - scratch.len()) as u64;
        w.tick(grow);
        scratch.resize(idx + 1, 0);
    }
    w.tick(1);
    let old = scratch[idx];
    scratch[idx] = val;
    Ok(format!("scratch[{idx}] {old} -> {val}"))
}

enum AssignTarget<'a> {
    Named(&'a str),
    IndexedBank(&'a str, &'a str),
    Scratch(&'a str),
    Table(&'a str, &'a str),
}

fn parse_assign_target(lhs: &str) -> Result<AssignTarget<'_>, String> {
    if let Some((prefix, rest)) = lhs.split_once('[') {
        let expr = rest.strip_suffix(']').ok_or("Expected closing index")?;
        if prefix == "scratch" {
            return Ok(AssignTarget::Scratch(expr));
        }
        if let Some(tname) = prefix.strip_prefix("table.") {
            table_name(tname)?;
            return Ok(AssignTarget::Table(tname, expr));
        }
        if matches!(prefix, "path" | "search") {
            return Ok(AssignTarget::IndexedBank(prefix, expr));
        }
        return Err("Invalid indexed bank".into());
    }
    key(lhs)?;
    Ok(AssignTarget::Named(lhs))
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
        w.tick(1);
        Ok(bank.get(name).copied().unwrap_or(0))
    }

    pub fn table_get(&self, name: &str, index: i64, w: &mut Work) -> Result<i64, String> {
        table_name(name)?;
        if index < 0 || index as usize >= MAX_ARRAY_LEN {
            return Err(format!("table index out of range 0..{}", MAX_ARRAY_LEN));
        }
        w.tick(1);
        Ok(self
            .tables
            .get(name)
            .and_then(|v| v.get(index as usize).copied())
            .unwrap_or(0))
    }

    pub fn table_len(&self, name: &str, w: &mut Work) -> Result<i64, String> {
        table_name(name)?;
        w.tick(1);
        Ok(self.tables.get(name).map_or(0, |v| v.len() as i64))
    }

    pub fn decay(
        &mut self,
        name: &str,
        a: i64,
        b: i64,
        start: i64,
        len: i64,
        w: &mut Work,
        hook: bool,
    ) -> Result<(), String> {
        if b == 0 {
            return Err("Zero decay divisor".into());
        }
        for i in start..len {
            if hook && i > 0 {
                trace::hook_start(*w)
            }
            let x = self
                .table_get(name, i, w)?
                .checked_mul(a)
                .and_then(|v| v.checked_div(b))
                .ok_or("Decay overflow")?;
            self.table_set(name, i, x, w, hook)?;
        }
        Ok(())
    }
    pub fn table_set(
        &mut self,
        name: &str,
        index: i64,
        val: i64,
        w: &mut Work,
        hook: bool,
    ) -> Result<String, String> {
        table_name(name)?;
        if index < 0 || index as usize >= MAX_ARRAY_LEN {
            return Err(format!("table index out of range 0..{}", MAX_ARRAY_LEN));
        }
        if !self.tables.contains_key(name) && self.tables.len() >= MAX_TABLES {
            return Err(format!("Exceeded {MAX_TABLES} named tables"));
        }
        let idx = index as usize;
        let arc = self
            .tables
            .entry(name.to_owned())
            .or_insert_with(|| Arc::new(Vec::new()));
        // Arc::make_mut preserves Trail History snapshot isolation while allowing O(1)
        // in-place updates within a node; logical billing is independent of refcounts.
        let vec = Arc::make_mut(arc);
        if idx >= vec.len() {
            let grow = (idx + 1 - vec.len()) as u64;
            w.tick(grow);
            vec.resize(idx + 1, 0);
        }
        w.tick(1);
        let old = vec[idx];
        vec[idx] = val;
        trace::write(&format!("table.{name}"), old, val, hook, *w);
        Ok(format!("table.{name}[{idx}] {old} -> {val}"))
    }

    pub fn trail_lit(&self, index: i64, w: &mut Work) -> Result<i64, String> {
        w.tick(1);
        if index < 0 || index as usize >= self.trail.len() {
            return Err("Trail depth out of range".into());
        }
        Ok(self.trail[index as usize])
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
        if k == "last_child_lit" {
            w.tick(1);
            return Ok(Some(c.lit));
        }
        let n = match k {
            "last_child_kind" => c.decision.kind as u64,
            "last_child_cube_len" => c.decision.literals(&c.lit).len() as u64,
            "last_child_cost" => c.cost,
            "last_child_solver_cost" => c.solver_cost,
            "last_child_selector_cost" => c.selector_cost,
            "last_child_leaf_cost" => c.leaf_cost,
            "last_child_scc_cost" => c.scc_cost,
            "last_child_equivs" => c.equivs,
            "last_child_splits" => c.splits,
            "last_child_leaf_calls" => c.leaf_calls,
            "last_child_nodes" => c.nodes,
            "last_child_ticks" | "last_child_work" => c.work.ticks,
            "last_child_removed" => c.removed,
            "last_child_conflict" => c.conflict as u64,
            "last_split_imbalance" => c.imbalance,
            "last_child_depth" => c.depth as u64,
            "last_child_var" => c.lit.unsigned_abs(),
            "path_depth" => self.trail.len() as u64,
            _ => return Ok(None),
        };
        w.tick(1);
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
        env: &mut program::control::EvalEnv<'_>,
        metric: &mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
    ) -> Result<String, String> {
        let (lhs, rhs) = args
            .split_once('=')
            .ok_or("Expected set scope.NAME = integer")?;
        let lhs = lhs.trim();
        let target = parse_assign_target(lhs)?;
        match target {
            AssignTarget::Scratch(idx_expr) => {
                if hook {
                    return Err("Hooks may only update search or table state".into());
                }
                let index = program::control::value_in(idx_expr, vars, self, env, w, metric)?;
                let v = program::control::value_in(rhs, vars, self, env, w, metric)?;
                let buf = env
                    .scratch
                    .as_deref_mut()
                    .ok_or("scratch array is unavailable here")?;
                scratch_set(buf, index, v, w)
            }
            AssignTarget::Table(tname, idx_expr) => {
                let index = program::control::value_in(idx_expr, vars, self, env, w, metric)?;
                let v = program::control::value_in(rhs, vars, self, env, w, metric)?;
                self.table_set(tname, index, v, w, hook)
            }
            AssignTarget::IndexedBank(scope, idx_expr) => {
                if hook && scope != "search" {
                    return Err("Hooks may only update search registers".into());
                }
                let index = program::control::value_in(idx_expr, vars, self, env, w, metric)?;
                let slot = indexed(scope, index, w)?;
                let v = program::control::value_in(rhs, vars, self, env, w, metric)?;
                self.assign_bank(&slot, v, w, hook)
            }
            AssignTarget::Named(full) => {
                let (scope, _) = key(full)?;
                if hook && scope != "search" {
                    return Err("Hooks may only update search registers".into());
                }
                let v = program::control::value_in(rhs, vars, self, env, w, metric)?;
                self.assign_bank(full, v, w, hook)
            }
        }
    }

    fn assign_bank(
        &mut self,
        lhs: &str,
        v: i64,
        w: &mut Work,
        hook: bool,
    ) -> Result<String, String> {
        let (scope, name) = key(lhs)?;
        let bank = if scope == "path" {
            &mut self.path
        } else {
            &mut self.search
        };
        let old = bank.get(name).copied();
        // A named register is a native scalar, independent of its spelling
        // and the interpreter’s snapshot representation.
        w.tick(1);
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
        if self.tables.is_empty() {
            format!(
                r#"{{"path":{},"search":{}}}"#,
                bank(&self.path),
                bank(&self.search)
            )
        } else {
            let tabs = self
                .tables
                .iter()
                .map(|(k, v)| format!(r#""{}":{{"len":{}}}"#, json_escape(k), v.len()))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                r#"{{"path":{},"search":{},"tables":{{{tabs}}}}}"#,
                bank(&self.path),
                bank(&self.search)
            )
        }
    }
}

#[derive(Clone, Debug)]
enum HookCond {
    Cmp(&'static str, String, String),
    And(Box<HookCond>, Box<HookCond>),
    Or(Box<HookCond>, Box<HookCond>),
}

#[derive(Clone, Debug)]
enum HookStmt {
    Decay(String, String, String),
    Set(String),
    SetLocal {
        name: String,
        expr: String,
    },
    Int {
        name: String,
        expr: String,
    },
    Block(Vec<HookStmt>),
    If {
        cond: HookCond,
        yes: Vec<HookStmt>,
        no: Option<Vec<HookStmt>>,
    },
    For {
        var: String,
        lo: String,
        hi: String,
        body: Vec<HookStmt>,
    },
    Break,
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

fn find_hook_word(s: &str, kw: &str) -> Result<Option<(usize, usize)>, String> {
    let bytes = s.as_bytes();
    let mut brace = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'{' => {
                brace += 1;
                i += 1;
            }
            b'}' => {
                if brace == 0 {
                    return Err("Unmatched '}' in hook".into());
                }
                brace -= 1;
                i += 1;
            }
            b if b.is_ascii_whitespace() => i += 1,
            _ => {
                let start = i;
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && bytes[i] != b'{'
                    && bytes[i] != b'}'
                {
                    i += 1;
                }
                if brace == 0 && &s[start..i] == kw {
                    return Ok(Some((start, i)));
                }
            }
        }
    }
    if brace != 0 {
        return Err("Unclosed '{' in hook".into());
    }
    Ok(None)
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

fn parse_hook_cond(raw: &str, locals: &BTreeSet<String>) -> Result<HookCond, String> {
    let s = strip_outer_parens(raw)?;
    if let Some(pos) = find_top_level_kw(s, " or ")? {
        return Ok(HookCond::Or(
            Box::new(parse_hook_cond(&s[..pos], locals)?),
            Box::new(parse_hook_cond(&s[pos + 4..], locals)?),
        ));
    }
    if let Some(pos) = find_top_level_kw(s, " and ")? {
        return Ok(HookCond::And(
            Box::new(parse_hook_cond(&s[..pos], locals)?),
            Box::new(parse_hook_cond(&s[pos + 5..], locals)?),
        ));
    }
    let (op, a, b) = ["==", "!=", ">=", "<=", ">", "<"]
        .iter()
        .find_map(|op| s.split_once(op).map(|(a, b)| (*op, a, b)))
        .ok_or("Expected integer comparison in hook")?;
    program::control::validate_hook_expr(a, locals)?;
    program::control::validate_hook_expr(b, locals)?;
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
            w.tick(1);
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
            w.tick(1);
            eval_hook_cond(rhs, vars, mem, w)
        }
        HookCond::Or(lhs, rhs) => {
            if eval_hook_cond(lhs, vars, mem, w)? {
                return Ok(true);
            }
            w.tick(1);
            eval_hook_cond(rhs, vars, mem, w)
        }
    }
}

fn strip_hook_outer_braces(s: &str) -> Result<Option<&str>, String> {
    let s = s.trim();
    if !s.starts_with('{') {
        return Ok(None);
    }
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                if depth == 0 {
                    return Err("Unmatched '}' in hook".into());
                }
                depth -= 1;
                if depth == 0 {
                    if i + 1 == s.len() {
                        return Ok(Some(s[1..i].trim()));
                    }
                    return Ok(None);
                }
            }
            _ => {}
        }
    }
    Err("Unclosed '{' in hook arm".into())
}

fn parse_hook_block(
    raw: &str,
    locals: &mut BTreeSet<String>,
    locked: &BTreeSet<String>,
    total_stmts: &mut usize,
    depth: usize,
    in_loop: bool,
) -> Result<Vec<HookStmt>, String> {
    if depth > 12 {
        return Err("Hook nesting exceeds 12 levels".into());
    }
    let s = raw.trim();
    let inner = strip_hook_outer_braces(s)?.unwrap_or(s);
    let steps = split_top_level(inner, ';')?;
    if steps.is_empty() {
        return Err("Hook requires set search.NAME = expression".into());
    }
    let mut scope_locals = BTreeSet::new();
    let mut out = Vec::with_capacity(steps.len());
    for step in steps {
        *total_stmts += 1;
        if *total_stmts > 64 {
            return Err("Hooks require 1..64 statements".into());
        }
        if let Some(block_inner) = strip_hook_outer_braces(step)? {
            let mut block_locals = locals.clone();
            let stmts = parse_hook_block(
                block_inner,
                &mut block_locals,
                locked,
                total_stmts,
                depth + 1,
                in_loop,
            )?;
            out.push(HookStmt::Block(stmts));
        } else if step == "break" {
            if !in_loop {
                return Err("break is only allowed inside a for loop in hook".into());
            }
            out.push(HookStmt::Break);
        } else if step.starts_with("break ") {
            return Err("Expected break with no arguments in hook".into());
        } else if let Some(args) = step.strip_prefix("decay table.") {
            let (name, ratio) = args
                .split_once(char::is_whitespace)
                .ok_or("Expected decay table.NAME A/B")?;
            table_name(name)?;
            let (a, b) = ratio.split_once('/').ok_or("Expected A/B")?;
            program::control::validate_hook_expr(a, locals)?;
            program::control::validate_hook_expr(b, locals)?;
            out.push(HookStmt::Decay(name.into(), a.into(), b.into()));
        } else if let Some(cond) = step.strip_prefix("if ") {
            let (ts, te) =
                find_hook_word(cond, "then")?.ok_or("Expected hook condition then set")?;
            let test = cond[..ts].trim();
            let rest = cond[te..].trim();
            let parsed_cond = parse_hook_cond(test, locals)?;
            let (yes_src, no_src) = split_hook_else(rest)?;
            let mut yes_locals = locals.clone();
            let yes = parse_hook_block(
                yes_src,
                &mut yes_locals,
                locked,
                total_stmts,
                depth + 1,
                in_loop,
            )?;
            let no = match no_src {
                Some(ns) => {
                    let mut no_locals = locals.clone();
                    let arm = parse_hook_block(
                        ns,
                        &mut no_locals,
                        locked,
                        total_stmts,
                        depth + 1,
                        in_loop,
                    )?;
                    Some(arm)
                }
                None => None,
            };
            out.push(HookStmt::If {
                cond: parsed_cond,
                yes,
                no,
            });
        } else if let Some(rest) = step.strip_prefix("for ") {
            let (var, tail) = rest
                .split_once('=')
                .ok_or("Expected for NAME = LOW..HIGH do STEP in hook")?;
            let var = var.trim();
            if !program::control::identifier(var) {
                return Err("Invalid integer name in hook for loop".into());
            }
            if locked.contains(var) {
                return Err(format!("Loop variable '{var}' already bound in hook"));
            }
            let (ds, de) = find_hook_word(tail, "do")?
                .ok_or("Expected for NAME = LOW..HIGH do STEP in hook")?;
            let range = tail[..ds].trim();
            let body_src = tail[de..].trim();
            let (lo, hi) = range.split_once("..").ok_or("Expected LOW..HIGH in hook")?;
            program::control::validate_hook_expr(lo, locals)?;
            program::control::validate_hook_expr(hi, locals)?;
            let mut body_locals = locals.clone();
            body_locals.insert(var.to_owned());
            let mut body_locked = locked.clone();
            body_locked.insert(var.to_owned());
            let body = parse_hook_block(
                body_src,
                &mut body_locals,
                &body_locked,
                total_stmts,
                depth + 1,
                true,
            )?;
            out.push(HookStmt::For {
                var: var.to_owned(),
                lo: lo.trim().to_owned(),
                hi: hi.trim().to_owned(),
                body,
            });
        } else if let Some(rest) = step.strip_prefix("int ") {
            let (name, expr) = rest
                .split_once('=')
                .ok_or("Expected int NAME = expression in hook")?;
            let name = name.trim();
            if !program::control::identifier(name) {
                return Err("Invalid integer name in hook".into());
            }
            if locked.contains(name) {
                return Err(format!(
                    "Cannot overwrite active loop variable '{name}' in hook"
                ));
            }
            if scope_locals.contains(name) {
                return Err(format!(
                    "Integer '{name}' is already declared in this scope; use 'set {name} = ...' to update it"
                ));
            }
            program::control::validate_hook_expr(expr, locals)?;
            scope_locals.insert(name.to_owned());
            locals.insert(name.to_owned());
            out.push(HookStmt::Int {
                name: name.to_owned(),
                expr: expr.trim().to_owned(),
            });
        } else {
            if step.contains(" else ") {
                return Err("Unexpected hook else".into());
            }
            let rest = step
                .strip_prefix("set ")
                .ok_or("Hook requires set search.NAME = expression")?;
            let (lhs, rhs) = rest
                .split_once('=')
                .ok_or("Hook requires set search.NAME = expression")?;
            let lhs = lhs.trim();
            if !lhs.contains('.') && !lhs.contains('[') && program::control::identifier(lhs) {
                if locked.contains(lhs) {
                    return Err(format!(
                        "Cannot overwrite active loop variable '{lhs}' in hook"
                    ));
                }
                if !locals.contains(lhs) {
                    return Err(format!(
                        "Unknown local integer '{lhs}' in hook (declare it first with 'int {lhs} = ...')"
                    ));
                }
                program::control::validate_hook_expr(rhs, locals)?;
                out.push(HookStmt::SetLocal {
                    name: lhs.to_owned(),
                    expr: rhs.trim().to_owned(),
                });
            } else {
                match parse_assign_target(lhs)? {
                    AssignTarget::Named(k) => {
                        if key(k)?.0 != "search" {
                            return Err("Hooks may only update search registers".into());
                        }
                    }
                    AssignTarget::IndexedBank(scope, idx) => {
                        if scope != "search" {
                            return Err("Hooks may only update search registers".into());
                        }
                        program::control::validate_hook_expr(idx, locals)?;
                    }
                    AssignTarget::Table(_, idx) => {
                        program::control::validate_hook_expr(idx, locals)?;
                    }
                    AssignTarget::Scratch(_) => {
                        return Err("Hooks may only update search or table state".into());
                    }
                }
                program::control::validate_hook_expr(rhs, locals)?;
                out.push(HookStmt::Set(rest.to_owned()));
            }
        }
    }
    Ok(out)
}

fn exec_hook_stmts(
    stmts: &[HookStmt],
    mem: &mut Memory,
    vars: &mut IntScopes,
    locked: &mut BTreeSet<String>,
    w: &mut Work,
    writes: &mut Vec<String>,
    ops: &mut usize,
) -> Result<bool, String> {
    let mut env = program::control::EvalEnv::default();
    for stmt in stmts {
        *ops += 1;
        if *ops > MAX_HOOK_OPS {
            return Err(format!("Hook exceeded {MAX_HOOK_OPS} operations"));
        }
        trace::hook_start(*w);
        match stmt {
            HookStmt::Break => {
                w.tick(1);
                return Ok(true);
            }
            HookStmt::Block(body) => {
                vars.push();
                let res = exec_hook_stmts(body, mem, vars, locked, w, writes, ops);
                vars.pop();
                if res? {
                    return Ok(true);
                }
            }
            HookStmt::Decay(name, a, b) => {
                let a = program::control::value(a, vars.values(), mem, w)?;
                let b = program::control::value(b, vars.values(), mem, w)?;
                let len = mem.table_len(name, w)?;
                *ops += len as usize;
                if *ops > MAX_HOOK_OPS {
                    return Err("Hook decay exceeds operation limit".into());
                }
                mem.decay(name, a, b, 0, len, w, true)?;
                writes.push(format!("decay table.{name} {a}/{b}"));
            }
            HookStmt::Set(assign) => {
                writes.push(mem.assign(
                    assign,
                    vars.values(),
                    w,
                    true,
                    &mut env,
                    &mut program::control::unknown,
                )?);
            }
            HookStmt::SetLocal { name, expr } => {
                if locked.contains(name) {
                    return Err(format!(
                        "Cannot overwrite active loop variable '{name}' in hook"
                    ));
                }
                let v = program::control::value(expr, vars.values(), mem, w)?;
                vars.assign(name, v)?;
            }
            HookStmt::Int { name, expr } => {
                if locked.contains(name) {
                    return Err(format!(
                        "Cannot overwrite active loop variable '{name}' in hook"
                    ));
                }
                let v = program::control::value(expr, vars.values(), mem, w)?;
                vars.declare(name, v)?;
            }
            HookStmt::If { cond, yes, no } => {
                let take = eval_hook_cond(cond, vars.values(), mem, w)?;
                if take {
                    vars.push();
                    let res = exec_hook_stmts(yes, mem, vars, locked, w, writes, ops);
                    vars.pop();
                    if res? {
                        return Ok(true);
                    }
                } else if let Some(other) = no {
                    vars.push();
                    let res = exec_hook_stmts(other, mem, vars, locked, w, writes, ops);
                    vars.pop();
                    if res? {
                        return Ok(true);
                    }
                }
            }
            HookStmt::For { var, lo, hi, body } => {
                if locked.contains(var) {
                    return Err(format!("Loop variable '{var}' already bound in hook"));
                }
                let lo = program::control::value(lo, vars.values(), mem, w)?;
                let hi = program::control::value(hi, vars.values(), mem, w)?;
                if hi >= lo {
                    if hi.abs_diff(lo) >= MAX_HOOK_OPS as u64 {
                        return Err(format!("Hook loop exceeds {MAX_HOOK_OPS} iterations"));
                    }
                    locked.insert(var.clone());
                    for i in lo..=hi {
                        w.tick(1); // loop iteration
                        vars.push();
                        let decl_res = vars.declare(var, i);
                        let step_res = match decl_res {
                            Ok(()) => exec_hook_stmts(body, mem, vars, locked, w, writes, ops),
                            Err(e) => Err(e),
                        };
                        vars.pop();
                        match step_res {
                            Ok(true) => break,
                            Ok(false) => {}
                            Err(e) => {
                                locked.remove(var);
                                return Err(e);
                            }
                        }
                    }
                    locked.remove(var);
                }
            }
        }
    }
    Ok(false)
}

// Hooks are deliberately non-recursive. No general Pilot dispatch occurs here.
pub(super) fn validate_hook(body: &str) -> Result<(), String> {
    if body.len() > 8192 {
        return Err("Hook exceeds 8192 bytes".into());
    }
    let mut locals = BTreeSet::new();
    let locked = BTreeSet::new();
    let mut total = 0usize;
    let stmts = parse_hook_block(body, &mut locals, &locked, &mut total, 0, false)?;
    if stmts.is_empty() {
        return Err("Hooks require 1..64 statements".into());
    }
    Ok(())
}

pub(super) fn hook(mem: &mut Memory, body: &str, w: &mut Work) -> Result<Vec<String>, String> {
    if body.len() > 8192 {
        return Err("Hook exceeds 8192 bytes".into());
    }
    let mut locals = BTreeSet::new();
    let locked = BTreeSet::new();
    let mut total = 0usize;
    let stmts = parse_hook_block(body, &mut locals, &locked, &mut total, 0, false)?;
    let mut vars = IntScopes::new();
    let mut locked = BTreeSet::new();
    let mut writes = Vec::new();
    let mut ops = 0usize;
    exec_hook_stmts(
        &stmts,
        mem,
        &mut vars,
        &mut locked,
        w,
        &mut writes,
        &mut ops,
    )?;
    Ok(writes)
}

impl Decision {
    pub fn literals<'a>(&'a self, trail_lit: &'a i64) -> &'a [i64] {
        if self.kind == 1 {
            std::slice::from_ref(trail_lit)
        } else {
            &self.cube
        }
    }
}

impl Child {
    pub fn json(&self) -> String {
        format!(
            r#"{{"work":{},"depth":{},"cost":{},"nodes":{},"removed":{},"conflict":{},"imbalance":{},"solver_cost":{},"selector_cost":{},"leaf_cost":{},"scc_cost":{},"equivs":{},"splits":{},"leaf_calls":{},"lit":{},"kind":{},"cube":{:?}}}"#,
            self.work.to_json_object(),
            self.depth,
            self.cost,
            self.nodes,
            self.removed,
            self.conflict,
            self.imbalance,
            self.solver_cost,
            self.selector_cost,
            self.leaf_cost,
            self.scc_cost,
            self.equivs,
            self.splits,
            self.leaf_calls,
            self.lit,
            self.decision.kind,
            self.decision.literals(&self.lit)
        )
    }
}

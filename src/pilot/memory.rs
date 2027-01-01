//! Persistent policy state, O(1) metered dense arrays (`scratch` / `table`),
//! decision trails, and structured non-recursive `after` return hooks.
use super::*;
mod undo;
use undo::Journal;
pub(super) use undo::MemoryUndo;

pub(super) type Bank = Arc<BTreeMap<String, i64>>;
pub(super) type Tables = BTreeMap<String, Arc<Vec<i64>>>;
pub(super) type TrailLits = Arc<Vec<i64>>;

pub(super) const MAX_ARRAY_LEN: usize = 1_048_576;
pub(super) const MAX_TABLES: usize = 64;

#[derive(Clone, Default)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub(super) struct Decision {
    pub kind: u8,
    pub cube: TrailLits,
    pub ids: TrailLits,
}
#[derive(Clone, Debug)]
pub(in crate::pilot) struct IntScopes {
    pub(super) slots: usize,
    values: BTreeMap<String, i64>,
    declarations: Journal<String, Option<i64>>,
}

impl Default for IntScopes {
    fn default() -> Self {
        Self::new()
    }
}

// Admission follows logical growth even for an exact-size disk restore.
pub(super) fn array_slots(len: usize) -> usize {
    if len == 0 {
        0
    } else {
        len.next_power_of_two().div_ceil(32)
    }
}
impl Memory {
    pub(super) fn slots(&self) -> usize {
        self.path.len()
            + self.search.len()
            + self.tables.len()
            + self
                .tables
                .values()
                .map(|v| array_slots(v.len()))
                .sum::<usize>()
            + self.trail.len().div_ceil(32)
            + self.frames.len()
    }
}

impl IntScopes {
    pub(in crate::pilot) fn new() -> Self {
        let mut declarations = Journal::default();
        declarations.begin(program::ExecMode::Node);
        Self {
            slots: 0,
            values: BTreeMap::new(),
            declarations,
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
        self.declarations.current(name)
    }

    pub(in crate::pilot) fn is_root_declaration(&self, name: &str) -> bool {
        self.declarations.root(name)
    }

    pub(in crate::pilot) fn keys_set(&self) -> BTreeSet<String> {
        self.values.keys().cloned().collect()
    }

    pub(in crate::pilot) fn clear(&mut self) {
        *self = Self::new();
    }

    pub(in crate::pilot) fn push(&mut self) {
        self.declarations.begin(program::ExecMode::Node);
    }

    pub(in crate::pilot) fn pop(&mut self) {
        if self.declarations.nested() {
            self.declarations.unwind(|name, prev| {
                self.slots -= 1 + name.len().div_ceil(128);
                if let Some(old) = prev {
                    *self.values.get_mut(&name).unwrap() = old;
                } else {
                    self.values.remove(&name);
                }
            });
        }
    }

    pub(in crate::pilot) fn declare(&mut self, name: &str, val: i64) -> Result<(), String> {
        if self.is_declared_in_current_scope(name) {
            return Err(format!(
                "Integer '{name}' is already declared in this scope; use 'set {name} = ...' to update it"
            ));
        }
        // Declaration admission already pays for the saved binding. A set
        // targets the declaring frame, even from a probe or a nested block.
        self.declarations
            .record(name.to_owned(), self.values.get(name).copied())?;
        self.slots += 1 + name.len().div_ceil(128);
        self.values.insert(name.to_owned(), val);
        Ok(())
    }

    pub(in crate::pilot) fn assign(&mut self, name: &str, val: i64) -> Result<(), String> {
        let slot = self.values.get_mut(name).ok_or_else(|| {
            format!("Unknown local integer '{name}' (declare it first with 'int {name} = ...')")
        })?;
        *slot = val;
        Ok(())
    }
}

#[derive(Clone, Default)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub(super) struct Memory {
    pub path: Bank,
    pub search: Bank,
    pub tables: Tables,
    pub trail: TrailLits,
    pub child: Child,
    pub frames: Vec<Decision>,
}

#[derive(Default, Clone)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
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
        scratch
            .try_reserve_exact((idx + 1).next_power_of_two() - scratch.len())
            .map_err(|_| "Scratch allocation failed")?;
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
        (a, b): (i64, i64),
        indices: std::ops::Range<i64>,
        w: &mut Work,
        undo: &mut MemoryUndo,
        budget: (usize, usize),
    ) -> Result<(), String> {
        let hook = undo.hook();
        let initial = undo.len();
        if b == 0 {
            return Err("Zero decay divisor".into());
        }
        for i in indices {
            if hook && i > 0 {
                trace::hook_start(*w)
            }
            let x = self
                .table_get(name, i, w)?
                .checked_mul(a)
                .and_then(|v| v.checked_div(b))
                .ok_or("Decay overflow")?;
            let held = budget.0 + (undo.len() - initial);
            self.table_set(name, i, x, w, undo, (held, budget.1))?;
        }
        Ok(())
    }
    pub fn table_set(
        &mut self,
        name: &str,
        index: i64,
        val: i64,
        w: &mut Work,
        undo: &mut MemoryUndo,
        budget: (usize, usize),
    ) -> Result<String, String> {
        table_name(name)?;
        if index < 0 || index as usize >= MAX_ARRAY_LEN {
            return Err(format!("table index out of range 0..{}", MAX_ARRAY_LEN));
        }
        if !self.tables.contains_key(name) && self.tables.len() >= MAX_TABLES {
            return Err(format!("Exceeded {MAX_TABLES} named tables"));
        }
        let idx = index as usize;
        undo.cell(self, name, idx, budget.0, budget.1)?;
        let arc = self
            .tables
            .entry(name.to_owned())
            .or_insert_with(|| Arc::new(Vec::new()));
        // Arc::make_mut preserves Trail History snapshot isolation while allowing O(1)
        // in-place updates within a node; logical billing is independent of refcounts.
        if Arc::get_mut(arc).is_none() {
            let mut copy = Vec::new();
            copy.try_reserve_exact(arc.len().max(idx + 1))
                .map_err(|_| "Table copy allocation failed")?;
            copy.extend_from_slice(arc);
            *arc = Arc::new(copy);
        }
        let vec = Arc::get_mut(arc).unwrap();
        if idx >= vec.len() {
            let grow = (idx + 1 - vec.len()) as u64;
            w.tick(grow);
            vec.try_reserve_exact((idx + 1).next_power_of_two() - vec.len())
                .map_err(|_| "Table allocation failed")?;
            vec.resize(idx + 1, 0);
        }
        w.tick(1);
        let old = vec[idx];
        vec[idx] = val;
        trace::write(&format!("table.{name}"), old, val, undo.hook(), *w);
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

    fn charge_growth(
        env: &mut program::control::EvalEnv<'_>,
        index: i64,
        len: usize,
    ) -> Result<usize, String> {
        if index < 0 || index as u64 >= MAX_ARRAY_LEN as u64 {
            return Ok(0);
        }
        let growth = (index as usize + 1).saturating_sub(len);
        if let Some(bulk) = env.bulk.as_deref_mut() {
            if growth > bulk.fuel {
                bulk.interrupted = true;
                return Err("Array growth exceeded compute fuel".into());
            }
            let extra = array_slots(index as usize + 1).saturating_sub(array_slots(len));
            reserve_slots(bulk.held + extra, bulk.slots)?;
            bulk.fuel -= growth;
            return Ok(extra);
        }
        Ok(0)
    }

    pub fn assign(
        &mut self,
        macros: &program::Macros,
        lhs: &str,
        rhs: &program::control::ExprAst,
        vars: &BTreeMap<String, i64>,
        w: &mut Work,
        undo: &mut MemoryUndo,
        env: &mut program::control::EvalEnv<'_>,
        metric: &mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
    ) -> Result<String, String> {
        let hook = undo.hook();
        let target = parse_assign_target(lhs)?;
        match target {
            AssignTarget::Scratch(idx_expr) => {
                let index = program::control::eval_expr(
                    macros.expression(idx_expr)?.as_ref(),
                    vars,
                    self,
                    env,
                    w,
                    metric,
                )?;
                let v = program::control::eval_expr(rhs, vars, self, env, w, metric)?;
                let buf = env
                    .scratch
                    .as_deref_mut()
                    .ok_or("scratch array is unavailable here")?;
                let len = buf.len();
                // Release the scratch borrow before charging its growth.
                let _ = buf;
                Self::charge_growth(env, index, len)?;
                let buf = env
                    .scratch
                    .as_deref_mut()
                    .ok_or("scratch array is unavailable here")?;
                scratch_set(buf, index, v, w)
            }
            AssignTarget::Table(tname, idx_expr) => {
                let index = program::control::eval_expr(
                    macros.expression(idx_expr)?.as_ref(),
                    vars,
                    self,
                    env,
                    w,
                    metric,
                )?;
                let v = program::control::eval_expr(rhs, vars, self, env, w, metric)?;
                if !self.tables.contains_key(tname) {
                    if let Some(b) = env.bulk.as_deref_mut() {
                        reserve_slots(b.held + 1, b.slots)?;
                        b.held += 1;
                    }
                }
                let len = self.tables.get(tname).map_or(0, |v| v.len());
                let extra = Self::charge_growth(env, index, len)?;
                let budget = env
                    .bulk
                    .as_ref()
                    .map_or((0, usize::MAX), |b| (b.held + extra, b.slots));
                self.table_set(tname, index, v, w, undo, budget)
            }
            AssignTarget::IndexedBank(scope, idx_expr) => {
                if hook && scope != "search" {
                    return Err("Hooks may only update search registers".into());
                }
                let index = program::control::eval_expr(
                    macros.expression(idx_expr)?.as_ref(),
                    vars,
                    self,
                    env,
                    w,
                    metric,
                )?;
                let slot = indexed(scope, index, w)?;
                let v = program::control::eval_expr(rhs, vars, self, env, w, metric)?;
                self.assign_bank(&slot, v, w, undo, env)
            }
            AssignTarget::Named(full) => {
                let (scope, _) = key(full)?;
                if hook && scope != "search" {
                    return Err("Hooks may only update search registers".into());
                }
                let v = program::control::eval_expr(rhs, vars, self, env, w, metric)?;
                self.assign_bank(full, v, w, undo, env)
            }
        }
    }

    fn assign_bank(
        &mut self,
        lhs: &str,
        v: i64,
        w: &mut Work,
        undo: &mut MemoryUndo,
        env: &program::control::EvalEnv<'_>,
    ) -> Result<String, String> {
        let (scope, name) = key(lhs)?;
        let bank = if scope == "path" {
            &mut self.path
        } else {
            &mut self.search
        };
        let old = bank.get(name).copied();
        if old.is_none() {
            if let Some(b) = env.bulk.as_ref() {
                reserve_slots(b.held + 1, b.slots)?;
            }
        }
        let (held, limit) = env
            .bulk
            .as_ref()
            .map_or((0, usize::MAX), |b| (b.held, b.slots));
        undo.register(lhs, old, held + usize::from(old.is_none()), limit)?;
        // A named register is a native scalar, independent of its spelling
        // and the interpreter’s snapshot representation.
        w.tick(1);
        Arc::make_mut(bank).insert(name.to_owned(), v);
        trace::write(lhs, old.unwrap_or(0), v, undo.hook(), *w);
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

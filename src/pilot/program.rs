//! Session-local Pilot programs. Expansion and evaluation use the same scratch frame.
use super::*;
use crate::pilot_ops::RupStatus;
mod ast;
pub(super) mod control;
mod dispatch;
mod extra;
mod flow;
pub(super) mod reversible;
use dispatch::{Items, Pending, PendingStack};

mod hook;
pub(super) use hook::run_hook;
mod normal;
pub(super) mod poly;
pub(super) use normal::compare;

mod definitions;
pub(super) use definitions::{FnDefs, Macros};

// Each evaluator borrows only the residual budget after suspended stacks
// and other live data. Capacity accounting still charges unused allocations.
struct StackTokens {
    initial_budget: usize,
    stack_tokens_free: usize,
}

impl StackTokens {
    fn new(initial_budget: usize) -> Self {
        Self {
            initial_budget,
            stack_tokens_free: initial_budget,
        }
    }

    fn take(&mut self, count: usize) -> Result<(), String> {
        let Some(free) = self.stack_tokens_free.checked_sub(count) else {
            return Err(format!(
                "Interpreter storage requested {} slots, available {}",
                self.initial_budget - self.stack_tokens_free + count,
                self.initial_budget
            ));
        };
        self.stack_tokens_free = free;
        Ok(())
    }

    fn give(&mut self, count: usize) {
        self.stack_tokens_free += count;
        debug_assert!(self.stack_tokens_free <= self.initial_budget);
    }

    fn check(&self, occupied: usize) {
        debug_assert_eq!(occupied + self.stack_tokens_free, self.initial_budget);
    }
}

#[test]
fn stack_admission_is_atomic() {
    let mut tokens = StackTokens::new(3);
    tokens.take(2).unwrap();
    assert!(tokens.take(2).is_err());
    assert_eq!(tokens.stack_tokens_free, 1);
    tokens.take(1).unwrap();
    tokens.check(3);
    tokens.give(3);
    tokens.check(0);
}

#[derive(Clone, Debug)]
pub(super) enum SplitKind {
    Lit(Lit),
    Eq(usize, usize),
    Xor(Vec<usize>),
    Clause(Vec<Lit>),
    Choice(Vec<Lit>),
    Cubes(Vec<Vec<Lit>>),
    Ms(Arc<Vec<Lit>>),
    Factor(extra::Parts, bool),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum BranchStep {
    Lit(Lit),
    Eq { v1: usize, v2: usize, neg: bool },
    Xor { vars: Vec<usize>, odd: bool },
    Clause { lits: Vec<Lit>, add_clause: bool },
    Cube(Vec<Lit>),
    Prefix(Arc<Vec<Lit>>, usize),
    Component { index: usize, total: usize },
}

impl Default for BranchStep {
    fn default() -> Self {
        Self::Lit(0)
    }
}

impl SplitKind {
    pub(super) fn width(&self) -> usize {
        match self {
            Self::Choice(v) => v.len(),
            Self::Ms(v) => v.len(),
            Self::Cubes(v) => v.len(),
            Self::Factor(v, _) => v.len(),
            _ => 2,
        }
    }
    pub(super) fn component(&self, step: &BranchStep) -> Option<Arc<Formula>> {
        match (self, step) {
            (Self::Factor(parts, _), BranchStep::Component { index, .. }) => {
                Some(parts[*index].0.clone())
            }
            _ => None,
        }
    }
    pub(super) fn children(&self) -> Vec<BranchStep> {
        match self {
            Self::Choice(g) => return g.iter().copied().map(BranchStep::Lit).collect(),
            Self::Ms(clause) => {
                return (0..clause.len())
                    .map(|i| BranchStep::Prefix(clause.clone(), i))
                    .collect()
            }
            Self::Cubes(cs) => return cs.iter().cloned().map(BranchStep::Cube).collect(),
            Self::Factor(comps, _) => {
                let total = comps.len();
                return (0..total)
                    .map(|index| BranchStep::Component { index, total })
                    .collect();
            }
            Self::Lit(l) => [BranchStep::Lit(*l), BranchStep::Lit(lit_neg(*l))],
            Self::Eq(v1, v2) => [
                BranchStep::Eq {
                    v1: *v1,
                    v2: *v2,
                    neg: false,
                },
                BranchStep::Eq {
                    v1: *v1,
                    v2: *v2,
                    neg: true,
                },
            ],
            Self::Xor(vars) => [
                BranchStep::Xor {
                    vars: vars.clone(),
                    odd: false,
                },
                BranchStep::Xor {
                    vars: vars.clone(),
                    odd: true,
                },
            ],
            Self::Clause(lits) => [
                BranchStep::Clause {
                    lits: lits.clone(),
                    add_clause: true,
                },
                BranchStep::Clause {
                    lits: lits.clone(),
                    add_clause: false,
                },
            ],
        }
        .into()
    }
}

impl BranchStep {
    fn prefix(xs: &[Lit], i: usize) -> Vec<Lit> {
        xs[..i]
            .iter()
            .copied()
            .map(lit_neg)
            .chain(std::iter::once(xs[i]))
            .collect()
    }
    pub(super) fn decision(&self) -> memory::Decision {
        use BranchStep::*;
        let (kind, cube) = match self {
            Lit(_) => (1, vec![]), // The trail already stores the literal.
            Cube(xs) => (2, xs.clone()),
            Prefix(xs, i) => (2, Self::prefix(xs, *i)),
            Component { .. } => (3, vec![]),
            Eq { .. } => (4, vec![]),
            Xor { .. } => (5, vec![]),
            Clause {
                lits,
                add_clause: false,
            } => (6, lits.iter().copied().map(lit_neg).collect()),
            Clause { .. } => (6, vec![]),
        };
        memory::Decision {
            kind,
            cube: Arc::new(cube.into_iter().map(|l| lit_to_dimacs(l) as i64).collect()),
            ..Default::default()
        }
    }
    pub(super) fn label(&self) -> String {
        match self {
            Self::Lit(l) => format!("[{:+}]", lit_to_dimacs(*l)),
            Self::Eq { v1, v2, neg } => {
                if *neg {
                    format!("eq({v1}!={v2})")
                } else {
                    format!("eq({v1}=={v2})")
                }
            }
            Self::Xor { vars, odd } => {
                let p = u8::from(*odd);
                if vars.len() == 3 {
                    format!("xor3({}^{}^{}=={p})", vars[0], vars[1], vars[2])
                } else {
                    let vstr = vars
                        .iter()
                        .map(|v| v.to_string())
                        .collect::<Vec<_>>()
                        .join("^");
                    format!("xor({vstr}=={p})")
                }
            }
            Self::Clause { lits, add_clause } => {
                if *add_clause {
                    format!("clause{}", format_cube(lits))
                } else {
                    let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                    format!("clause_neg{}", format_cube(&neg))
                }
            }
            Self::Prefix(xs, i) => format!("cube{}", format_cube(&Self::prefix(xs, *i))),
            Self::Cube(lits) => format!("cube{}", format_cube(lits)),
            Self::Component { index, total } => format!("comp({}/{})", index + 1, total),
        }
    }

    pub(super) fn apply(&self, parent: &Formula) -> Result<Option<Formula>, String> {
        match self {
            Self::Lit(l) => Ok(restrict_formula_lits(parent, &[*l])),
            Self::Eq { v1, v2, neg } => Ok(substitute_equiv(parent, *v1, *v2, *neg)),
            Self::Xor { vars, odd } => {
                if vars.len() == 3 {
                    Ok(add_xor3_parity(parent, vars[0], vars[1], vars[2], *odd))
                } else {
                    add_xor_parity(parent, vars, *odd).map(|opt| opt.map(|(f, _, _)| f))
                }
            }
            Self::Clause { lits, add_clause } => {
                if *add_clause {
                    Ok(add_clause_to_formula(parent, lits))
                } else {
                    let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                    Ok(restrict_formula_lits(parent, &neg))
                }
            }
            Self::Prefix(xs, i) => Ok(restrict_formula_lits(parent, &Self::prefix(xs, *i))),
            Self::Cube(lits) => Ok(restrict_formula_lits(parent, lits)),
            Self::Component { .. } => Err("Missing cached component".into()),
        }
    }

    pub(super) fn lift(&self, model: &mut [u8]) {
        match self {
            Self::Lit(l) => {
                model[lit_var(*l)] = u8::from(!lit_is_neg(*l));
            }
            Self::Eq { v1, v2, neg } => {
                model[*v2] = if *neg { 1 - model[*v1] } else { model[*v1] };
            }
            Self::Xor { .. } | Self::Component { .. } => {}
            Self::Clause { lits, add_clause } => {
                if !*add_clause {
                    for &l in lits {
                        model[lit_var(l)] = u8::from(lit_is_neg(l));
                    }
                }
            }
            Self::Prefix(xs, i) => {
                for (j, &l) in xs[..=*i].iter().enumerate() {
                    model[lit_var(l)] = u8::from(lit_is_neg(l) ^ (j == *i));
                }
            }
            Self::Cube(lits) => {
                for &l in lits {
                    model[lit_var(l)] = u8::from(!lit_is_neg(l));
                }
            }
        }
    }

    pub(super) fn decision_lit(&self) -> i64 {
        match self {
            Self::Lit(l) => lit_to_dimacs(*l) as i64,
            Self::Prefix(xs, i) => {
                lit_to_dimacs(if *i == 0 { xs[0] } else { lit_neg(xs[0]) }) as i64
            }
            Self::Cube(lits) => lits.first().map_or(0, |&l| lit_to_dimacs(l) as i64),
            _ => 0,
        }
    }
}

fn strip_outer_macro_braces(s: &str) -> &str {
    let s = s.trim();
    if !(s.starts_with('{') && s.ends_with('}')) {
        return s;
    }
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    if idx + ch.len_utf8() == s.len() {
                        return s[1..s.len() - 1].trim();
                    }
                    return s;
                }
            }
            _ => {}
        }
    }
    s
}

pub(super) fn define(macros: &mut Macros, text: &str) -> Result<String, String> {
    let (name, body) = text.split_once('=').ok_or("Expected macro NAME = STEPS")?;
    let signature = name.trim();
    let (name, fields) = params::signature(signature)?;
    params::validate(&fields)?;
    let body = strip_outer_macro_braces(body.trim());
    if !name.starts_with(|c: char| c.is_ascii_alphabetic())
        || !name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        || matches!(
            name,
            "repeat"
                | "int"
                | "for"
                | "clear"
                | "normalize"
                | "compact"
                | "scc"
                | "fixpoint"
                | "sym-chain"
                | "if"
                | "else"
                | "then"
                | "has"
                | "and"
                | "or"
                | "not"
                | "while"
                | "do"
                | "noop"
                | "break"
                | "continue"
                | "return"
                | "loop"
                | "is_node"
                | "is_probe"
                | "is_hook"
                | "table"
                | "tables"
                | "eval-var"
                | "pass"
                | "fl-local"
                | "measure-cone"
                | "measure-cut"
                | "choicesplit"
                | "portfolio"
                | "split"
                | "eqsplit"
                | "xorsplit"
                | "clausesplit"
                | "cubesplit"
                | "factor"
                | "solve-leaf"
                | "solve-2sat"
                | "solve-horn"
                | "solve"
                | "probe"
                | "candidate-init"
                | "candidate-verify"
                | "candidate-flip"
                | "decay"
                | "try-model"
                | "restart"
                | "set"
                | "get"
                | "after"
                | "recurse"
                | "let"
                | "try"
                | "active"
        )
        || body
            .trim_matches(|c: char| c == ';' || c.is_whitespace())
            .is_empty()
    {
        return Err("Expected a non-reserved macro name and a nonempty body".into());
    }
    macros.admit_definition(signature.len() + body.len())?;
    macros
        .definitions
        .retain(|k, _| k.split('(').next() != Some(name));
    macros.definitions.insert(signature.into(), body.into());
    Ok(format!("{signature} = {body}"))
}

#[derive(Clone)]
pub(in crate::pilot) struct Binding {
    value: Option<SelectorValue>,
    eo: bool,
    formula_gen: u64,
}
impl Binding {
    fn slots(&self, name: &str) -> usize {
        1 + name.len().div_ceil(128) + (self.bytes() as usize).div_ceil(256)
    }
    fn bytes(&self) -> u64 {
        match &self.value {
            None => 0,
            Some(SelectorValue::ErPair { .. }) => 32,
            Some(SelectorValue::Lits(xs)) => 8 * xs.len() as u64,
            Some(_) => 0,
        }
    }
}

// Charge target scratch and every attempted membership comparison, even
// if the final target is absent. Shared by active and bound choicesplit.
fn live(f: &Formula, targets: &[i64], w: &mut Work) -> bool {
    let mut seen = vec![false; targets.len()];
    let mut left = targets.len();
    let mut visited = 0u64;
    for &lit in f.unit_lits.iter().chain(&f.lit_slab) {
        visited += 1;
        let v = lit_var(lit) as u64;
        for (i, t) in targets.iter().enumerate() {
            if seen[i] {
                continue;
            }
            if t.unsigned_abs() == v {
                seen[i] = true;
                left -= 1;
                if left == 0 {
                    w.tick(1 + visited);
                    return true;
                }
            }
        }
    }
    w.tick(1 + visited);
    false
}

/// Verify that a clause containing the exact literal set `target` is still
/// present in `f`, metering every inspected header and literal deterministically.
fn clause_present(f: &Formula, target: &[Lit], w: &mut Work) -> bool {
    let mut want = target.to_vec();
    want.sort_unstable();
    let k = want.len();
    w.tick(1 + k as u64);
    let mut buf = Vec::with_capacity(k);
    let mut scanned = 0u64;
    for id in 0..f.num_clauses() {
        scanned += 1;
        let cl = f.clause(id);
        if cl.len() != k {
            continue;
        }
        buf.clear();
        buf.extend_from_slice(cl);
        buf.sort_unstable();
        scanned += k as u64;
        if buf == want {
            w.tick(scanned);
            return true;
        }
    }
    w.tick(scanned);
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ExecMode {
    Node,
    Probe,
    Hook,
}

#[derive(Clone)]
pub(super) struct Program {
    extra: extra::Extra,
    pub memory: memory::Memory,
    memory_undo: memory::MemoryUndo,
    pub after: Option<Arc<str>>,
    pub limits: FlightLimits,
    pub solver_limit: Option<u64>,
    pub graph_node: u64,
    pub graph_cost: u64,
    pub scc_history: adaptive::Window,
    pub probes: adaptive::Window,
    pub undo: crate::reduce::UndoStack,
    pub model: Option<Vec<u8>>,
    pub selector_cost: u64,
    pub removed: usize,
    pub formula: Formula,
    pub work: Work,
    pub steps: Vec<String>,
    pub expanded: Vec<String>,
    pub terminal: Option<&'static str>,
    pub branch: Option<SplitKind>,
    pub recurse: Option<String>,
    pub finish: Option<Finish>,
    pub restart: bool,
    pub source: String,
    pub selectors: std::time::Duration,
    pub stopped: bool,
    pub stop_reason: Option<&'static str>,
    pub exploratory: bool,
    suspended: usize,
    profile_slots: usize,
    output_slots: usize,
    pub(super) undo_slots: usize,
    binding_slots: usize,
    hook_limit: usize,
    fuel: usize,
    compute_fuel: usize,
    bulk: control::Bulk,
    convergence_depth: usize,
    pub selector_cache: SelectorCache,
    pub owner: String,
    last_error_owner: Option<String>,
    pub metrics: BTreeMap<String, f64>,
    bindings: BTreeMap<String, Binding>,
    formula_gen: u64,
    integers: memory::IntScopes,
    pub(super) scratch: Vec<i64>,
    pub(super) occ_cache: Option<poly::OccCache>,
    pub(super) mode: ExecMode,
    hook_captures: BTreeSet<String>,
    hook_writes: Vec<String>,
    probe_loop_depth: usize,
    flow: Option<ControlExit>,
    loop_depth: usize,
    macro_depth: usize,
    call_stack: Vec<String>,
    probe_macro_depth: usize,
    ranges: BTreeSet<String>,
    pub(super) loop_vars: BTreeSet<String>,
    validated: BTreeMap<String, bool>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ControlExit {
    Break,
    Continue,
    Return,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Finish {
    Leaf(usize),
    Native,
}

struct Context<'a> {
    prior: History,
    frame: &'a PilotFrame,
    config: &'a PilotConfig,
    macros: &'a Macros,

    limit: Option<u64>,
}

impl Context<'_> {
    fn macro_ast(&self, name: &str) -> Result<Option<ast::Code>, String> {
        let Some(body) = self.macros.get(name) else {
            return Ok(None);
        };
        let parsed = self
            .macros
            .compile(name, body, &BTreeSet::new())
            .map_err(|e| format!("in macro '{name}': {e}"))?;
        Ok(Some(parsed))
    }
}

struct NodeFlow<'a, 'b> {
    program: &'a mut Program,
    ctx: &'a Context<'b>,
    spent: Work,
    code: &'a ast::Code,
    stack: &'a mut PendingStack,
}

impl flow::FlowRunner for NodeFlow<'_, '_> {
    type Error = StepError;
    fn declare(&mut self, name: &str, expr: &control::ExprAst) -> Result<(), StepError> {
        self.program.exec_int(self.ctx, name, expr)
    }
    fn assign(&mut self, args: &str, rhs: &control::ExprAst) -> Result<(), StepError> {
        self.program.assign_statement(self.ctx, args, rhs)
    }
    fn clear(&mut self) -> Result<(), StepError> {
        self.program.scratch = Vec::new();
        self.program.control_bill(self.ctx, "clear", 1);
        Ok(())
    }
    fn attempt(&mut self, primary: usize, fallback: usize) -> Result<(), StepError> {
        if !self.program.in_hook() {
            self.stack
                .push(Pending::Catch(self.code.clone(), fallback))?
        }
        self.scope(primary)
    }
    fn scope(&mut self, body: usize) -> Result<(), StepError> {
        self.program
            .schedule_scope(self.stack, self.code.clone(), body)?;
        Ok(())
    }
    fn test(&mut self, cond: &ast::IfCond) -> Result<bool, StepError> {
        let compiled;
        let c = match cond {
            ast::IfCond::Compiled(c) => c,
            ast::IfCond::Interpolated(src) => {
                let src = self.program.interpolate(self.ctx, src)?;
                compiled = parse_cond_expr_with_locals(
                    &src.split_whitespace().collect::<Vec<_>>(),
                    &self.program.integers.keys_set(),
                )?;
                &compiled
            }
        };
        Ok(self.program.eval_cond(self.ctx, &self.spent, c)?)
    }
    fn count(&mut self, expr: &ast::Count) -> Result<i64, StepError> {
        Ok(match expr {
            ast::Count::Compiled(e) => self.program.eval_expr_ast(self.ctx, e)?,
            ast::Count::Interpolated(s) => {
                let value = self.program.interpolate(self.ctx, s)?;
                self.program.integer(self.ctx, &value)?
            }
        })
    }
    fn exit_negative_count(&mut self) -> Result<(), StepError> {
        Err("Repeat count must be nonnegative".into())
    }
    fn range(&mut self, name: &str, bounds: &ast::ForBounds, body: usize) -> Result<(), StepError> {
        let p = &mut self.program;
        if p.loop_vars.contains(name) {
            return Err(
                format!("Loop variable '{name}' already bound by an enclosing loop").into(),
            );
        }
        let iter = match bounds {
            ast::ForBounds::Active => {
                if p.in_hook() {
                    return Err("Formula domain is unavailable in Hook".into());
                }
                let mut w = Work::default();
                let active = p.extra.active(&p.formula, &mut w);
                p.bill_work(self.ctx, "for-active", w);
                Items::Active(active, 0)
            }
            ast::ForBounds::Range(lo, hi) => {
                let lo = p.eval_expr_ast(self.ctx, lo)?;
                if p.stopped {
                    return Ok(());
                }
                let hi = p.eval_expr_ast(self.ctx, hi)?;
                Items::Range(lo..=hi)
            }
        };
        if p.stopped {
            return Ok(());
        }
        let extra = name.len().div_ceil(32);
        reserve_slots(p.bulk.held + extra, p.bulk.slots)?;
        p.suspended += extra;
        if matches!(iter, Items::Range(_)) {
            p.ranges.insert(name.into());
        }
        p.extra.cursor = None;
        p.loop_vars.insert(name.into());
        p.loop_depth += 1;
        self.stack.push(Pending::LeaveLoop(Some(name.into())))?;
        self.stack
            .push(Pending::For(self.code.clone(), body, name.into(), iter))?;
        Ok(())
    }
    fn repeat(
        &mut self,
        body: usize,
        cond: Option<&CondExpr>,
        count: Option<i64>,
    ) -> Result<(), StepError> {
        self.program.loop_depth += 1;
        self.stack.push(Pending::LeaveLoop(None))?;
        self.stack
            .push(Pending::Back(self.code.clone(), body, cond.cloned(), count))?;
        Ok(())
    }
    fn exit(&mut self, flow: ControlExit) -> Result<(), StepError> {
        if matches!(flow, ControlExit::Break | ControlExit::Continue)
            && self.program.loop_depth == 0
        {
            return Err("break and continue require a loop in the current macro and probe".into());
        }
        if flow == ControlExit::Return
            && !self.program.in_hook()
            && (self.program.macro_depth == 0
                || (self.program.in_probe()
                    && self.program.macro_depth <= self.program.probe_macro_depth))
        {
            return Err("return requires a macro entry within the current probe boundary".into());
        }
        self.program.flow = Some(flow);
        Ok(())
    }
}

fn parse_active_distinct_vars(
    active: &[bool],
    spec: &str,
    f: &Formula,
    min_vars: usize,
    exact_vars: Option<usize>,
    usage: &str,
) -> Result<Vec<usize>, StepError> {
    let mut vars = Vec::new();
    let mut seen = BTreeSet::new();
    for tok in spec.split_whitespace() {
        let v = tok.parse::<usize>().map_err(|_| usage.to_string())?;
        if v == 0 || v > f.num_vars {
            return Err(format!("Variable {v} out of range 1..={}", f.num_vars).into());
        }
        if !active[v] {
            return Err(StepError::Target("inactive", format!(
                "Variable {v} is inactive in this formula. Undo or apply assumptions together before reduction."
            )));
        }
        if !seen.insert(v) {
            return Err(format!("Expected distinct variables (duplicate {v})").into());
        }
        vars.push(v);
    }
    if let Some(exact) = exact_vars {
        if vars.len() != exact {
            return Err(usage.into());
        }
    } else if vars.len() < min_vars {
        return Err(usage.into());
    }
    Ok(vars)
}

impl Program {
    fn in_probe(&self) -> bool {
        self.mode == ExecMode::Probe
    }
    fn hook_exhausted(&self) -> String {
        format!("Hook exceeded {} operations", self.hook_limit)
    }
    fn in_hook(&self) -> bool {
        self.mode == ExecMode::Hook
    }

    fn new_state(
        frame: &PilotFrame,
        config: &PilotConfig,
        text: &str,
        limit: Option<u64>,
        prior: &History,
    ) -> Self {
        Self {
            extra: Default::default(),
            memory: prior.memory.clone(),
            memory_undo: Default::default(),
            after: None,
            limits: config.flight,
            solver_limit: limit,
            graph_node: prior.graph_node,
            graph_cost: prior.graph_cost,
            scc_history: prior.scc_history.clone(),
            probes: prior.probes.clone(),
            undo: Default::default(),
            model: None,
            selector_cost: 0,
            removed: 0,
            recurse: None,
            finish: None,
            restart: false,
            source: text.to_owned(),
            formula: frame.formula.clone(),
            work: Work::default(),
            steps: vec![],
            expanded: vec![],
            terminal: None,
            branch: None,
            selectors: Default::default(),
            stopped: false,
            stop_reason: None,
            exploratory: false,
            suspended: 0,
            profile_slots: 0,
            output_slots: 0,
            undo_slots: 0,
            binding_slots: 0,
            hook_limit: config.hook_fuel,
            fuel: config.flight.control,
            compute_fuel: config.flight.compute,
            bulk: Default::default(),
            convergence_depth: 0,
            selector_cache: SelectorCache {
                owner: "root".into(),
                ..Default::default()
            },
            owner: "root".into(),
            last_error_owner: None,
            metrics: Default::default(),
            bindings: Default::default(),
            formula_gen: 0,
            integers: Default::default(),
            scratch: Vec::new(),
            occ_cache: None,
            mode: ExecMode::Node,
            hook_captures: BTreeSet::new(),
            hook_writes: Vec::new(),
            probe_loop_depth: 0,
            flow: None,
            loop_depth: 0,
            macro_depth: 0,
            call_stack: vec!["root".into()],
            probe_macro_depth: 0,
            ranges: BTreeSet::new(),
            loop_vars: BTreeSet::new(),
            validated: Default::default(),
        }
    }

    pub fn run(
        frame: &PilotFrame,
        config: &PilotConfig,
        macros: &Macros,
        text: &str,
        limit: Option<u64>,
    ) -> Result<Self, String> {
        Self::run_with_prior(frame, config, macros, text, limit, History::default())
    }

    pub fn run_with_prior(
        frame: &PilotFrame,
        config: &PilotConfig,
        macros: &Macros,
        text: &str,
        limit: Option<u64>,
        prior: History,
    ) -> Result<Self, String> {
        Self::run_reserved(frame, config, macros, text, limit, prior, 0)
    }

    pub(super) fn run_reserved(
        frame: &PilotFrame,
        config: &PilotConfig,
        macros: &Macros,
        text: &str,
        limit: Option<u64>,
        prior: History,
        retained: usize,
    ) -> Result<Self, String> {
        reserve_slots(retained + prior.memory.slots() * 2, config.live_slots)?;
        let mut state = Self::new_state(frame, config, text, limit, &prior);
        state.suspended = retained + prior.memory.slots();
        let ctx = Context {
            frame,
            config,
            macros,

            limit,
            prior,
        };
        trace::begin(
            ctx.prior.nodes,
            frame.depth,
            &frame.formula,
            &ctx.prior.work,
            ctx.prior.selectors,
        );
        if let Err(err) = state.execute(&ctx, text, 0) {
            let mut msg: String = err.into();
            if msg.len() > 8192 {
                let mut end = 8189;
                while !msg.is_char_boundary(end) {
                    end -= 1
                }
                msg.truncate(end);
                msg.push('…');
            }
            if msg.starts_with("Interpreter storage requested") {
                return Err(msg);
            }
            return Err(match state.last_error_owner {
                Some(owner) if owner != "root" && !msg.contains(&format!("in macro '{owner}'")) => {
                    format!("in macro '{owner:.128}': {msg}")
                }
                _ => msg,
            });
        }
        let profile = &mut state.selector_cache.profile;
        profile.control_used = (config.flight.control - state.fuel) as u64;
        profile.compute_used = (config.flight.compute - state.compute_fuel) as u64;
        trace::end(&state);
        state.integers.clear();
        state.scratch = Vec::new();
        state.occ_cache = None;
        state.extra = Default::default();
        state.loop_vars.clear();
        state.validated.clear();
        // A retained root/checkpoint needs the counters, never the scratch.
        state.selector_cache.scratch = Default::default();
        state.selector_cache.values.clear();
        state.selector_cache.slots = 0;
        state.bindings.clear();
        Ok(state)
    }

    fn active_ids(&mut self, ctx: &Context) -> Arc<Vec<i64>> {
        let mut w = Work::default();
        let ids = self.extra.active(&self.formula, &mut w);
        self.bill_work(ctx, "active-vars", w);
        ids
    }
    fn active_mask(&mut self, ctx: &Context) -> Arc<Vec<bool>> {
        self.active_ids(ctx);
        self.extra.bitmap.clone()
    }
    fn metric(&self, ctx: &Context, metric: &str, bill: &mut Work, extended: bool) -> f64 {
        eval_metric_fields(
            ctx,
            &self.formula,
            &self.metrics,
            &self.scc_history,
            &self.probes,
            &self.selector_cache.profile.rows,
            self.work,
            self.selector_cost,
            metric,
            bill,
            extended,
        )
    }

    fn numeric(
        &mut self,
        ctx: &Context,
        x: &Number,
        w: &mut Work,
        extended: bool,
    ) -> Result<f64, String> {
        if self.in_hook() {
            return eval_number(x, |m| self.numeric_metric(ctx, m, w, extended), |e| e);
        }
        let mut state = (self, w);
        eval_number_with(
            x,
            &mut state,
            &mut |(p, w), m| p.numeric_metric(ctx, m, w, extended),
            &mut |(_, w)| w.tick(1),
            |e| e,
        )
    }

    fn numeric_metric(
        &mut self,
        ctx: &Context,
        m: &str,
        w: &mut Work,
        extended: bool,
    ) -> Result<f64, String> {
        if matches!(m, "is_node" | "is_probe" | "is_hook") {
            return Ok(match m {
                "is_node" => i32::from(!self.in_probe() && !self.in_hook()),
                "is_probe" => i32::from(self.in_probe()),
                _ => i32::from(self.in_hook()),
            } as f64);
        }
        if let Some(&v) = self.integers.get(m) {
            if v.unsigned_abs() > 1u64 << 53 {
                return Err("Integer outside exact guard range".into());
            }
            return Ok(v as f64);
        }
        if self.in_hook() {
            let v = self.integer(ctx, m)?;
            if v.unsigned_abs() > 1u64 << 53 {
                return Err("Integer outside exact guard range".into());
            }
            return Ok(v as f64);
        }
        if matches!(m, "n" | "a_tot" | "a2") {
            let n = self.extra.active(&self.formula, w).len();
            if m == "n" {
                return Ok(n as f64);
            }
            w.tick(1);
            let count = if m == "a2" {
                self.metric(ctx, "m2", w, true)
            } else {
                (self.formula.num_clauses() + self.formula.unit_lits.len()) as f64
            };
            return Ok(count / n.max(1) as f64);
        }
        if is_dsl_metric_expr(m) {
            let formula = &self.formula;
            let metrics = &self.metrics;
            let scc_history = &self.scc_history;
            let probes = &self.probes;
            let rows = &self.selector_cache.profile.rows;
            let work = self.work;
            let selector_cost = self.selector_cost;
            let graph_node = self.graph_node;
            let graph_cost = self.graph_cost;
            let mut metric_fn = |word: &str, mw: &mut Work| -> Result<i64, String> {
                eval_exact_int_metric(
                    ctx,
                    formula,
                    metrics,
                    scc_history,
                    probes,
                    rows,
                    work,
                    selector_cost,
                    graph_node,
                    graph_cost,
                    word,
                    mw,
                )
            };
            let mut env = control::EvalEnv {
                fns: Some(&ctx.macros.fns),
                formula: (!self.in_hook()).then_some(formula),
                ranges: Some(&self.ranges),
                occ: Some(&mut self.occ_cache),
                bindings: Some(&self.bindings),
                scratch: Some(&mut self.scratch),
                extra: Some(&mut self.extra),
                fuel: (self.fuel, self.compute_fuel),
                is_probe: self.mode == ExecMode::Probe,
                is_hook: self.mode == ExecMode::Hook,
                bulk: Some(&mut self.bulk),
            };
            let v = control::eval_expr(
                ctx.macros.expression(m)?.as_ref(),
                self.integers.values(),
                &self.memory,
                &mut env,
                w,
                &mut metric_fn,
            )?;
            if v.unsigned_abs() > 1u64 << 53 {
                return Err("Integer outside exact guard range".into());
            }
            return Ok(v as f64);
        }
        if let Some(v) = self.memory.numeric(m, w)? {
            return Ok(v);
        }
        normal::require(m, &self.metrics)?;
        if m == "nodes_since_scc" {
            w.tick(1);
            return Ok(ctx.prior.nodes.saturating_sub(self.graph_node) as f64);
        }
        if m == "cost_since_scc" {
            let mut work = ctx.prior.work;
            work += self.work;
            w.tick(1);
            return Ok(work
                .cost()
                .saturating_add(ctx.prior.selectors)
                .saturating_add(self.selector_cost)
                .saturating_sub(self.graph_cost) as f64);
        }
        Ok(self.metric(ctx, m, w, extended))
    }

    fn eval_cond(&mut self, ctx: &Context, spent: &Work, expr: &CondExpr) -> Result<bool, String> {
        let saved = self.bulk.held;
        let nodes = match expr {
            CondExpr::Code(c) => &c[..],
            _ => std::slice::from_ref(expr),
        };
        let numeric = nodes
            .iter()
            .filter_map(|c| match c {
                CondExpr::Compare { lhs, rhs, .. } => Some([lhs, rhs]),
                _ => None,
            })
            .flatten()
            .map(|n| match n {
                Number::Code(c) => c.len(),
                _ => 1,
            })
            .max()
            .unwrap_or(0);
        let extra = nodes.len().div_ceil(8) + numeric.div_ceil(16);
        reserve_slots(saved + extra, self.bulk.slots)?;
        self.bulk.held += extra;
        let result = self.eval_cond_reserved(ctx, spent, expr);
        self.bulk.held = saved;
        result
    }
    fn eval_cond_reserved(
        &mut self,
        ctx: &Context,
        spent: &Work,
        expr: &CondExpr,
    ) -> Result<bool, String> {
        if self.in_hook() {
            return eval_cond_tree(expr, &mut |c| self.eval_cond_leaf(ctx, spent, c));
        }
        eval_cond_with(
            expr,
            self,
            &mut |p, c| p.eval_cond_leaf(ctx, spent, c),
            &|p| p.stopped,
            &mut |p, op| {
                trace::record_guard(
                    ctx.prior.nodes,
                    ctx.frame.depth,
                    "short_circuit",
                    0,
                    !p.loop_vars.is_empty(),
                    || op.into(),
                );
            },
        )
    }

    fn eval_cond_leaf(
        &mut self,
        ctx: &Context,
        spent: &Work,
        expr: &CondExpr,
    ) -> Result<bool, String> {
        if self.in_hook() {
            if let CondExpr::Compare { lhs, op, rhs } = expr {
                let mut w = Work::default();
                let a = self.numeric(ctx, lhs, &mut w, true)?;
                let b = self.numeric(ctx, rhs, &mut w, true)?;
                return Ok(match op {
                    CmpOp::Lt => a < b,
                    CmpOp::Gt => a > b,
                    CmpOp::Le => a <= b,
                    CmpOp::Ge => a >= b,
                    CmpOp::Eq => a == b,
                    CmpOp::Ne => a != b,
                });
            }
        }
        if self.in_hook() && !matches!(expr, CondExpr::Compare { .. }) {
            return Err("Selector and formula conditions are unavailable in Hook".into());
        }
        match expr {
            CondExpr::Compare { lhs, op, rhs } => {
                // Charge actual operands and the comparison once.
                let mut w = Work::default();
                let start = Instant::now();
                // Keep completed operands and the partial operand together.
                // Only a reached comparison earns its own tick.
                let operands = self.numeric(ctx, lhs, &mut w, true).and_then(|value| {
                    let threshold = self.numeric(ctx, rhs, &mut w, true)?;
                    w.tick(1);
                    Ok((value, threshold))
                });
                let before = self.selector_cost;
                self.selector_cache.profile.bill(
                    "arithmetic",
                    &self.selector_cache.owner,
                    w,
                    &mut self.selector_cost,
                    false,
                );
                self.selectors += start.elapsed();
                let (value, threshold) = operands?;
                trace::record_guard(
                    ctx.prior.nodes,
                    ctx.frame.depth,
                    "policy_guard",
                    self.selector_cost - before,
                    !self.loop_vars.is_empty(),
                    || format!("{lhs:?}={value} {op:?} {rhs:?}={threshold}"),
                );
                if self.check_budget(ctx, spent) {
                    return Ok(false);
                }
                Ok(match op {
                    CmpOp::Lt => value < threshold,
                    CmpOp::Gt => value > threshold,
                    CmpOp::Le => value <= threshold,
                    CmpOp::Ge => value >= threshold,
                    CmpOp::Eq => value == threshold,
                    CmpOp::Ne => value != threshold,
                })
            }
            CondExpr::Has { sel, rank } => {
                let start = Instant::now();
                self.discovery_limit(ctx, spent.cost());
                let found = probe_selector(
                    &self.formula,
                    ctx.config,
                    sel,
                    *rank,
                    &mut self.selector_cost,
                    Some(&mut self.selector_cache),
                )?
                .is_some();
                self.selectors += start.elapsed();
                if let Some(reason) = ctx.config.flight.stop(
                    ctx.limit,
                    spent.cost(),
                    ctx.prior.selectors.saturating_add(self.selector_cost),
                ) {
                    self.stopped = true;
                    self.stop_reason = Some(reason);
                    return Ok(false);
                }
                Ok(found)
            }
            CondExpr::AtMost(k) => {
                let start = Instant::now();
                let mut w = Work::default();
                let ok = active_at_most(&self.formula, *k, &mut w);
                let before = self.selector_cost;
                self.selector_cache.profile.bill(
                    "active-at-most",
                    &self.selector_cache.owner,
                    w,
                    &mut self.selector_cost,
                    false,
                );
                self.selectors += start.elapsed();
                trace::record_guard(
                    ctx.prior.nodes,
                    ctx.frame.depth,
                    "policy_guard",
                    self.selector_cost - before,
                    !self.loop_vars.is_empty(),
                    || format!("active-at-most {k} = {ok} ticks={}", w.ticks),
                );
                Ok(!self.check_budget(ctx, spent) && ok)
            }
            CondExpr::Active { target } => {
                let start = Instant::now();
                let mut w = Work::new(1);
                let alive = self.validate(target, &mut w)?;
                self.selectors += start.elapsed();
                if self.check_budget(ctx, spent) {
                    return Ok(false);
                }
                Ok(alive)
            }
            _ => unreachable!(),
        }
    }

    fn discovery_limit(&mut self, ctx: &Context, solver: u64) {
        let limits = ctx.config.flight;
        self.selector_cache.ceiling = limits.budget(ctx.limit).map(|cap| {
            cap.saturating_sub(solver)
                .saturating_sub(ctx.prior.selectors)
        });
    }

    fn check_budget(&mut self, ctx: &Context, spent: &Work) -> bool {
        if let Some(reason) = ctx.config.flight.stop(
            ctx.limit,
            spent.cost(),
            ctx.prior.selectors.saturating_add(self.selector_cost),
        ) {
            self.stopped = true;
            self.stop_reason = Some(reason);
        }
        self.stopped
    }
    fn begin_instruction(&mut self, ctx: &Context) -> Result<Option<Work>, String> {
        if self.in_hook() {
            self.fuel = self
                .fuel
                .checked_sub(1)
                .ok_or_else(|| self.hook_exhausted())?;
            self.compute_fuel = self.fuel;
            self.work.tick(1);
            return Ok(Some(self.work));
        }
        let mut spent = ctx.prior.work;
        spent += self.work;
        if let Some(reason) = ctx.config.flight.stop(
            ctx.limit,
            spent.cost(),
            ctx.prior.selectors.saturating_add(self.selector_cost),
        ) {
            self.stopped = true;
            self.stop_reason = Some(reason);
            return Ok(None);
        }
        match self.fuel.checked_sub(1) {
            Some(f) => self.fuel = f,
            None if ctx.config.solo => {
                self.stopped = true;
                self.stop_reason = Some("control_fuel");
                return Ok(None);
            }
            None => {
                return Err(format!(
                    "Sequence exceeded {} instructions (check recursion or loops)",
                    ctx.config.flight.control
                ))
            }
        }
        Ok(Some(spent))
    }

    fn begin_compute_instruction(&mut self, ctx: &Context) -> Result<Option<Work>, String> {
        if self.in_hook() {
            self.fuel = self
                .fuel
                .checked_sub(1)
                .ok_or_else(|| self.hook_exhausted())?;
            self.compute_fuel = self.fuel;
            self.work.tick(1);
            return Ok(Some(self.work));
        }
        let mut spent = ctx.prior.work;
        spent += self.work;
        if let Some(reason) = ctx.config.flight.stop(
            ctx.limit,
            spent.cost(),
            ctx.prior.selectors.saturating_add(self.selector_cost),
        ) {
            self.stopped = true;
            self.stop_reason = Some(reason);
            return Ok(None);
        }
        match self.compute_fuel.checked_sub(1) {
            Some(f) => self.compute_fuel = f,
            None if ctx.config.solo => {
                self.stopped = true;
                self.stop_reason = Some("compute_fuel");
                return Ok(None);
            }
            None => {
                return Err(format!(
                    "Sequence exceeded {} compute instructions",
                    ctx.config.flight.compute
                ))
            }
        }
        Ok(Some(spent))
    }

    fn is_compute_stmt(&self, stmt: &ast::Stmt) -> bool {
        match stmt {
            ast::Stmt::Int { .. }
            | ast::Stmt::Extra(..)
            | ast::Stmt::Set { .. }
            | ast::Stmt::ClearScratch
            | ast::Stmt::Block(_)
            | ast::Stmt::Break
            | ast::Stmt::Continue
            | ast::Stmt::Return
            | ast::Stmt::For { .. } => true,
            ast::Stmt::If { .. } | ast::Stmt::Noop => self.loop_depth > 0,
            _ => false,
        }
    }

    fn read_binding(
        &mut self,
        ctx: &Context,
        spent: &Work,
        key: &str,
        neg: bool,
    ) -> Result<Binding, StepError> {
        let start = Instant::now();
        reserve_slots(
            self.bulk.held + self.bindings[key].slots(key),
            self.bulk.slots,
        )?;
        let mut b = self.bindings[key].clone();
        let w = Work::new(1 + b.bytes() / 8);
        // A failed read is still work. In particular a rejected negation
        // cannot bypass the budget check or refund earlier substitutions.
        self.selector_cache.profile.bill(
            "let-read",
            &self.owner,
            w,
            &mut self.selector_cost,
            false,
        );
        self.selectors += start.elapsed();
        if self.check_budget(ctx, spent) {
            return Ok(b);
        }
        if neg {
            let d = match &b.value {
                None => {
                    return Err(StepError::Target(
                        "missing_candidate",
                        format!("Binding '{key}' has no candidate"),
                    ))
                }
                Some(SelectorValue::Var(v)) => *v as i64,
                Some(SelectorValue::Lit(l)) => *l,
                Some(SelectorValue::Lits(ls)) if ls.len() == 1 => ls[0],
                _ => {
                    return Err(StepError::Target(
                        "negation",
                        format!("Cannot negate multi-token binding '{key}'"),
                    ))
                }
            };
            b.value = Some(SelectorValue::Lit(
                d.checked_neg().ok_or("Invalid literal negation")?,
            ));
            b.eo = false;
        }
        Ok(b)
    }
    fn resolve_bindings(
        &mut self,
        ctx: &Context,
        spent: &Work,
        op: &str,
        args: &str,
    ) -> Result<String, StepError> {
        if self.bindings.is_empty() || args.is_empty() {
            return Ok(args.to_string());
        }
        let mut out = String::new();
        for tok in args.split_whitespace() {
            let key = tok.strip_prefix('-').unwrap_or(tok);
            if self.bindings.contains_key(key) {
                let b = self.read_binding(ctx, spent, key, key != tok)?;
                if self.stopped {
                    return Ok(String::new());
                }
                let value = b.value.ok_or_else(|| {
                    StepError::Target(
                        "missing_candidate",
                        format!("Binding '{key}' has no candidate"),
                    )
                })?;
                value.append_operands(op, &mut out, false)?;
            } else {
                append_source(&mut out, tok, true)?;
            }
        }
        Ok(out)
    }

    fn execute(&mut self, ctx: &Context, text: &str, depth: usize) -> Result<(), StepError> {
        let caller_locals = self.integers.keys_set();
        let stmts = ctx.macros.compile("", text, &caller_locals)?;
        self.execute_stmts(ctx, stmts, 0, depth)
    }

    fn execute_scoped(
        &mut self,
        ctx: &Context,
        stmts: ast::Code,
        id: usize,
        depth: usize,
    ) -> Result<(), StepError> {
        // Only the topic binding has block scope; preserve named let bindings.
        let topic = self.bindings.get("_");
        let saved = self.suspended;
        self.suspended = self.bulk.held + topic.map_or(0, |v| (v.bytes() as usize).div_ceil(256));
        reserve_slots(self.suspended, self.bulk.slots)?;
        let topic = topic.cloned();
        self.integers.push();
        let result = self.execute_stmts(ctx, stmts, id, depth);
        self.suspended = saved;
        // A cached active check describes the inner value, not the restored topic.
        self.validated.remove("_");
        self.restore_topic(topic);
        self.integers.pop();
        result
    }

    fn output(&mut self, expanded: bool, line: String) -> Result<(), String> {
        self.bulk.held = self.bulk.held.max(self.selector_cache.held);
        let extra = 1 + line.len().div_ceil(128);
        reserve_slots(self.bulk.held + extra, self.bulk.slots)?;
        let out = if expanded {
            &mut self.expanded
        } else {
            &mut self.steps
        };
        out.try_reserve(1)
            .map_err(|_| "Policy output allocation failed")?;
        out.push(line);
        self.output_slots += extra;
        self.bulk.held += extra;
        Ok(())
    }

    fn restore_topic(&mut self, topic: Option<Binding>) {
        if let Some(old) = self.bindings.remove("_") {
            self.binding_slots -= old.slots("_")
        }
        if let Some(topic) = topic {
            self.binding_slots += topic.slots("_");
            self.bindings.insert("_".into(), topic);
        }
    }

    fn assign_statement(
        &mut self,
        ctx: &Context,
        args: &str,
        rhs: &control::ExprAst,
    ) -> Result<(), StepError> {
        let (lhs, _) = args
            .split_once('=')
            .ok_or("Expected set TARGET = integer")?;
        let lhs = lhs.trim();
        if !lhs.contains('.') && !lhs.contains('[') {
            if !control::identifier(lhs) {
                return Err(format!(
                            "Invalid set target '{lhs}' (expected local int, path.NAME, search.NAME, scratch[i], or table.NAME[i])"
                        )
                        .into());
            }
            self.exec_set_local(ctx, lhs, rhs)?;
            return Ok(());
        }
        if self.in_probe() && !lhs.starts_with("scratch[") {
            return Err("set is unavailable for persistent memory in Probe (read-only)".into());
        }
        if self.in_hook() {
            self.reserve_hook_write()?;
            let mut env = control::EvalEnv {
                fns: Some(&ctx.macros.fns),
                scratch: Some(&mut self.scratch),
                is_hook: true,
                bulk: Some(&mut self.bulk),
                ..Default::default()
            };
            let update = self.memory.assign(
                ctx.macros,
                lhs,
                rhs,
                self.integers.values(),
                &mut self.work,
                &mut self.memory_undo,
                &mut env,
                &mut control::unknown,
            )?;
            self.record_hook_write(update);
            return Ok(());
        }
        let mut w = Work::default();
        let update = {
            let formula = &self.formula;
            let metrics = &self.metrics;
            let scc_history = &self.scc_history;
            let probes = &self.probes;
            let rows = &self.selector_cache.profile.rows;
            let work = self.work;
            let selector_cost = self.selector_cost;
            let graph_node = self.graph_node;
            let graph_cost = self.graph_cost;
            let mut metric_fn = |word: &str, mw: &mut Work| -> Result<i64, String> {
                eval_exact_int_metric(
                    ctx,
                    formula,
                    metrics,
                    scc_history,
                    probes,
                    rows,
                    work,
                    selector_cost,
                    graph_node,
                    graph_cost,
                    word,
                    mw,
                )
            };
            let mut env = control::EvalEnv {
                fns: Some(&ctx.macros.fns),
                formula: (!self.in_hook()).then_some(formula),
                ranges: Some(&self.ranges),
                occ: Some(&mut self.occ_cache),
                bindings: Some(&self.bindings),
                scratch: Some(&mut self.scratch),
                extra: Some(&mut self.extra),
                fuel: (self.fuel, self.compute_fuel),
                is_probe: self.mode == ExecMode::Probe,
                is_hook: self.mode == ExecMode::Hook,
                bulk: Some(&mut self.bulk),
            };
            self.memory.assign(
                ctx.macros,
                lhs,
                rhs,
                self.integers.values(),
                &mut w,
                &mut self.memory_undo,
                &mut env,
                &mut metric_fn,
            )
        };
        self.selector_cache.profile.bill(
            "set",
            &self.selector_cache.owner,
            w,
            &mut self.selector_cost,
            false,
        );
        let update = update?;
        let mut spent = ctx.prior.work;
        spent += self.work;
        self.check_budget(ctx, &spent);
        trace::record(
            ctx.prior.nodes,
            ctx.frame.depth,
            "register",
            self.selector_cache.profile.last_cost,
            || update,
        );
        Ok(())
    }

    fn finish_attempt(
        &mut self,
        ctx: &Context,
        result: Result<(), StepError>,
        code: ast::Code,
        fallback: usize,
        stack: &mut PendingStack,
    ) -> Result<(), StepError> {
        let owner = self.selector_cache.owner.clone();
        let scope = owner.split('(').next().unwrap().to_owned();

        if self.stopped {
            return Ok(());
        }
        if let Err(err) = result {
            if !matches!(err, StepError::Target(..)) {
                return Err(err);
            }
            self.last_error_owner = None;
            self.owner = owner;
            let mut spent = ctx.prior.work;
            spent += self.work;
            if self.check_budget(ctx, &spent) {
                return Ok(());
            }
            let StepError::Target(reason, _) = err else {
                unreachable!()
            };
            // The three counters and the fallback dispatch form one
            // accounting event. No cutoff can split the numerator
            // from its denominator or leave a partial report.
            let profile = &mut self.selector_cache.profile;
            for key in [
                format!("attempt:{scope}"),
                format!("reason:{reason}"),
                format!("recovered:{scope}"),
            ] {
                profile.rows.entry(key).or_default().calls += 1;
            }
            profile.bill(
                "try:fallback",
                &self.owner,
                Work::new(1),
                &mut self.selector_cost,
                false,
            );
            if self.check_budget(ctx, &spent) {
                return Ok(());
            }
            self.schedule_scope(stack, code, fallback)?;
        } else {
            self.control_bill(ctx, &format!("attempt:{scope}"), 1);
        }
        Ok(())
    }

    fn reserve_hook_write(&mut self) -> Result<(), String> {
        if self.hook_writes.len() <= 512 {
            reserve_slots(self.bulk.held + 1, self.bulk.slots)?;
            self.hook_writes
                .try_reserve(1)
                .map_err(|_| "Hook log allocation failed")?;
            self.bulk.held += 1;
        }
        Ok(())
    }
    fn record_hook_write(&mut self, update: String) {
        if self.hook_writes.len() < 512 {
            self.hook_writes.push(update)
        } else if self.hook_writes.len() == 512 {
            self.hook_writes.push("…".into())
        }
    }
    fn hook_decay(&mut self, ctx: &Context, args: &str) -> Result<(), StepError> {
        self.reserve_hook_write()?;
        let (name, ratio) = args
            .split_once(char::is_whitespace)
            .ok_or("Expected decay table.NAME A/B")?;
        let name = name.strip_prefix("table.").ok_or("Expected table name")?;
        let (a, b) = ratio.trim().split_once('/').ok_or("Expected A/B")?;
        let a = self.integer(ctx, a)?;
        let b = self.integer(ctx, b)?;
        let len = self.memory.table_len(name, &mut self.work)?;
        self.fuel = self
            .fuel
            .checked_sub(len as usize)
            .ok_or_else(|| self.hook_exhausted())?;
        self.bulk.fuel = self.fuel;
        self.work.tick(len as u64);
        self.memory.decay(
            name,
            (a, b),
            0..len,
            &mut self.work,
            &mut self.memory_undo,
            (self.bulk.held, self.bulk.slots),
        )?;
        self.record_hook_write(format!("decay table.{name} {a}/{b}"));
        Ok(())
    }

    fn integer_hook(&mut self, ctx: &Context, expr: &control::ExprAst) -> Result<i64, String> {
        let mut env = control::EvalEnv {
            fns: Some(&ctx.macros.fns),
            scratch: Some(&mut self.scratch),
            is_hook: true,
            bulk: Some(&mut self.bulk),
            ..Default::default()
        };
        let result = control::eval_expr(
            expr,
            self.integers.values(),
            &self.memory,
            &mut env,
            &mut self.work,
            &mut control::unknown,
        );
        self.fuel = self.fuel.min(self.bulk.fuel);
        self.compute_fuel = self.fuel;
        if self.bulk.interrupted {
            return Err(self.hook_exhausted().into());
        }
        result
    }

    fn recursive_target(&self, macros: &Macros, target: &str) -> Result<String, String> {
        if target == "rec" && !macros.contains_key(target) {
            // The first stack entry describes the anonymous invocation.
            return Ok(self.call_stack[1..]
                .last()
                .cloned()
                .unwrap_or_else(|| "__root__".into()));
        }
        if target.contains('(') {
            params::bind(macros, target)?;
        } else if !macros.contains_key(target) {
            return Err(format!("Unknown recursive policy '{target}'"));
        }
        Ok(target.to_owned())
    }

    fn execute_stmt(
        &mut self,
        ctx: &Context,
        stmt: &ast::Stmt,
        spent: Work,
        depth: usize,
        code: &ast::Code,
        stack: &mut PendingStack,
    ) -> Result<(), StepError> {
        if self.in_hook() {
            let op = match stmt {
                ast::Stmt::Split(spec) => Some(spec.op.as_str()),
                ast::Stmt::Solve { leaf: true } => Some("solve-leaf"),
                ast::Stmt::Solve { leaf: false } => Some("solve"),
                ast::Stmt::Solve2Sat => Some("solve-2sat"),
                ast::Stmt::SolveHorn => Some("solve-horn"),
                ast::Stmt::Probe(..) => Some("probe"),
                ast::Stmt::TryModel { .. } => Some("try-model"),
                ast::Stmt::Restart => Some("restart"),
                ast::Stmt::Let { .. } => Some("let"),
                ast::Stmt::SymChain { .. } => Some("sym-chain"),
                ast::Stmt::Extra(op, _) if op != "decay" => Some(op.as_str()),
                _ => None,
            };
            if let Some(op) = op {
                return Err(format!("{op} is unavailable in Hook").into());
            }
            if let ast::Stmt::Extra(_, args) = stmt {
                self.hook_decay(ctx, args)?;
                return Ok(());
            }
            if let ast::Stmt::Set { args, .. } = stmt {
                let lhs = args.split('=').next().unwrap_or("").trim();
                if self.loop_vars.contains(lhs) {
                    return Err(format!("Cannot overwrite read-only integer '{lhs}'").into());
                }
                if lhs.starts_with("path.") || lhs.starts_with("path[") {
                    return Err(
                        "set path is unavailable in Hook (hooks may only update search registers)"
                            .into(),
                    );
                }
                if self.hook_captures.contains(lhs) && self.integers.is_root_declaration(lhs) {
                    return Err(format!("Cannot overwrite read-only integer '{lhs}'").into());
                }
            }
        }
        if let ast::Stmt::Interpolated(raw) = stmt {
            if self.in_hook() {
                let op = raw.split_whitespace().next().unwrap_or("");
                if matches!(
                    op,
                    "split"
                        | "eqsplit"
                        | "xorsplit"
                        | "clausesplit"
                        | "cubesplit"
                        | "choicesplit"
                        | "factor"
                        | "restart"
                        | "solve"
                        | "solve-leaf"
                        | "solve-2sat"
                        | "solve-horn"
                        | "probe"
                ) {
                    return Err(format!("{op} is unavailable in Hook").into());
                }
                if op == "set"
                    && raw.strip_prefix("set ").is_some_and(|s| {
                        s.trim_start().starts_with("path.") || s.trim_start().starts_with("path[")
                    })
                {
                    return Err(
                        "set path is unavailable in Hook (hooks may only update search registers)"
                            .into(),
                    );
                }
            }
            if self.in_probe() {
                let op = raw.split_whitespace().next().unwrap_or("");
                if matches!(
                    op,
                    "split"
                        | "eqsplit"
                        | "xorsplit"
                        | "clausesplit"
                        | "cubesplit"
                        | "choicesplit"
                        | "factor"
                        | "restart"
                        | "solve"
                        | "solve-leaf"
                ) || (op == "set"
                    && raw.strip_prefix("set ").is_some_and(|s| {
                        !s.trim_start().starts_with("scratch[")
                            && s.split('=')
                                .next()
                                .is_some_and(|l| l.contains('.') || l.contains('['))
                    }))
                {
                    return Err(format!("{op} is unavailable in Probe").into());
                }
            }
            let expanded = self.interpolate(ctx, raw)?;
            if self.stopped {
                return Ok(());
            }
            let concrete = ctx
                .macros
                .compile("", &expanded, &self.integers.keys_set())?;
            if concrete[0].len() != 1 || matches!(concrete[0][0], ast::Stmt::Interpolated(_)) {
                return Err("Expected one concrete statement".into());
            }
            return self.execute_stmt(ctx, &concrete[0][0], spent, depth, &concrete, stack);
        }
        if let ast::Stmt::CallOrPrimitive { raw, .. } = stmt {
            if !raw.contains('(') {
                if let Some(body_ast) = ctx.macro_ast(raw)? {
                    self.enter_macro(stack, raw, body_ast, 0)?;
                    return Ok(());
                }
            }
        }
        // Macro lookup wins. Reuse the long form without charging a second instruction.
        if let ast::Stmt::CallOrPrimitive { op, args, .. } = stmt {
            if args.is_empty() {
                let alias = match op.as_str() {
                    "t0" => Some(ast::Stmt::CallOrPrimitive {
                        raw: "pass t0".into(),
                        op: "pass".into(),
                        args: "t0".into(),
                    }),
                    "leaf" => Some(ast::Stmt::Solve { leaf: true }),
                    _ => None,
                };
                if let Some(alias) = alias {
                    return self.execute_stmt(ctx, &alias, spent, depth, code, stack);
                }
            }
        }
        if self.in_hook() {
            if let ast::Stmt::CallOrPrimitive { raw, .. } = stmt {
                return Err(format!("{raw} is unavailable in Hook").into());
            }
        }
        if let ast::Stmt::ParamCall(call) = stmt {
            let body = params::bind(ctx.macros, call)?;
            reserve_slots(self.bulk.held + body.len().div_ceil(4), self.bulk.slots)?;
            let stmts = ctx.macros.compile(call, &body, &BTreeSet::new())?;
            self.enter_macro(stack, call, stmts, body.len().div_ceil(4))?;
            return Ok(());
        }
        self.owner.clone_from(&self.selector_cache.owner);
        if flow::dispatch(
            &mut NodeFlow {
                program: self,
                ctx,
                spent,
                code,
                stack,
            },
            stmt,
            code,
        )? {
            return Ok(());
        }
        match stmt {
            ast::Stmt::Interpolated(_) | ast::Stmt::ParamCall(_) => unreachable!(),
            ast::Stmt::Set { .. }
            | ast::Stmt::Int { .. }
            | ast::Stmt::ClearScratch
            | ast::Stmt::Try { .. } => unreachable!(),
            ast::Stmt::Block(_)
            | ast::Stmt::If { .. }
            | ast::Stmt::For { .. }
            | ast::Stmt::Repeat { .. }
            | ast::Stmt::While { .. }
            | ast::Stmt::Loop(_)
            | ast::Stmt::Break
            | ast::Stmt::Continue
            | ast::Stmt::Return => unreachable!(),
            ast::Stmt::Extra(op, args) => self.extra_op(ctx, op, args)?,
            ast::Stmt::SymChain { args } => {
                self.exec_chain(ctx, args, depth)?;
            }
            ast::Stmt::Solve { leaf } => {
                if self.in_probe() {
                    return Err("Cannot call solve or solve-leaf inside probe { ... }".into());
                }
                let op = if *leaf { "solve-leaf" } else { "solve" };
                self.finish = Some(if *leaf {
                    let ids = self.active_ids(ctx);
                    if self.stopped {
                        return Ok(());
                    }
                    if ids.len() > MAX_LEAF_LIMIT {
                        return Err(format!(
                            "solve-leaf accepts at most {MAX_LEAF_LIMIT} active variables"
                        )
                        .into());
                    }
                    Finish::Leaf(ids.len())
                } else if ctx.config.solo {
                    return Err("solve (autopilot) is disabled in solo mode".into());
                } else {
                    Finish::Native
                });
                self.output(true, op.into())?;
                self.output(false, op.into())?;
            }
            ast::Stmt::Solve2Sat | ast::Stmt::SolveHorn => {
                let is_2sat = matches!(stmt, ast::Stmt::Solve2Sat);
                let op = if is_2sat { "solve-2sat" } else { "solve-horn" };
                let mut w = Work::default();
                let res = if is_2sat {
                    poly::solve_2sat_formula(&self.formula, &mut w)
                } else {
                    poly::solve_horn_formula(&self.formula, &mut w)
                };
                let mut after = spent;
                after += w;
                let cost = after.cost() - spent.cost();
                self.work += w;
                self.selector_cache.profile.charge(op, &self.owner, cost);
                self.output(true, op.into())?;
                match res {
                    Err(reason) => {
                        return Err(StepError::Target(
                            reason,
                            format!("{op}: formula is {reason}"),
                        ));
                    }
                    Ok(Some(m)) => {
                        self.model = Some(m);
                        self.terminal = Some("SAT");
                        self.output(false, format!("{op}:sat"))?;
                    }
                    Ok(None) => {
                        self.terminal = Some("UNSAT");
                        self.output(false, format!("{op}:unsat"))?;
                    }
                }
                self.check_budget(ctx, &after);
            }
            ast::Stmt::Probe(body, _) => {
                if self.in_probe() {
                    return Err("Nested probe { ... } blocks are not supported".into());
                }
                let saved_history = (
                    self.scc_history.clone(),
                    self.probes.clone(),
                    self.graph_node,
                    self.graph_cost,
                );
                let saved_formula = self.formula.clone();
                let saved_undo_slots = self.undo_slots;
                let saved_undo = std::mem::take(&mut self.undo);
                let saved_model = self.model.take();
                let saved_exploratory = self.exploratory;
                let saved_terminal = self.terminal.take();
                let saved_formula_gen = self.formula_gen;
                let saved_occ = self.occ_cache.take();
                let saved_extra = std::mem::take(&mut self.extra);
                reserve_slots(self.bulk.held + self.binding_slots, self.bulk.slots)?;
                let saved_binding_slots = self.binding_slots;
                let saved_output_slots = self.output_slots;
                let saved_bindings = self.bindings.clone();
                let saved_metrics = self.metrics.clone();
                let saved_sel_slots = std::mem::take(&mut self.selector_cache.slots);
                let saved_sel_values = std::mem::take(&mut self.selector_cache.values);
                let saved_sel_scratch = std::mem::take(&mut self.selector_cache.scratch);
                let saved_validated = std::mem::take(&mut self.validated);
                let saved_steps = self.steps.len();
                let saved_expanded = self.expanded.len();
                let saved_removed = self.removed;

                let mut snap_w = transform_work(&self.formula, Some(&self.formula));
                snap_w.tick(1);
                self.bill_work(ctx, "probe", snap_w);
                if self.stopped {
                    self.occ_cache = saved_occ;
                    self.extra = saved_extra;
                    self.selector_cache.values = saved_sel_values;
                    self.selector_cache.slots = saved_sel_slots;
                    self.selector_cache.scratch = saved_sel_scratch;
                    self.validated = saved_validated;
                    self.undo = saved_undo;
                    self.undo_slots = saved_undo_slots;
                    self.model = saved_model;
                    self.terminal = saved_terminal;
                    return Ok(());
                }

                let saved_probe_depth = self.probe_loop_depth;
                self.probe_loop_depth = self.loop_vars.len();
                let saved_loop_depth = std::mem::replace(&mut self.loop_depth, 0);
                let saved_macro_depth =
                    std::mem::replace(&mut self.probe_macro_depth, self.macro_depth);
                self.memory_undo.begin(ExecMode::Probe);
                self.mode = ExecMode::Probe;
                let free_before_probe = stack.free();
                self.suspended += stack.len();
                let res = self.execute_scoped(ctx, code.clone(), *body, depth);
                self.suspended -= stack.len();
                debug_assert_eq!(stack.free(), free_before_probe);
                self.memory_undo.rollback(&mut self.memory);
                self.mode = ExecMode::Node;
                self.probe_loop_depth = saved_probe_depth;
                self.loop_depth = saved_loop_depth;
                self.probe_macro_depth = saved_macro_depth;

                let mut telemetry: Option<(i64, usize, usize, usize, usize)> = None;
                let mut promoted_model: Option<Vec<u8>> = None;
                if res.is_ok() && !self.stopped {
                    let status: i64 = match self.terminal {
                        Some("SAT") => 1,
                        Some("UNSAT") => -1,
                        _ if self.formula.unsat_on_load => -1,
                        _ if self.formula.input_lits() == 0 => 1,
                        _ => 0,
                    };
                    let (lits_after, m_after, m2_after, n_after) = if status != 0 {
                        (0, 0, 0, 0)
                    } else {
                        let mut mw = Work::new(1 + self.formula.num_clauses() as u64);
                        let lits_after = self.formula.input_lits();
                        let m_after = self.formula.num_clauses() + self.formula.unit_lits.len();
                        let mut m2_after = 0usize;
                        for cid in 0..self.formula.num_clauses() {
                            if self.formula.clause(cid).len() == 2 {
                                m2_after += 1;
                            }
                        }
                        let n_after = active_count(&self.formula, None, &mut mw);
                        self.bill_work(ctx, "probe:metrics", mw);
                        (lits_after, m_after, m2_after, n_after)
                    };
                    telemetry = Some((status, lits_after, m_after, m2_after, n_after));

                    if status == 1 && !self.stopped {
                        let need_len = saved_formula.num_vars.max(self.formula.num_vars) + 1;
                        let mut m = self.model.take().unwrap_or_else(|| vec![0u8; need_len]);
                        if m.len() < need_len {
                            m.resize(need_len, 0);
                        }
                        self.undo.reconstruct_self(&mut m);
                        m.truncate(saved_formula.num_vars + 1);
                        let mut verify_w = transform_work(&saved_formula, None);
                        verify_w.tick((saved_formula.input_lits() + need_len) as u64);
                        self.bill_work(ctx, "probe:verify", verify_w);
                        if !self.stopped && saved_formula.verify_model(&m) {
                            promoted_model = Some(m);
                        }
                    }
                }

                // Always restore parent formula, bindings, metrics, and caches untouched.
                (
                    self.scc_history,
                    self.probes,
                    self.graph_node,
                    self.graph_cost,
                ) = saved_history;
                self.formula = saved_formula;
                self.undo = saved_undo;
                self.undo_slots = saved_undo_slots;
                self.model = saved_model;
                self.exploratory = saved_exploratory;
                self.terminal = saved_terminal;
                self.formula_gen = saved_formula_gen;
                self.occ_cache = saved_occ;
                self.extra = saved_extra;
                self.bindings = saved_bindings;
                self.binding_slots = saved_binding_slots;
                self.metrics = saved_metrics;
                self.selector_cache.values = saved_sel_values;
                self.selector_cache.slots = saved_sel_slots;
                self.selector_cache.scratch = saved_sel_scratch;
                self.validated = saved_validated;
                self.output_slots = saved_output_slots
                    + self.expanded[saved_expanded..]
                        .iter()
                        .map(|s| 1 + s.len().div_ceil(128))
                        .sum::<usize>();
                self.steps.truncate(saved_steps);
                self.removed = saved_removed;

                res?;
                if let Some((status, lits_after, m_after, m2_after, n_after)) = telemetry {
                    self.metrics.insert("probe_status".into(), status as f64);
                    self.metrics
                        .insert("probe_lits_after".into(), lits_after as f64);
                    self.metrics.insert("probe_m_after".into(), m_after as f64);
                    self.metrics
                        .insert("probe_m2_after".into(), m2_after as f64);
                    self.metrics.insert("probe_n_after".into(), n_after as f64);
                }
                if let Some(m) = promoted_model {
                    self.model = Some(m);
                    self.terminal = Some("SAT");
                    self.output(false, "probe:sat".into())?;
                }
            }
            ast::Stmt::TryModel { source, range } => {
                let (lo_s, hi_s) = range
                    .split_once("..")
                    .ok_or("Expected LO..HI in try-model")?;
                let lo = self.integer(ctx, lo_s)?;
                if self.stopped {
                    return Ok(());
                }
                let hi = self.integer(ctx, hi_s)?;
                if self.stopped {
                    return Ok(());
                }
                if hi < lo {
                    return Err("Invalid empty range in try-model".into());
                }
                let len = hi
                    .abs_diff(lo)
                    .checked_add(1)
                    .ok_or("try-model range exceeds maximum array length")?;
                if len > memory::MAX_ARRAY_LEN as u64 {
                    return Err("try-model range exceeds maximum array length".into());
                }
                if lo < 0 || hi >= memory::MAX_ARRAY_LEN as i64 {
                    return Err("try-model index out of range".into());
                }
                let mut read_w = Work::new(1 + len);
                if len != self.formula.num_vars as u64 {
                    return Err("Expected one candidate entry per variable".into());
                }
                let mut vals = Vec::with_capacity(len as usize);
                match source {
                    ast::ModelSource::Scratch => {
                        for idx in lo..=hi {
                            vals.push(memory::scratch_get(&self.scratch, idx, &mut read_w)?);
                        }
                    }
                    ast::ModelSource::Table(tname) => {
                        for idx in lo..=hi {
                            vals.push(self.memory.table_get(tname, idx, &mut read_w)?);
                        }
                    }
                }
                self.bill_work(ctx, "try-model:read", read_w);
                if self.stopped {
                    return Ok(());
                }
                let mut check_w = Work::default();
                let (unsat, first_unsat, model_opt) =
                    poly::check_candidate_model(&self.formula, &vals, &mut check_w);
                let mut after = spent;
                after += check_w;
                let cost = after.cost() - spent.cost();
                self.work += check_w;
                self.selector_cache
                    .profile
                    .charge("try-model", &self.owner, cost);
                self.metrics.insert("model_unsat".into(), unsat as f64);
                self.metrics
                    .insert("model_first_unsat".into(), first_unsat as f64);
                if self.check_budget(ctx, &after) {
                    return Ok(());
                }
                if let Some(m) = model_opt {
                    self.model = Some(m);
                    self.terminal = Some("SAT");
                    self.output(true, "try-model".into())?;
                    self.output(false, "try-model:sat".into())?;
                } else {
                    return Err(StepError::Target(
                        "unsat_model",
                        format!(
                            "Candidate model has {unsat} unsatisfied clauses (first cid={first_unsat})"
                        ),
                    ));
                }
            }
            ast::Stmt::Restart => {
                if self.in_probe() {
                    return Err("Cannot restart inside probe { ... }".into());
                }
                self.restart = true;
                self.output(true, "restart".into())?;
                self.output(false, "restart".into())?;
            }
            ast::Stmt::Split(spec) => {
                if self.in_probe() {
                    return Err("Cannot split inside probe { ... }".into());
                }
                let op = spec.op.as_str();
                let after = if let Some(hook) = &spec.after {
                    let (name, args, body) = params::hook_call(hook, ctx.macros)?;
                    let formals = params::hook_formals(ctx.macros, name)?;
                    let payload = name.len().div_ceil(128)
                        + formals
                            .iter()
                            .map(|s| 1 + s.len().div_ceil(128))
                            .sum::<usize>();
                    reserve_slots(self.bulk.held + payload, self.bulk.slots)?;
                    let locals = formals.iter().map(|s| (*s).to_owned()).collect();
                    ctx.macros
                        .compile(name, body, &locals)
                        .map_err(|e| format!("in hook '{name}': {e}"))?;
                    self.bulk.held += payload;
                    let mut values = Vec::new();
                    values
                        .try_reserve_exact(args.len())
                        .map_err(|_| "Capture allocation failed")?;
                    for expr in args {
                        values.push(self.integer(ctx, expr)?.to_string());
                        if self.stopped {
                            return Ok(());
                        }
                    }
                    Some(if values.is_empty() {
                        name.to_owned()
                    } else {
                        format!("{name}({})", values.join(","))
                    })
                } else {
                    None
                };
                if op == "factor" {
                    let name = self.recursive_target(ctx.macros, &spec.target)?;
                    if self.formula.unsat_on_load || self.formula.input_lits() == 0 {
                        self.terminal = Some(if self.formula.unsat_on_load {
                            "UNSAT"
                        } else {
                            "SAT"
                        });
                        return Ok(());
                    }
                    let start = Instant::now();
                    let mut w = Work::default();
                    let compact = spec.first_arg == "compact";
                    let mut parts = self.extra.parts(&self.formula, &mut w);
                    if !parts.is_empty() {
                        if compact {
                            parts = extra::compact(&parts, self.formula.num_vars, &mut w);
                        }
                        // AND group model, copied variable IDs and pending component handles.
                        w.tick((self.formula.num_vars + 1 + parts.len()) as u64);
                    }
                    self.selector_cache.profile.bill(
                        "factor",
                        &self.selector_cache.owner,
                        w,
                        &mut self.selector_cost,
                        false,
                    );
                    self.selectors += start.elapsed();
                    if self.check_budget(ctx, &spent) {
                        return Ok(());
                    }
                    if parts.is_empty() {
                        return Err(StepError::Target(
                            "single_component",
                            "Formula has only one connected component".into(),
                        ));
                    };
                    self.branch = Some(SplitKind::Factor(parts, compact));
                    self.recurse = Some(name.to_string());
                    self.after = after.map(Arc::from);
                    let mut line = format!(
                        "factor {}recurse {name}",
                        if compact { "compact " } else { "" }
                    );
                    if let Some(h) = &self.after {
                        line.push_str(&format!(" after {h}"));
                    }
                    self.output(false, line.clone())?;
                    self.output(true, line)?;
                    return Ok(());
                }
                let cs_is_bound_eo =
                    op == "choicesplit" && self.bindings.get(&spec.first_arg).is_some_and(|b| b.eo);
                let order = if op == "choicesplit" {
                    let valid_sel = cs_is_bound_eo
                        || matches!(
                            parse_selector_token(&spec.first_arg).map(|t| t.0).ok(),
                            Some("@smallest-eo" | "@tightest-eo")
                        );
                    if !valid_sel && self.bindings.contains_key(&spec.first_arg) {
                        return Err(StepError::Target(
                            "non_eo",
                            "choicesplit requires a bound exactly-one group".into(),
                        ));
                    }
                    if spec.pos > 2 || !valid_sel {
                        return Err("choicesplit requires an exactly-one selector or bound exactly-one group".into());
                    }
                    match spec.order_token.as_deref() {
                        None | Some("order=natural") => "natural",
                        Some("order=reverse") => "reverse",
                        Some("order=degree") => "degree",
                        Some("order=least-constraining") => "least-constraining",
                        _ => return Err("Expected choicesplit SELECTOR [order=natural|reverse|degree|least-constraining] recurse NAME".into()),
                    }
                } else {
                    "natural"
                };
                let pre_spec = if op == "cubesplit" {
                    spec.raw_args_pre.replace('|', " | ")
                } else {
                    spec.raw_args_pre.clone()
                };
                let raw_args = if let Some(expr) = &spec.expr_operand {
                    let lit = self.eval_expr_ast(ctx, expr)?;
                    if self.stopped {
                        return Ok(());
                    }
                    if lit == 0 {
                        return Err(StepError::Target(
                            "inactive",
                            "Split expression evaluated to 0".into(),
                        ));
                    }
                    lit.to_string()
                } else {
                    self.resolve_bindings(ctx, &spent, op, &pre_spec)?
                };
                if self.stopped {
                    return Ok(());
                }
                let name = self.recursive_target(ctx.macros, &spec.target)?;
                if self.formula.unsat_on_load || self.formula.input_lits() == 0 {
                    self.terminal = Some(if self.formula.unsat_on_load {
                        "UNSAT"
                    } else {
                        "SAT"
                    });
                    return Ok(());
                }
                if op == "cubesplit" {
                    let trimmed = raw_args.trim();
                    let (cubes, display_arg) = if let Some(rule_name) =
                        trimmed.strip_prefix("@split:").filter(|_| {
                            !trimmed.contains(char::is_whitespace) && !trimmed.contains('|')
                        }) {
                        let start = Instant::now();
                        let rule = SplitRule::parse(rule_name)
                            .map_err(|e| format!("Unknown cubesplit rule '{trimmed}': {e}"))?;
                        let mut w = Work::default();
                        let cubes = metered_split(&self.formula, rule, &mut w);
                        let plan = cubes.into_policy();
                        let count = match &plan {
                            Ok(cs) => cs.len(),
                            Err(xs) => xs.len(),
                        } as u64;
                        w.tick(count);
                        self.selector_cache.profile.bill(
                            trimmed,
                            &self.selector_cache.owner,
                            w,
                            &mut self.selector_cost,
                            false,
                        );
                        self.selectors += start.elapsed();
                        if self.check_budget(ctx, &spent) {
                            return Ok(());
                        }
                        if count == 0 {
                            return Err(StepError::Target(
                                "no_cubes",
                                format!("cubesplit {trimmed} produced no cubes"),
                            ));
                        }
                        (
                            match plan {
                                Ok(cs) => SplitKind::Cubes(cs),
                                Err(xs) => SplitKind::Ms(Arc::new(xs)),
                            },
                            trimmed.to_owned(),
                        )
                    } else {
                        let start = Instant::now();
                        let mut cubes: Vec<Vec<Lit>> = Vec::new();
                        for seg in trimmed.split('|') {
                            let seg = seg.trim();
                            if seg.is_empty() {
                                return Err("Empty cube in cubesplit".into());
                            }
                            let resolved = if seg.contains('@') {
                                self.discovery_limit(ctx, spent.cost());
                                resolve_seq_selectors_cached(
                                    &self.formula,
                                    ctx.config,
                                    op,
                                    seg,
                                    &mut self.selector_cost,
                                    Some(&mut self.selector_cache),
                                )?
                            } else {
                                seg.to_owned()
                            };
                            if self.check_budget(ctx, &spent) {
                                return Ok(());
                            }
                            let lits = parse_lits_in_range(&resolved, self.formula.num_vars)?;
                            cubes.push(lits);
                        }
                        let mut w = Work::default();
                        let ok = poly::verify_cube_cover(&self.formula, &cubes, &mut w)?;
                        self.selector_cache.profile.bill(
                            "cubesplit:verify",
                            &self.selector_cache.owner,
                            w,
                            &mut self.selector_cost,
                            false,
                        );
                        self.selectors += start.elapsed();
                        if self.check_budget(ctx, &spent) {
                            return Ok(());
                        }
                        if !ok {
                            return Err(StepError::Target(
                                "incomplete_cover",
                                "Explicit cubesplit cubes do not form a verified cover of F".into(),
                            ));
                        }
                        let disp = cubes
                            .iter()
                            .map(|c| {
                                c.iter()
                                    .map(|&l| lit_to_dimacs(l).to_string())
                                    .collect::<Vec<_>>()
                                    .join(" ")
                            })
                            .collect::<Vec<_>>()
                            .join(" | ");
                        (SplitKind::Cubes(cubes), disp)
                    };
                    self.branch = Some(cubes);
                    self.recurse = Some(name.to_string());
                    self.after = after.map(Arc::from);
                    let mut line = format!("cubesplit {display_arg} recurse {name}");
                    if let Some(h) = &self.after {
                        line.push_str(&format!(" after {h}"));
                    }
                    self.output(false, line.clone())?;
                    self.output(true, line)?;
                    return Ok(());
                }
                let start = Instant::now();
                self.discovery_limit(ctx, spent.cost());
                let mut arg = resolve_seq_selectors_cached(
                    &self.formula,
                    ctx.config,
                    op,
                    &raw_args,
                    &mut self.selector_cost,
                    Some(&mut self.selector_cache),
                )?;
                if raw_args.contains('@') {
                    self.selectors += start.elapsed();
                    if let Some(reason) = ctx.config.flight.stop(
                        ctx.limit,
                        spent.cost(),
                        ctx.prior.selectors.saturating_add(self.selector_cost),
                    ) {
                        self.stopped = true;
                        self.stop_reason = Some(reason);
                        return Ok(());
                    }
                }
                let kind = match op {
                    "choicesplit" => {
                        let mut choices = if cs_is_bound_eo {
                            let lits = parse_lits_in_range(&arg, self.formula.num_vars)?;
                            let alive = self.validate(&spec.first_arg, &mut Work::default())?;
                            if self.check_budget(ctx, &spent) {
                                return Ok(());
                            }
                            if !alive {
                                return Err(StepError::Target(
                                    "inactive",
                                    "Inactive exactly-one binding".into(),
                                ));
                            }
                            let bound_gen = self.bindings[&spec.first_arg].formula_gen;
                            if bound_gen != self.formula_gen {
                                let mut w = Work::default();
                                let present = clause_present(&self.formula, &lits, &mut w);
                                self.selector_cache.profile.bill(
                                    "choicesplit:verify",
                                    &self.selector_cache.owner,
                                    w,
                                    &mut self.selector_cost,
                                    false,
                                );
                                if self.check_budget(ctx, &spent) {
                                    return Ok(());
                                }
                                if !present {
                                    return Err(StepError::Target(
                                        "non_eo",
                                        "Bound exactly-one clause is no longer present in formula"
                                            .into(),
                                    ));
                                }
                            }
                            lits
                        } else {
                            parse_lits_in_range(&arg, self.formula.num_vars)?
                        };
                        if order != "natural" {
                            let start = Instant::now();
                            let w = adaptive::order(&self.formula, &mut choices, order);
                            self.selector_cache.profile.bill(
                                &format!("order:{order}"),
                                &self.owner,
                                w,
                                &mut self.selector_cost,
                                false,
                            );
                            self.selectors += start.elapsed();
                            if self.check_budget(ctx, &spent) {
                                return Ok(());
                            }
                            arg = choices
                                .iter()
                                .map(|&l| lit_to_dimacs(l).to_string())
                                .collect::<Vec<_>>()
                                .join(" ");
                        }
                        SplitKind::Choice(choices)
                    }
                    "split" if arg == "0" => {
                        return Err(StepError::Target(
                            "inactive",
                            "No active split candidate".into(),
                        ));
                    }
                    "split" => {
                        let lits =
                            checked_assumptions(&self.active_mask(ctx), &arg, &self.formula)?;
                        if lits.len() != 1 {
                            return Err("Expected one split literal".into());
                        }
                        SplitKind::Lit(lits[0])
                    }
                    "eqsplit" => {
                        let vars = parse_active_distinct_vars(
                            &self.active_mask(ctx),
                            &arg,
                            &self.formula,
                            2,
                            Some(2),
                            spec.usage,
                        )?;
                        SplitKind::Eq(vars[0], vars[1])
                    }
                    "xorsplit" => {
                        let vars = parse_active_distinct_vars(
                            &self.active_mask(ctx),
                            &arg,
                            &self.formula,
                            2,
                            None,
                            spec.usage,
                        )?;
                        SplitKind::Xor(vars)
                    }
                    _ => {
                        let lits =
                            checked_assumptions(&self.active_mask(ctx), &arg, &self.formula)?;
                        let mut seen = BTreeSet::new();
                        for &lit in &lits {
                            let v = lit_var(lit);
                            if !seen.insert(v) {
                                return Err(
                                    format!("Expected distinct variables (duplicate {v})").into()
                                );
                            }
                        }
                        SplitKind::Clause(lits)
                    }
                };
                self.branch = Some(kind);
                self.recurse = Some(name.to_string());
                self.after = after.map(Arc::from);
                let mut line = format!("{op} {arg} recurse {name}");
                if let Some(h) = &self.after {
                    line.push_str(&format!(" after {h}"));
                }
                self.output(false, line.clone())?;
                self.output(true, line)?;
            }
            ast::Stmt::Let { name, expr } => {
                let key = expr.strip_prefix('-').unwrap_or(expr);
                let binding = if key.starts_with('@') {
                    if expr.contains(char::is_whitespace) {
                        return Err("Expected single selector token in let NAME = @SEL".into());
                    }
                    let start = Instant::now();
                    self.discovery_limit(ctx, spent.cost());
                    let (sel, rank, neg) = parse_selector_token(expr)?;
                    let mut value = probe_selector(
                        &self.formula,
                        ctx.config,
                        sel,
                        rank,
                        &mut self.selector_cost,
                        Some(&mut self.selector_cache),
                    )?;
                    self.selectors += start.elapsed();
                    if self.check_budget(ctx, &spent) {
                        return Ok(());
                    }
                    if neg {
                        value = match value {
                            Some(SelectorValue::Var(v)) => Some(SelectorValue::Lit(-(v as i64))),
                            Some(SelectorValue::Lit(l)) => Some(SelectorValue::Lit(
                                l.checked_neg().ok_or("Invalid literal negation")?,
                            )),
                            None => None,
                            _ => return Err("Selector negation requires a single literal".into()),
                        };
                    }
                    Binding {
                        value,
                        eo: matches!(sel, "@smallest-eo" | "@tightest-eo") && !neg,
                        formula_gen: self.formula_gen,
                    }
                } else if self.bindings.contains_key(key) {
                    self.read_binding(ctx, &spent, key, key != expr)?
                } else {
                    let spec = self.resolve_bindings(ctx, &spent, "let", expr)?;
                    if self.stopped {
                        return Ok(());
                    }
                    let count = spec.split_whitespace().count();
                    reserve_slots(
                        self.bulk.held + 1 + name.len().div_ceil(128) + count.div_ceil(32),
                        self.bulk.slots,
                    )?;
                    let mut ls = vec![];
                    ls.try_reserve_exact(count)
                        .map_err(|_| "Binding allocation failed")?;
                    for tok in spec.split_whitespace() {
                        let d = tok
                            .parse::<i64>()
                            .map_err(|_| format!("Invalid binding literal '{tok}'"))?;
                        if d == 0
                            || d.unsigned_abs()
                                > self.formula.num_vars.min(i32::MAX as usize) as u64
                        {
                            return Err(format!("Binding literal {d} out of range").into());
                        }
                        ls.push(d);
                    }
                    Binding {
                        value: Some(SelectorValue::Lits(ls)),
                        eo: false,
                        formula_gen: self.formula_gen,
                    }
                };
                if self.stopped {
                    return Ok(());
                }
                let w = Work::new(1 + binding.bytes() / 8);
                self.selector_cache.profile.bill(
                    "let",
                    &self.owner,
                    w,
                    &mut self.selector_cost,
                    false,
                );
                if !self.validated.is_empty() {
                    self.validated.remove(name.as_str());
                    self.control_bill(ctx, "invalidate", 1);
                }
                self.bulk.held = self.bulk.held.max(self.selector_cache.held);
                let extra = binding.slots(name);
                reserve_slots(self.bulk.held + extra, self.bulk.slots)?;
                self.binding_slots += extra;
                if let Some(old) = self.bindings.insert(name.clone(), binding) {
                    self.binding_slots -= old.slots(name);
                }
                self.check_budget(ctx, &spent);
            }
            ast::Stmt::Noop => {}
            ast::Stmt::CallOrPrimitive { op, args, .. } => {
                let start = Instant::now();
                self.discovery_limit(ctx, spent.cost());
                // A recipe names macros and instructions, never literal handles.
                let is_rup_slice = op == "add-clause"
                    && matches!(
                        args.split_whitespace().next(),
                        Some("--rup-scratch" | "--rup-table")
                    );
                let bound_args = if op == "normalize" {
                    if args.contains('@') {
                        return Err("Selectors cannot name normalization steps".into());
                    }
                    args.clone()
                } else if is_rup_slice {
                    args.clone()
                } else {
                    self.resolve_bindings(ctx, &spent, op, args)?
                };
                if self.stopped {
                    return Ok(());
                }
                let expanded = resolve_seq_selectors_cached(
                    &self.formula,
                    ctx.config,
                    op,
                    &bound_args,
                    &mut self.selector_cost,
                    Some(&mut self.selector_cache),
                )?;
                if args.contains('@') {
                    self.selectors += start.elapsed();
                    if let Some(reason) = ctx.config.flight.stop(
                        ctx.limit,
                        spent.cost(),
                        ctx.prior.selectors.saturating_add(self.selector_cost),
                    ) {
                        self.stopped = true;
                        self.stop_reason = Some(reason);
                        return Ok(());
                    }
                }
                let line = format!("{op} {expanded}").trim_end().to_string();
                // Retain a conservative reconstruction allowance for the lifetime
                // of this node, including attempted passes with empty output.
                let undo = match op.as_str() {
                    "assume" => expanded.split_whitespace().count().div_ceil(4),
                    "subst" => 1,
                    "resolve" | "pass" | "fl-local" | "normalize" => {
                        1 + self.formula.num_vars.div_ceil(4)
                            + self.formula.num_clauses().div_ceil(4)
                            + self.formula.input_lits().div_ceil(32)
                    }
                    _ => 0,
                };
                reserve_slots(self.bulk.held + undo, self.bulk.slots)?;
                self.undo_slots += undo;
                self.bulk.held += undo;
                self.output(true, line.clone())?;
                if op == "eval-var" {
                    if self.in_probe() {
                        return Err("Cannot use eval-var inside probe { ... }".into());
                    }
                    let lits =
                        checked_assumptions(&self.active_mask(ctx), &expanded, &self.formula)?;
                    if lits.len() != 1 {
                        return Err("Expected eval-var LITERAL".into());
                    }
                    self.branch = Some(SplitKind::Lit(lits[0]));
                    self.output(false, line)?;
                    return Ok(());
                }
                if op == "assume" {
                    checked_assumptions(&self.active_mask(ctx), &expanded, &self.formula)?;
                    if self.stopped {
                        return Ok(());
                    }
                }
                if matches!(op.as_str(), "measure-cone" | "measure-cut") {
                    let mask = if op == "measure-cut" {
                        Some(self.active_mask(ctx))
                    } else {
                        None
                    };
                    let start = Instant::now();
                    let mut work = Work::default();
                    let f = &self.formula;
                    let scratch = &mut self.selector_cache.scratch;
                    let hit;
                    if op == "measure-cone" {
                        let spec = parse_fl_local_spec(&format!("cone {expanded}"), f.num_vars)?;
                        hit = scratch
                            .cone
                            .as_ref()
                            .is_some_and(|x| x.matches(&spec, &mut work));
                        if !hit {
                            scratch.cone =
                                Some(Arc::new(adaptive::Cone::build(f, &spec, &mut work)));
                        }
                        let cone = scratch.cone.as_ref().unwrap();
                        self.metrics.insert("cone_vars".into(), cone.size as f64);
                        self.metrics
                            .insert("cone_clauses".into(), cone.clauses as f64);
                        self.metrics.insert(
                            "cone_fraction".into(),
                            cone.clauses as f64 / f.num_clauses().max(1) as f64,
                        );
                        work.tick(1 + spec.seeds.len() as u64);
                    } else {
                        let lits = parse_lits_in_range(&expanded, f.num_vars)?;
                        let vars = lits.iter().map(|&l| lit_var(l)).collect::<Vec<_>>();
                        work.tick(1 + vars.len() as u64);
                        hit = scratch.cut.as_ref().is_some_and(|(v, _, _)| *v == vars);
                        if !hit {
                            checked_assumptions(mask.as_deref().unwrap(), &expanded, f)?;
                            let (_, after) = crate::pilot_ops::metered_cut(f, &vars, &mut work);
                            let largest =
                                after.components.iter().map(|c| c.vars).max().unwrap_or(0);
                            work.tick(after.num_components as u64);
                            scratch.cut = Some((vars, after.num_components, largest));
                        }
                        let (_, components, largest) = scratch.cut.as_ref().unwrap();
                        self.metrics
                            .insert("cut_components".into(), *components as f64);
                        self.metrics
                            .insert("cut_largest_component".into(), *largest as f64);
                    }
                    self.selectors += start.elapsed();
                    self.selector_cache.profile.bill(
                        op,
                        &self.owner,
                        work,
                        &mut self.selector_cost,
                        hit,
                    );
                    self.check_budget(ctx, &spent);
                    self.output(false, line)?;
                    return Ok(());
                }
                let is_rup_add = op == "add-clause"
                    && matches!(
                        expanded.split_whitespace().next(),
                        Some("--rup" | "--rup-scratch" | "--rup-table")
                    );
                self.exploratory |= matches!(op.as_str(), "assume" | "subst")
                    || (op == "del-clause" && expanded.split_whitespace().next() != Some("--rup"))
                    || (op == "add-clause" && !is_rup_add);
                let mut probe = None;
                let mut cached = None;
                let mut local = None;
                if op == "fl-local" {
                    let spec = parse_fl_local_spec(&expanded, self.formula.num_vars)?;
                    if spec.mode == FlLocalMode::Cone {
                        if let Some(cone) = &self.selector_cache.scratch.cone {
                            let mut w = Work::default();
                            let hit = cone.matches(&spec, &mut w);
                            if hit {
                                cached = Some(cone.clone());
                            }
                            self.selector_cache.profile.bill(
                                "cone-lookup",
                                &self.owner,
                                w,
                                &mut self.selector_cost,
                                hit,
                            );
                            if self.check_budget(ctx, &spent) {
                                return Ok(());
                            }
                        }
                    }
                    local = Some(spec);
                }
                let mut extra_work = Work::default();
                let mut outcome = if op == "normalize" {
                    let Some(outcome) = self.normalize(ctx, &expanded, spent, depth)? else {
                        return Ok(());
                    };
                    outcome
                } else if op == "sym-break" {
                    let (res, sym_work) = symmetry::apply_with_work(&self.formula, &expanded);
                    match res {
                        Ok(ok) => ok,
                        Err(msg) => {
                            let mut after = spent;
                            after += sym_work;
                            let cost = after.cost() - spent.cost();
                            self.work += sym_work;
                            self.selector_cache
                                .profile
                                .charge("sym-break", &self.owner, cost);
                            return Err(msg);
                        }
                    }
                } else if is_rup_add {
                    let lits = if let Some(rest) = expanded.strip_prefix("--rup-scratch") {
                        let range = rest.trim();
                        let (lo_s, hi_s) = range
                            .split_once("..")
                            .ok_or("Expected add-clause --rup-scratch LO..HI")?;
                        let lo = self.integer(ctx, lo_s)?;
                        if self.stopped {
                            return Ok(());
                        }
                        let hi = self.integer(ctx, hi_s)?;
                        if self.stopped {
                            return Ok(());
                        }
                        if hi < lo {
                            return Err(StepError::Target(
                                "empty_clause",
                                "Empty clause slice".into(),
                            ));
                        }
                        if hi.abs_diff(lo) >= 4096 {
                            return Err("Clause slice exceeds 4096 literals".into());
                        }
                        let mut w = Work::default();
                        let mut out = Vec::new();
                        for idx in lo..=hi {
                            let d = memory::scratch_get(&self.scratch, idx, &mut w)?;
                            if d != 0 {
                                let v = d.unsigned_abs() as usize;
                                if v == 0 || v > self.formula.num_vars {
                                    self.bill_work(ctx, "add-clause:slice", w);
                                    return Err(format!(
                                        "Literal var {v} out of range 1..={}",
                                        self.formula.num_vars
                                    )
                                    .into());
                                }
                                out.push(lit_from_dimacs(d as i32));
                            }
                        }
                        self.bill_work(ctx, "add-clause:slice", w);
                        if self.stopped {
                            return Ok(());
                        }
                        if out.is_empty() {
                            return Err(StepError::Target(
                                "empty_clause",
                                "Empty clause slice".into(),
                            ));
                        }
                        out
                    } else if let Some(rest) = expanded.strip_prefix("--rup-table") {
                        let rest = rest.trim();
                        let (tname, range) = rest
                            .split_once(char::is_whitespace)
                            .ok_or("Expected add-clause --rup-table NAME LO..HI")?;
                        memory::table_name(tname)?;
                        let (lo_s, hi_s) = range
                            .trim()
                            .split_once("..")
                            .ok_or("Expected add-clause --rup-table NAME LO..HI")?;
                        let lo = self.integer(ctx, lo_s)?;
                        if self.stopped {
                            return Ok(());
                        }
                        let hi = self.integer(ctx, hi_s)?;
                        if self.stopped {
                            return Ok(());
                        }
                        if hi < lo {
                            return Err(StepError::Target(
                                "empty_clause",
                                "Empty clause slice".into(),
                            ));
                        }
                        if hi.abs_diff(lo) >= 4096 {
                            return Err("Clause slice exceeds 4096 literals".into());
                        }
                        let mut w = Work::default();
                        let mut out = Vec::new();
                        for idx in lo..=hi {
                            let d = self.memory.table_get(tname, idx, &mut w)?;
                            if d != 0 {
                                let v = d.unsigned_abs() as usize;
                                if v == 0 || v > self.formula.num_vars {
                                    self.bill_work(ctx, "add-clause:slice", w);
                                    return Err(format!(
                                        "Literal var {v} out of range 1..={}",
                                        self.formula.num_vars
                                    )
                                    .into());
                                }
                                out.push(lit_from_dimacs(d as i32));
                            }
                        }
                        self.bill_work(ctx, "add-clause:slice", w);
                        if self.stopped {
                            return Ok(());
                        }
                        if out.is_empty() {
                            return Err(StepError::Target(
                                "empty_clause",
                                "Empty clause slice".into(),
                            ));
                        }
                        out
                    } else {
                        let (_, lit_str) = parse_rup_flag(&expanded);
                        parse_lits_in_range(lit_str, self.formula.num_vars)?
                    };
                    let rup = crate::pilot_ops::strict_rup(&self.formula, &lits);
                    if !rup.is_rup() {
                        let rup_work = rup.move_work(&self.formula, None);
                        let mut after = spent;
                        after += rup_work;
                        let cost = after.cost() - spent.cost();
                        self.work += rup_work;
                        self.selector_cache
                            .profile
                            .charge("add-clause", &self.owner, cost);
                        return Err(StepError::Target(
                            "not_rup",
                            format!(
                                "Clause refused under --rup: probe returned {} (not RUP)",
                                rup.probe_status
                            ),
                        ));
                    }
                    let nf_opt = if rup.status == RupStatus::Tautology {
                        Some(self.formula.clone())
                    } else {
                        add_clause_to_formula(&self.formula, &lits)
                    };
                    match nf_opt {
                        None => SeqStepOutcome::Terminal(
                            "UNSAT",
                            rup.move_work(&self.formula, None),
                            format!("add-clause:{}:unsat", rup.status.as_str()),
                        ),
                        Some(nf) => {
                            let w = rup.move_work(&self.formula, Some(&nf));
                            SeqStepOutcome::Next(
                                nf,
                                w,
                                format!(
                                    "add-clause{}({})",
                                    format_cube(&lits),
                                    rup.status.as_str()
                                ),
                            )
                        }
                    }
                } else if op == "del-clause" && expanded.split_whitespace().next() == Some("--rup")
                {
                    let (_, cid_str) = parse_rup_flag(&expanded);
                    let cid = cid_str
                        .parse::<usize>()
                        .map_err(|_| "Usage in seq: del-clause [--rup] <cid>".to_string())?;
                    let (nf, _, rup) =
                        crate::pilot_ops::delete_mode(&self.formula, cid, false, true)?;
                    if !rup.is_rup() {
                        let rup_work = rup.move_work(&self.formula, None);
                        let mut after = spent;
                        after += rup_work;
                        let cost = after.cost() - spent.cost();
                        self.work += rup_work;
                        self.selector_cache
                            .profile
                            .charge("del-clause", &self.owner, cost);
                        return Err(StepError::Target(
                            "not_rup",
                            format!(
                                "Clause deletion refused under --rup: clause {cid} is not RUP ({})",
                                rup.probe_status
                            ),
                        ));
                    }
                    let w = rup.move_work(&self.formula, Some(&nf));
                    SeqStepOutcome::Next(
                        nf,
                        w,
                        format!("del-clause({cid}:{})", rup.status.as_str()),
                    )
                } else {
                    let attempted = apply_seq_step(
                        &mut extra_work,
                        &self.formula,
                        ctx.frame,
                        ctx.config,
                        op,
                        &expanded,
                        &mut self.undo,
                        &mut self.model,
                        &mut probe,
                        local.as_ref(),
                        cached.as_deref(),
                    );
                    match attempted {
                        Ok(v) => v,
                        Err(steps::SeqFailure::NoMatch(msg)) => {
                            extra_work += transform_work(&self.formula, None);
                            self.bill_work(ctx, op, extra_work);
                            return Err(steps::SeqFailure::NoMatch(msg).into());
                        }
                        Err(err) => return Err(err.into()),
                    }
                };
                let mut unchanged = probe.as_ref().is_some_and(|s| s.unchanged);
                if self.convergence_depth > 0 && !unchanged {
                    if let SeqStepOutcome::Next(f, _, _) = &outcome {
                        let a = &self.formula;
                        extra_work.tick(1);
                        let same_shape = a.num_vars == f.num_vars
                            && a.unsat_on_load == f.unsat_on_load
                            && a.clause_offs.len() == f.clause_offs.len()
                            && a.unit_lits.len() == f.unit_lits.len()
                            && a.lit_slab.len() == f.lit_slab.len();
                        unchanged = same_shape && {
                            extra_work.tick(
                                (a.clause_offs.len() + a.unit_lits.len() + a.lit_slab.len()) as u64,
                            );
                            a.clause_offs == f.clause_offs
                                && a.unit_lits == f.unit_lits
                                && a.lit_slab == f.lit_slab
                        };
                        if op == "normalize" {
                            self.bill_work(ctx, "convergence", std::mem::take(&mut extra_work));
                        }
                    }
                }
                match &mut outcome {
                    SeqStepOutcome::Next(_, w, _) | SeqStepOutcome::Terminal(_, w, _) => {
                        *w += extra_work
                    }
                }
                let (delta, remaining, label) = match &outcome {
                    SeqStepOutcome::Next(f, w, label) => (*w, f.input_lits(), label),
                    SeqStepOutcome::Terminal(_, w, label) => (*w, 0, label),
                };
                let mut after = spent;
                after += delta;
                let cost = after.cost() - spent.cost();
                let name = match op.as_str() {
                    "pass" => label.as_str(),
                    "fl-local" => {
                        if probe.as_ref().unwrap().mode == "cone" {
                            "fl-local:cone"
                        } else {
                            "fl-local:cands"
                        }
                    }
                    _ => op,
                };
                let profile = &mut self.selector_cache.profile;
                if op != "normalize" {
                    profile.charge(name, &self.owner, cost);
                }
                if let Some(st) = probe {
                    let sample = adaptive::Sample {
                        conflicts: st.failed as u64,
                        forced: st.units as u64,
                        cost: cost,
                        removed: self.formula.input_lits().saturating_sub(remaining) as u64,
                    };
                    // History is part of this atomic probe. If the probe
                    // itself crossed a cap, retain the responsible charge.
                    let probe_crossed = ctx
                        .config
                        .flight
                        .stop(
                            ctx.limit,
                            after.cost(),
                            ctx.prior.selectors.saturating_add(self.selector_cost),
                        )
                        .is_some();
                    let w = self.probes.push(sample);
                    profile.bill(
                        "probe-history",
                        &self.owner,
                        w,
                        &mut self.selector_cost,
                        false,
                    );
                    if probe_crossed {
                        profile.last = name.into();
                        profile.last_cost = cost;
                    }
                    for (key, v) in [
                        ("probe_cost", cost),
                        ("probe_selected", st.cands_selected as u64),
                        ("probe_candidates", st.cands_probed as u64),
                        ("probe_polarities", st.polarities_probed as u64),
                        ("probe_forced", st.units as u64),
                        ("probe_conflicts", st.failed as u64),
                        ("probe_equivs", st.equivs as u64),
                        ("probe_bins", st.materialized_bins as u64),
                        ("probe_transient_bins", st.transient_bins as u64),
                        ("probe_published_bins", st.published_bins as u64),
                        (
                            "probe_lits_removed",
                            self.formula.input_lits().saturating_sub(remaining) as u64,
                        ),
                    ] {
                        self.metrics.insert(key.into(), v as f64);
                        *profile.probes.entry(key.into()).or_default() += v;
                    }
                }
                match outcome {
                    SeqStepOutcome::Next(f, w, label) => {
                        if op == "pass" || op == "normalize" {
                            self.removed +=
                                self.formula.input_lits().saturating_sub(f.input_lits());
                        }
                        self.formula = f;
                        if !unchanged {
                            self.formula_gen += 1;
                            self.extra = Default::default();
                            self.occ_cache = None;
                            if !self.validated.is_empty() {
                                let n = self.validated.len() as u64;
                                self.validated.clear();
                                self.selector_cache.profile.bill(
                                    "invalidate",
                                    &self.owner,
                                    Work::new(n),
                                    &mut self.selector_cost,
                                    false,
                                );
                            }
                            self.selector_cache.values.clear();
                            self.selector_cache.slots = 0;
                            self.selector_cache.scratch = Default::default();
                        }
                        self.work += w;
                        self.output(false, label)?;
                    }
                    SeqStepOutcome::Terminal(v, w, label) => {
                        if op == "pass" || op == "normalize" {
                            self.removed += self.formula.input_lits();
                        }
                        self.terminal = Some(v);
                        self.work += w;
                        self.output(false, label)?;
                    }
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum CmpOp {
    Lt,
    Gt,
    Le,
    Ge,
    Eq,
    Ne,
}

#[derive(Clone, Debug)]
pub(super) enum Number {
    Value(f64),
    Metric(String),
    Binary(char, usize, usize),
    Code(Arc<[Number]>),
}
fn numeric_binary(op: char, a: f64, b: f64) -> Result<f64, String> {
    if matches!(op, '/' | '%') && b == 0. {
        return Err("Division by zero in Pilot condition".into());
    }
    let v = match op {
        '+' => a + b,
        '-' => a - b,
        '*' => a * b,
        '/' => a / b,
        '%' => a % b,
        '&' | '|' | '^' | 'L' | 'R' => {
            if a.fract() != 0. || b.fract() != 0. {
                return Err("Bitwise operators require integer operands".into());
            }
            let ai = a as i64;
            let bi = b as i64;
            let res = match op {
                '&' => ai & bi,
                '|' => ai | bi,
                '^' => ai ^ bi,
                'L' => {
                    if !(0..=63).contains(&bi) {
                        return Err("Shift count must be in 0..=63".into());
                    }
                    ai.wrapping_shl(bi as u32)
                }
                _ => {
                    if !(0..=63).contains(&bi) {
                        return Err("Shift count must be in 0..=63".into());
                    }
                    ai.wrapping_shr(bi as u32)
                }
            };
            if res.unsigned_abs() > 1u64 << 53 {
                return Err("Integer outside exact guard range".into());
            }
            res as f64
        }
        _ => unreachable!(),
    };
    if !v.is_finite() {
        return Err("Non-finite Pilot arithmetic".into());
    }
    Ok(v)
}

#[derive(Clone, Debug)]
pub(super) enum CondExpr {
    Compare { lhs: Number, op: CmpOp, rhs: Number },
    Has { sel: String, rank: usize },
    Active { target: String },
    AtMost(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Code(Arc<[CondExpr]>),
}

// Evaluate arithmetic and Boolean structure consistently across policy and normalization.
fn eval_number_with<S, E>(
    n: &Number,
    state: &mut S,
    metric: &mut impl FnMut(&mut S, &str) -> Result<f64, E>,
    binary_tick: &mut impl FnMut(&mut S),
    map_err: impl Fn(String) -> E + Copy,
) -> Result<f64, E> {
    let code = match n {
        Number::Code(c) => c.as_ref(),
        _ => std::slice::from_ref(n),
    };
    let mut todo = vec![(code.len() - 1, false)];
    let mut values = Vec::new();
    while let Some((id, apply)) = todo.pop() {
        match &code[id] {
            Number::Value(x) => values.push(*x),
            Number::Metric(m) => values.push(metric(state, m)?),
            Number::Binary(op, a, b) => {
                if apply {
                    let y = values.pop().unwrap();
                    let x = values.pop().unwrap();
                    values.push(numeric_binary(*op, x, y).map_err(map_err)?)
                } else {
                    binary_tick(state);
                    todo.extend([(id, true), (*b, false), (*a, false)])
                }
            }
            Number::Code(_) => unreachable!(),
        }
    }
    Ok(values[0])
}

pub(super) fn eval_number<E>(
    n: &Number,
    mut metric: impl FnMut(&str) -> Result<f64, E>,
    map_err: impl Fn(String) -> E + Copy,
) -> Result<f64, E> {
    eval_number_with(n, &mut (), &mut |_, m| metric(m), &mut |_| {}, map_err)
}

fn eval_cond_with<S, E>(
    c: &CondExpr,
    state: &mut S,
    leaf: &mut impl FnMut(&mut S, &CondExpr) -> Result<bool, E>,
    stopped: &impl Fn(&S) -> bool,
    short: &mut impl FnMut(&mut S, &str),
) -> Result<bool, E> {
    let code = match c {
        CondExpr::Code(v) => v.as_ref(),
        _ => std::slice::from_ref(c),
    };
    // Keep short guard traversals on stack. Each pending entry is
    // associated with a different node in the compiled condition tree.
    let mut small = [(0, false); 16];
    let mut heap;
    let todo = if code.len() <= small.len() {
        &mut small[..]
    } else {
        heap = vec![(0, false); code.len()];
        &mut heap[..]
    };
    todo[0] = (code.len() - 1, false);
    let mut len = 1;
    let mut result = false;
    while len > 0 {
        len -= 1;
        let (i, after) = todo[len];
        if stopped(state) {
            return Ok(false);
        }
        match &code[i] {
            CondExpr::Not(a) if !after => {
                todo[len] = (i, true);
                todo[len + 1] = (*a, false);
                len += 2;
            }
            CondExpr::Not(_) => result = !result,
            CondExpr::And(a, _) | CondExpr::Or(a, _) if !after => {
                todo[len] = (i, true);
                todo[len + 1] = (*a, false);
                len += 2;
            }
            CondExpr::And(_, _) if !result => short(state, "and"),
            CondExpr::Or(_, _) if result => short(state, "or"),
            CondExpr::And(_, b) | CondExpr::Or(_, b) => {
                todo[len] = (*b, false);
                len += 1;
            }
            e => result = leaf(state, e)?,
        }
    }
    Ok(result)
}

pub(super) fn eval_cond_tree<E>(
    c: &CondExpr,
    eval_leaf: &mut impl FnMut(&CondExpr) -> Result<bool, E>,
) -> Result<bool, E> {
    eval_cond_with(
        c,
        &mut (),
        &mut |_, c| eval_leaf(c),
        &|_| false,
        &mut |_, _| {},
    )
}

// Match Formula::active_vars, including pending units. Charge only visited literals.
fn active_at_most(f: &Formula, k: usize, w: &mut Work) -> bool {
    w.tick(1);
    f.num_vars <= k || active_count(f, Some(k), w) <= k
}
fn active_count(f: &Formula, bound: Option<usize>, w: &mut Work) -> usize {
    let mut seen = vec![false; f.num_vars + 1];
    w.tick(seen.len() as u64);
    let mut count = 0;
    for &lit in f.unit_lits.iter().chain(&f.lit_slab) {
        if crate::lit::mark_active(lit, &mut seen, w) {
            count += 1;
            if let Some(k) = bound {
                if count > k {
                    break;
                }
            }
        }
    }
    count
}

fn tokenize_cond(words: &[&str]) -> Vec<String> {
    let mut out = Vec::with_capacity(words.len() + 4);
    for &w in words {
        let mut cur = w;
        while !cur.is_empty() {
            if let Some(rest) = cur.strip_prefix('(') {
                out.push("(".into());
                cur = rest;
                continue;
            }
            if cur == "!has" {
                out.push("!".into());
                out.push("has".into());
                break;
            }
            if cur.starts_with("!(") {
                out.push("!".into());
                out.push("(".into());
                cur = &cur[2..];
                continue;
            }
            if cur.starts_with('!') && !cur.starts_with("!=") && cur.len() > 1 {
                out.push("!".into());
                cur = &cur[1..];
                continue;
            }
            // Keep reduction prefixes and optional ranks together inside guards.
            if cur.starts_with(">>/")
                || cur.starts_with("<</")
                || cur.starts_with(">/")
                || cur.starts_with("</")
            {
                let end = cur.find(['[', '(']).unwrap_or(cur.len());
                out.push(cur[..end].into());
                cur = &cur[end..];
                continue;
            }
            if let Some(idx) = cur.find(['(', ')', '[', ']', '<', '>', '=', '!']) {
                if idx > 0 {
                    out.push(cur[..idx].into());
                }
                let rest = &cur[idx..];
                let width = if matches!(
                    rest.as_bytes().get(..2),
                    Some(b"<=" | b">=" | b"==" | b"!=" | b"<<" | b">>" | b"=>")
                ) {
                    2
                } else {
                    1
                };
                out.push(rest[..width].into());
                cur = &rest[width..];
            } else {
                out.push(cur.into());
                break;
            }
        }
    }
    out
}

fn is_known_metric(metric: &str) -> bool {
    normal::known(metric)
        || matches!(
            metric,
            "big_dual"
                | "big_acyclic"
                | "recent_probe_calls"
                | "recent_probe_cost"
                | "recent_probe_forced"
                | "recent_probe_conflicts"
                | "recent_probe_lits_removed"
                | "probe_candidates"
                | "probe_polarities"
                | "probe_forced"
                | "probe_conflicts"
                | "probe_bins"
                | "probe_cost"
                | "probe_lits_removed"
                | "probe_equivs"
                | "probe_selected"
                | "probe_transient_bins"
                | "probe_published_bins"
                | "probe_status"
                | "probe_lits_after"
                | "probe_m_after"
                | "probe_m2_after"
                | "probe_n_after"
                | "model_unsat"
                | "model_first_unsat"
                | "cone_vars"
                | "cone_clauses"
                | "cone_fraction"
                | "cut_components"
                | "cut_largest_component"
                | "remaining_total_cost"
                | "selector_fraction"
                | "selector_cost"
                | "solver_cost"
                | "total_cost"
                | "policy_nodes"
                | "recent_conflict_rate"
                | "recent_samples"
                | "depth"
                | "n"
                | "m"
                | "m2"
                | "m3"
                | "m4"
                | "lits"
                | "max_len"
                | "avg_len"
                | "a_tot"
                | "a2"
                | "fss_deficit"
                | "m2_eff"
                | "fl_gate"
        )
}

fn is_dsl_fn_name(name: &str) -> bool {
    control::identifier(name)
        && !matches!(name, "misses" | "fallback_rate")
        && !name.starts_with("recent_scc_")
}

fn is_dsl_metric_expr(m: &str) -> bool {
    if matches!(
        m,
        "num_vars"
            | "clause_count"
            | "unit_count"
            | "remaining_control_fuel"
            | "remaining_live_slots"
            | "used_live_slots"
            | "remaining_compute_fuel"
            | "candidate_unsat"
            | "component_count"
            | "largest_component_n"
            | "largest_component_lits"
            | "scratch_len"
            | "is_2sat"
            | "is_horn"
            | "components"
    ) {
        return true;
    }
    if m.contains('[') {
        return true;
    }
    if let Some((head, _)) = m.split_once('(') {
        return head == "get" || is_dsl_fn_name(head) || control::reduction_name(head);
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn eval_metric_fields(
    ctx: &Context,
    formula: &Formula,
    metrics: &BTreeMap<String, f64>,
    scc_history: &adaptive::Window,
    probes: &adaptive::Window,
    rows: &BTreeMap<String, flight::Counter>,
    prog_work: Work,
    prog_selector_cost: u64,
    metric: &str,
    bill: &mut Work,
    extended: bool,
) -> f64 {
    let count_key = |key: &str, w: &mut Work| -> u64 {
        w.tick(1);
        let now = rows.get(key).map_or(0, |row| {
            if key.starts_with('@') {
                row.misses
            } else {
                row.calls
            }
        });
        now.saturating_add(ctx.prior.counts.get(key).copied().unwrap_or(0))
    };
    if let Some(key) = metric.strip_prefix("misses:") {
        return count_key(key, bill) as f64;
    }
    if let Some(owner) = metric.strip_prefix("fallback_rate:") {
        let tries = count_key(&format!("attempt:{owner}"), bill);
        let hits = count_key(&format!("recovered:{owner}"), bill);
        bill.tick(1);
        return hits as f64 * 100. / tries.max(1) as f64;
    }
    if matches!(metric, "big_dual" | "big_acyclic") {
        return normal::operand(metric, formula, metrics, scc_history, bill);
    }
    if normal::known(metric) {
        return normal::read(metric, metrics, scc_history, bill);
    }
    if metric.starts_with("recent_probe_") {
        return probes.metric(metric, bill);
    }
    if let Some(v) = metrics.get(metric) {
        return *v;
    }
    if metric.starts_with("probe_")
        || metric.starts_with("model_")
        || metric.starts_with("cone_")
        || metric.starts_with("cut_")
    {
        return 0.0;
    }
    let mut work = ctx.prior.work;
    work += prog_work;
    let selectors = ctx.prior.selectors.saturating_add(prog_selector_cost);
    let total = work.cost().saturating_add(selectors);
    match metric {
        "remaining_total_cost" => {
            let (limit, used) = (ctx.config.flight.budget(ctx.limit), total);
            // Computing the remaining budget takes a subtraction.
            bill.tick(1);
            limit.map_or(u64::MAX, |cap| cap.saturating_sub(used)) as f64
        }
        "selector_fraction" => selectors as f64 / total.max(1) as f64,
        "selector_cost" => selectors as f64,
        "solver_cost" => work.cost() as f64,
        "total_cost" => total as f64,
        "policy_nodes" => ctx.prior.nodes as f64,
        "recent_conflict_rate" => {
            ctx.prior.bits.count_ones() as f64 / ctx.prior.samples.max(1) as f64
        }
        "recent_samples" => ctx.prior.samples as f64,
        "depth" => ctx.frame.depth as f64,
        _ => {
            let f = formula;
            // Constant-time properties do not construct a FormulaSnap.
            if metric == "m" {
                return (f.num_clauses() + f.unit_lits.len()) as f64;
            }
            if metric == "lits" {
                return f.input_lits() as f64;
            }
            if metric == "avg_len" {
                let clauses = f.num_clauses() + f.unit_lits.len();
                bill.tick(1);
                return if clauses > 0 {
                    f.input_lits() as f64 / clauses as f64
                } else {
                    0.0
                };
            }
            if metric == "n" {
                return active_count(f, None, bill) as f64;
            }
            if matches!(metric, "m2" | "m3" | "m4" | "max_len") {
                // Clause-header-only scans (parity with normalization `m2`).
                let count = f.num_clauses();
                bill.tick(count.max(1) as u64);
                let mut acc = 0usize;
                if metric == "max_len" && !f.unit_lits.is_empty() {
                    acc = 1;
                }
                for cid in 0..count {
                    let len = f.clause(cid).len();
                    match metric {
                        "m2" if len == 2 => acc += 1,
                        "m3" if len >= 3 => acc += 1,
                        "m4" if len >= 4 => acc += 1,
                        "max_len" => {
                            if len > acc {
                                acc = len;
                            }
                        }
                        _ => {}
                    }
                }
                return acc as f64;
            }
            if extended {
                *bill += transform_work(f, None);
                bill.tick((f.num_vars + f.num_clauses() + 1) as u64);
            }
            let (_, density, a2, deficit, open, effective) = if matches!(
                metric,
                "m2_eff" | "fl_gate" | "fss_deficit" | "a2" | "a_tot"
            ) {
                if extended {
                    *bill += transform_work(f, None);
                    bill.tick((f.num_vars + f.num_clauses() + f.input_lits() + 1) as u64);
                }
                formula_metrics(f, ctx.config.fl_fss_reach, ctx.config.fl_fss_metric)
            } else {
                (FormulaSnap::of(f), 0., 0., 0., false, 0.)
            };
            match metric {
                "a_tot" => density,
                "a2" => a2,
                "fss_deficit" => deficit,
                "m2_eff" => effective,
                "fl_gate" => u8::from(open) as f64,
                _ => unreachable!("validated metric"),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_exact_int_metric(
    ctx: &Context,
    formula: &Formula,
    metrics: &BTreeMap<String, f64>,
    scc_history: &adaptive::Window,
    probes: &adaptive::Window,
    rows: &BTreeMap<String, flight::Counter>,
    prog_work: Work,
    prog_selector_cost: u64,
    graph_node: u64,
    graph_cost: u64,
    word: &str,
    w: &mut Work,
) -> Result<i64, String> {
    let base = word.split('(').next().unwrap_or(word);
    if !is_known_metric(word) && !(word.starts_with("recent_scc_") && normal::known(base)) {
        return Err(format!("Unknown Pilot metric '{word}'"));
    }
    normal::require(word, metrics)?;
    let value = if word == "nodes_since_scc" {
        w.tick(1);
        ctx.prior.nodes.saturating_sub(graph_node) as f64
    } else if word == "cost_since_scc" {
        let mut work = ctx.prior.work;
        work += prog_work;
        w.tick(1);
        work.cost()
            .saturating_add(ctx.prior.selectors)
            .saturating_add(prog_selector_cost)
            .saturating_sub(graph_cost) as f64
    } else {
        eval_metric_fields(
            ctx,
            formula,
            metrics,
            scc_history,
            probes,
            rows,
            prog_work,
            prog_selector_cost,
            word,
            w,
            true,
        )
    };
    if !value.is_finite() || value.fract() != 0. || value.abs() >= 9007199254740992. {
        return Err(format!("Metric {word} is not an exact safe integer"));
    }
    Ok(value as i64)
}

struct CondParser<'a> {
    numeric_groups: Vec<bool>,
    tokens: Vec<String>,
    pos: usize,
    locals: &'a BTreeSet<String>,
}

impl CondParser<'_> {
    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Option<&str> {
        let tok = self.tokens.get(self.pos).map(String::as_str)?;
        self.pos += 1;
        Some(tok)
    }

    fn parse_call_args(&mut self, missing_err: &str) -> Result<String, String> {
        let mut inner = String::new();
        let mut level = 0usize;
        loop {
            let part = self.next().ok_or(missing_err)?;
            match part {
                "(" => level += 1,
                ")" if level == 0 => break,
                ")" => level -= 1,
                _ => (),
            }
            if !inner.is_empty()
                && !inner.ends_with('(')
                && !inner.ends_with('[')
                && !matches!(part, "(" | ")" | "[" | "]" | ",")
            {
                inner.push(' ');
            }
            inner.push_str(part);
        }
        Ok(inner)
    }

    fn parse_bracket_args(&mut self, missing_err: &str) -> Result<String, String> {
        let mut inner = String::new();
        let mut level = 0usize;
        loop {
            let part = self.next().ok_or(missing_err)?;
            match part {
                "[" => level += 1,
                "]" if level == 0 => break,
                "]" => level -= 1,
                _ => (),
            }
            if !inner.is_empty()
                && !inner.ends_with('(')
                && !inner.ends_with('[')
                && !matches!(part, "(" | ")" | "[" | "]" | ",")
            {
                inner.push(' ');
            }
            inner.push_str(part);
        }
        Ok(inner)
    }

    fn boolean(&mut self) -> Result<CondExpr, String> {
        enum Task {
            Parse(u8),
            More(u8),
            Close,
            Negate,
            Combine(bool, usize),
        }
        use Task::*;
        let mut todo = vec![Parse(0)];
        let mut code = vec![];
        while let Some(task) = todo.pop() {
            let last = code.len().saturating_sub(1);
            match task {
                Parse(min) => {
                    todo.push(More(min));
                    match self.peek() {
                        Some("not" | "!") => {
                            self.next();
                            todo.extend([Negate, Parse(3)])
                        }
                        Some("(") if !self.numeric_group() => {
                            self.next();
                            todo.extend([Close, Parse(0)])
                        }
                        _ => code.push(self.parse_primary()?),
                    }
                }
                Close => {
                    if self.next() != Some(")") {
                        return Err("Expected closing ')' in condition".into());
                    }
                }
                Negate => code.push(CondExpr::Not(last)),
                More(min) => {
                    let power = match self.peek() {
                        Some("or") => 1,
                        Some("and") => 2,
                        _ => continue,
                    };
                    if power >= min {
                        self.next();
                        todo.extend([More(min), Combine(power == 2, last), Parse(power + 1)])
                    }
                }
                Combine(and, left) => code.push(if and {
                    CondExpr::And(left, last)
                } else {
                    CondExpr::Or(left, last)
                }),
            }
        }
        Ok(if code.len() == 1 {
            code.pop().unwrap()
        } else {
            CondExpr::Code(code.into())
        })
    }

    // A parenthesized numeric operand must be followed by arithmetic or a comparator.
    fn numeric_group(&self) -> bool {
        self.numeric_groups[self.pos]
    }
    fn number(&mut self) -> Result<Number, String> {
        enum Task {
            Parse(u8),
            More(u8),
            Close,
            Combine(char, usize),
        }
        use Task::*;
        let mut todo = vec![Parse(0)];
        let mut code = vec![];
        while let Some(task) = todo.pop() {
            let last = code.len().saturating_sub(1);
            match task {
                Parse(min) => {
                    todo.push(More(min));
                    match self.peek() {
                        Some("(") => {
                            self.next();
                            todo.extend([Close, Parse(0)])
                        }
                        Some("-") => {
                            self.next();
                            todo.extend([Combine('-', code.len()), Parse(7)]);
                            code.push(Number::Value(0.))
                        }
                        _ => code.push(self.atom()?),
                    }
                }
                Close => {
                    if self.next() != Some(")") {
                        return Err("Expected ')' in arithmetic".into());
                    }
                }
                Combine(op, left) => code.push(Number::Binary(op, left, last)),
                More(min) => {
                    let (power, op) = match self.peek() {
                        Some("|") => (1, '|'),
                        Some("^") => (2, '^'),
                        Some("&") => (3, '&'),
                        Some("<<") => (4, 'L'),
                        Some(">>") => (4, 'R'),
                        Some("+") => (5, '+'),
                        Some("-") => (5, '-'),
                        Some("*") => (6, '*'),
                        Some("/") => (6, '/'),
                        Some("%") => (6, '%'),
                        _ => continue,
                    };
                    if power >= min {
                        self.next();
                        todo.extend([More(min), Combine(op, last), Parse(power + 1)])
                    }
                }
            }
        }
        Ok(if code.len() == 1 {
            code.pop().unwrap()
        } else {
            Number::Code(code.into())
        })
    }
    fn atom(&mut self) -> Result<Number, String> {
        let metric = self.next().ok_or("Expected numeric operand")?.to_owned();
        Ok(match metric.as_str() {
            name if name.starts_with("recent_scc_")
                && normal::known(name)
                && self.peek() == Some("(") =>
            {
                self.next();
                let k = self
                    .next()
                    .and_then(|s| s.parse::<usize>().ok())
                    .filter(|k| (1..=32).contains(k))
                    .ok_or("Expected SCC history window of 1..32 attempts")?;
                if self.next() != Some(")") {
                    return Err("Expected ')' after SCC window".into());
                }
                Number::Metric(format!("{name}({k})"))
            }
            "get" => {
                if self.next() != Some("(") {
                    return Err("Expected get(scope.name)".into());
                }
                let key = self.parse_call_args("Missing register parenthesis")?;
                let full = format!("get({key})");
                if key.contains(',') {
                    control::validate_expr(&full, self.locals, &mut is_known_metric)?;
                } else {
                    memory::key(&key)?;
                }
                Number::Metric(full)
            }
            name if (matches!(name, "scratch" | "path" | "search")
                || name.starts_with("table."))
                && self.peek() == Some("[") =>
            {
                self.next();
                let inner = self.parse_bracket_args("Missing ']' in array index")?;
                let full = format!("{name}[{inner}]");
                control::validate_expr(&full, self.locals, &mut is_known_metric)?;
                Number::Metric(full)
            }
            name if control::reduction_name(name) && matches!(self.peek(), Some("[" | "(")) => {
                let mut full = name.to_owned();
                if self.peek() == Some("[") {
                    self.next();
                    let domain = self.parse_bracket_args("Missing ']' in reduction domain")?;
                    full.push_str(&format!("[{domain}]"));
                }
                if self.next() != Some("(") {
                    return Err("Expected reduction body".into());
                }
                let body = self.parse_call_args("Missing ')' in reduction")?;
                full.push_str(&format!("({body})"));
                control::validate_expr(&full, self.locals, &mut is_known_metric)?;
                Number::Metric(full)
            }
            name if is_dsl_fn_name(name) && self.peek() == Some("(") => {
                self.next();
                let inner = self.parse_call_args("Missing ')' in function call")?;
                let full = format!("{name}({inner})");
                control::validate_expr(&full, self.locals, &mut is_known_metric)?;
                Number::Metric(full)
            }
            "is_node"
            | "is_probe"
            | "is_hook"
            | "num_vars"
            | "clause_count"
            | "unit_count"
            | "remaining_control_fuel"
            | "remaining_live_slots"
            | "used_live_slots"
            | "remaining_compute_fuel"
            | "candidate_unsat"
            | "component_count"
            | "largest_component_n"
            | "largest_component_lits"
            | "scratch_len"
            | "is_2sat"
            | "is_horn"
            | "components" => Number::Metric(metric),
            name if memory::feedback(name) => Number::Metric(name.into()),
            "misses" | "fallback_rate" => {
                if self.next() != Some("(") {
                    return Err("Expected counter argument".into());
                }
                let key = self.next().ok_or("Missing counter argument")?.to_owned();
                if self.next() != Some(")") {
                    return Err("Expected ')' after counter".into());
                }
                if metric == "misses" {
                    let (sel, rank, _) = parse_selector_token(&key)?;
                    Number::Metric(format!("misses:{sel}#{rank}"))
                } else {
                    if !control::identifier(&key.replace('-', "_")) {
                        return Err("Expected macro name or root".into());
                    }
                    Number::Metric(format!("fallback_rate:{key}"))
                }
            }
            _ => {
                if let Ok(v) = metric.parse::<f64>() {
                    if !v.is_finite() {
                        return Err("Invalid threshold".into());
                    }
                    Number::Value(v)
                } else if self.locals.contains(&metric) || is_known_metric(&metric) {
                    Number::Metric(metric)
                } else {
                    return Err(format!("Unknown Pilot metric '{metric}'"));
                }
            }
        })
    }
    fn parse_primary(&mut self) -> Result<CondExpr, String> {
        match self.peek() {
            Some("has") => {
                self.next();
                let tok = self
                    .next()
                    .ok_or_else(|| "Expected @SELECTOR after 'has'".to_string())?;
                let (sel, rank, neg) = parse_selector_token(tok)?;
                if neg {
                    return Err("Selector negation is not allowed in has @SELECTOR".into());
                }
                Ok(CondExpr::Has {
                    sel: sel.to_string(),
                    rank,
                })
            }
            Some("active-at-most") => {
                self.next();
                Ok(CondExpr::AtMost(
                    self.next()
                        .and_then(|s| s.parse().ok())
                        .ok_or("Expected nonnegative active variable bound")?,
                ))
            }
            Some("active") => {
                self.next();
                let tok = self.next().ok_or_else(|| {
                    "Expected binding name or variable ID after 'active'".to_string()
                })?;
                Ok(CondExpr::Active {
                    target: tok.to_string(),
                })
            }
            Some(_) => {
                let lhs = self.number()?;
                let op_str = self
                    .next()
                    .ok_or_else(|| "Expected comparison operator".to_string())?
                    .to_string();
                let op = match op_str.as_str() {
                    "<" => CmpOp::Lt,
                    ">" => CmpOp::Gt,
                    "<=" => CmpOp::Le,
                    ">=" => CmpOp::Ge,
                    "==" => CmpOp::Eq,
                    "!=" => CmpOp::Ne,
                    _ => return Err(format!("Unknown comparison '{op_str}'")),
                };
                let rhs = if matches!(&lhs, Number::Metric(m) if m=="fl_gate")
                    && matches!(self.peek(), Some("OPEN" | "CLOSED"))
                {
                    Number::Value(if self.next() == Some("OPEN") {
                        1.0
                    } else {
                        0.0
                    })
                } else {
                    self.number()?
                };
                Ok(CondExpr::Compare { lhs, op, rhs })
            }
            None => Err("Unexpected end of condition".into()),
        }
    }
}

fn parse_cond_expr(words: &[&str]) -> Result<CondExpr, String> {
    parse_cond_expr_with_locals(words, &BTreeSet::new())
}

fn parse_cond_expr_with_locals(
    words: &[&str],
    locals: &BTreeSet<String>,
) -> Result<CondExpr, String> {
    let tokens = tokenize_cond(words);
    if tokens.len() > 262_144 {
        return Err(format!(
            "Condition requested {} tokens, available 262144",
            tokens.len()
        ));
    }
    if tokens.is_empty() {
        return Err("Expected condition before 'then'".into());
    }
    // Pair groups once. Re-scanning each suffix is quadratic on nested conditions.
    let mut numeric_groups = vec![false; tokens.len()];
    let mut openings = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        match t.as_str() {
            "(" => openings.push(i),
            ")" => {
                if let Some(start) = openings.pop() {
                    numeric_groups[start] = tokens.get(i + 1).is_some_and(|t| {
                        matches!(
                            t.as_str(),
                            "+" | "-"
                                | "*"
                                | "/"
                                | "%"
                                | "&"
                                | "|"
                                | "^"
                                | "<<"
                                | ">>"
                                | "<"
                                | "<="
                                | "=="
                                | "!="
                                | ">"
                                | ">="
                        )
                    });
                }
            }
            _ => {}
        }
    }
    let mut parser = CondParser {
        numeric_groups,
        tokens,
        pos: 0,
        locals,
    };
    let expr = parser.boolean()?;
    if let Some(extra) = parser.peek() {
        return Err(format!("Unexpected token '{extra}' in condition"));
    }
    Ok(expr)
}

pub(super) fn regular_ops(macros: &Macros, root: &str) -> Result<Vec<String>, String> {
    let mut ops = Vec::new();
    for (name, body) in &macros.definitions {
        let (_, params) = params::signature(name)?;
        let locals = params.into_iter().map(str::to_owned).collect();
        let code = macros.compile(name, body, &locals)?;
        ops.extend(code.iter().flatten().map(|s| s.operation().to_owned()));
    }
    let code = ast::parse_sequence(root, &Default::default(), false)?;
    ops.extend(code.iter().flatten().map(|s| s.operation().to_owned()));
    Ok(ops)
}

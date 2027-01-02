//! Bounded, closed Pilot sublanguage for evolutionary policy synthesis.
//! Probes travel with their guards across mutation and crossover so a child
//! never reads stale probe telemetry. Thresholds stay within the configured
//! suite and arena bounds so guards are consistent by construction.
use super::suite::draw;
use std::fmt::{self, Display, Formatter};

#[derive(Clone, Copy, Debug)]
pub(super) struct Bounds {
    pub der_cap: u32,
    pub ext_cap: u32,
    pub max_n: u32,
    pub max_m: u32,
}

impl Default for Bounds {
    fn default() -> Self {
        Self {
            der_cap: 32,
            ext_cap: 8,
            max_n: 32,
            max_m: 128,
        }
    }
}

struct Rng<'a>(&'a mut u64);
impl Rng<'_> {
    fn index(&mut self, n: usize) -> usize {
        (draw(self.0) % n as u64) as usize
    }
    fn pick<T: Copy>(&mut self, choices: &[T]) -> T {
        choices[self.index(choices.len())]
    }
    fn range(&mut self, low: u32, high: u32) -> u32 {
        if high <= low {
            low
        } else {
            low + (draw(self.0) % u64::from(high - low + 1)) as u32
        }
    }
    fn nudge(&mut self, cur: u32, low: u32, high: u32) -> u32 {
        if high <= low {
            return low;
        }
        if self.index(2) == 0 {
            let span = ((high - low) / 4).clamp(1, 8);
            let step = self.range(1, span);
            if self.index(2) == 0 {
                cur.saturating_add(step).min(high)
            } else {
                cur.saturating_sub(step).max(low)
            }
        } else {
            self.range(low, high)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Selector {
    Balanced,
    Big,
    Jw,
    Var,
    Shrink,
    Amo,
    Eo,
}
const SPLITS: [Selector; 6] = [
    Selector::Balanced,
    Selector::Jw,
    Selector::Big,
    Selector::Var,
    Selector::Amo,
    Selector::Eo,
];
impl Display for Selector {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Balanced => "@top-bal-var",
            Self::Big => "@top-big-var",
            Self::Jw => "@top-jw",
            Self::Var => "@top-var",
            Self::Shrink => "@top-bve-shrink",
            Self::Amo => "@top-amo-var",
            Self::Eo => "@top-eo-var",
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Natural,
    Reverse,
    Degree,
    LeastConstraining,
}
const ORDERS: [Order; 4] = [
    Order::Natural,
    Order::Reverse,
    Order::Degree,
    Order::LeastConstraining,
];
impl Display for Order {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Natural => "order=natural",
            Self::Reverse => "order=reverse",
            Self::Degree => "order=degree",
            Self::LeastConstraining => "order=least-constraining",
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Prim {
    Pass,
    Compact,
    Scc,
    Solve2Sat,
    SolveHorn,
    Resolve(Selector),
    Failed(Selector, u8, u8),
    Sym,
    And,
    Xor,
    Noop,
}
impl Prim {
    fn repeatable(self) -> bool {
        matches!(
            self,
            Self::Resolve(_) | Self::Failed(..) | Self::Sym | Self::And | Self::Xor
        )
    }
    fn probe_safe(self) -> bool {
        !matches!(self, Self::Noop | Self::Solve2Sat | Self::SolveHorn)
    }
}
impl Display for Prim {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        use Prim::*;
        match self {
            Pass => f.write_str("try pass t0 else noop"),
            Compact => f.write_str("compact"),
            Scc => f.write_str("try scc solve else noop"),
            Solve2Sat => f.write_str("try solve-2sat else noop"),
            SolveHorn => f.write_str("try solve-horn else noop"),
            Resolve(v) => write!(f, "try resolve {v} else noop"),
            Failed(v, h, k) => write!(f, "try fl-local cands hops={h} limit={k} {v} else noop"),
            Sym => f.write_str("try sym-break mode=compact auto else noop"),
            And => f.write_str("try ext-def @top-pair else noop"),
            Xor => f.write_str("try ext-xor @top-pair else noop"),
            Noop => f.write_str("noop"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RatioKind {
    // Structural scale-invariant ratios
    Density,     // m * a >= n * b
    BinPerVar,   // m2 * a >= n * b
    BinFraction, // m2 * a >= m * b
    DerPressure, // used_der_slots * a >= free_der_slots * b
    // Probe ROI ratios
    ProbeLitsPerFuel,
    ProbeClausesPerFuel,
    ProbeVarsPerFuel,
}
impl RatioKind {
    fn sides(self) -> (&'static str, &'static str) {
        match self {
            Self::Density => ("m", "n"),
            Self::BinPerVar => ("m2", "n"),
            Self::BinFraction => ("m2", "m"),
            Self::DerPressure => ("used_der_slots", "free_der_slots"),
            Self::ProbeLitsPerFuel => ("probe.dlits", "probe.fuel"),
            Self::ProbeClausesPerFuel => ("probe.dclauses", "probe.fuel"),
            Self::ProbeVarsPerFuel => ("probe.dvars", "probe.fuel"),
        }
    }
    fn is_probe(self) -> bool {
        matches!(
            self,
            Self::ProbeLitsPerFuel | Self::ProbeClausesPerFuel | Self::ProbeVarsPerFuel
        )
    }
}

const STRUCT_RATIOS: [RatioKind; 4] = [
    RatioKind::Density,
    RatioKind::BinPerVar,
    RatioKind::BinFraction,
    RatioKind::DerPressure,
];
const PROBE_RATIOS: [RatioKind; 3] = [
    RatioKind::ProbeLitsPerFuel,
    RatioKind::ProbeClausesPerFuel,
    RatioKind::ProbeVarsPerFuel,
];

#[derive(Clone, Copy)]
enum Atom {
    Compare(&'static str, &'static str, i32),
    Ratio { kind: RatioKind, a: u8, b: u8 },
    // Store the magnitude. Negate before formatting to avoid -0.
    Growth(u32),
}
impl Display for Atom {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compare(key, op, k) => write!(f, "{key} {op} {k}"),
            Self::Growth(k) => write!(f, "probe.dslots >= {}", -(*k as i32)),
            Self::Ratio { kind, a, b } => {
                let (lhs, rhs) = kind.sides();
                write!(f, "{lhs} * {a} >= {rhs} * {b}")
            }
        }
    }
}
impl Atom {
    fn key_bounds(key: &str, bounds: Bounds, budget: Option<u16>) -> (u32, u32) {
        let der = bounds.der_cap.clamp(1, 64);
        let ext = bounds.ext_cap.clamp(1, 16);
        match key {
            "probe.outcome" => (0, 3),
            "probe.fuel" => {
                let hi = budget.map_or(63, |b| u32::from(b.saturating_sub(1))).max(1);
                (1, hi)
            }
            "probe.dvars" => (0, 8),
            "probe.dclauses" => (0, 16),
            "probe.dlits" => (0, 48),
            "probe.dslots" | "probe.peak_slots" => (0, der),
            "depth" => (0, 12),
            "n" => (4, bounds.max_n.max(8)),
            "m" => (4, bounds.max_m.max(16)),
            "m2" => (0, (bounds.max_m / 2).max(8)),
            "free_der_slots" | "used_der_slots" => (0, der),
            "free_der_lits" => (0, (der * 8).clamp(8, 256)),
            "free_ext" => (0, ext),
            _ => (0, 16),
        }
    }
    fn clamp_to_budget(&mut self, budget: u16) {
        if let Self::Compare("probe.fuel", _, k) = self {
            let hi = i32::from(budget.saturating_sub(1)).max(1);
            *k = (*k).clamp(1, hi);
        }
    }
}

#[derive(Clone, Copy)]
struct Pred(Atom, Option<(bool, Atom)>);
impl Display for Pred {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)?;
        if let Some((and, b)) = self.1 {
            write!(f, " {} {b}", if and { "and" } else { "or" })?;
        }
        Ok(())
    }
}
impl Pred {
    fn clamp_to_budget(&mut self, budget: u16) {
        self.0.clamp_to_budget(budget);
        if let Some((_, ref mut b)) = self.1 {
            b.clamp_to_budget(budget);
        }
    }
}

const BUDGETS: [u16; 7] = [16, 32, 64, 128, 256, 512, 1024];

#[derive(Clone, Copy)]
enum Action {
    One(Prim),
    Repeat(u8, Prim),
    Guard {
        probe: Option<(u16, Prim)>,
        pred: Pred,
        yes: Prim,
        no: Prim,
    },
}
impl Display for Action {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::One(a) => write!(f, "{a}"),
            Self::Repeat(n, a) => write!(f, "repeat {n} do {{ {a} }}"),
            Self::Guard {
                probe,
                pred,
                yes,
                no,
            } => {
                if let Some((k, p)) = probe {
                    write!(f, "probe budget={k} {{ {p} }} ; ")?;
                }
                write!(f, "if {pred} then {{ {yes} }} else {{ {no} }}")
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BranchOp {
    Split(Selector),
    Choice(Order, Selector),
    EqSplit(Selector),
}
impl Display for BranchOp {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Split(sel) => write!(f, "split {sel}"),
            Self::Choice(ord, fallback) => {
                write!(
                    f,
                    "try choicesplit @tightest-eo {ord} else split {fallback}"
                )
            }
            Self::EqSplit(fallback) => write!(f, "try eqsplit @top-pair else split {fallback}"),
        }
    }
}

#[derive(Clone, Copy)]
enum BranchPlan {
    Fixed(BranchOp),
    Conditional {
        probe: Option<(u16, Prim)>,
        pred: Pred,
        yes: BranchOp,
        no: BranchOp,
    },
}
impl Display for BranchPlan {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixed(op) => write!(f, "{op}"),
            Self::Conditional {
                probe,
                pred,
                yes,
                no,
            } => {
                if let Some((k, p)) = probe {
                    write!(f, "probe budget={k} {{ {p} }} ; ")?;
                }
                write!(f, "if {pred} then {{ {yes} }} else {{ {no} }}")
            }
        }
    }
}

impl Rng<'_> {
    fn selector(&mut self) -> Selector {
        if self.index(7) == 0 {
            Selector::Shrink
        } else {
            self.pick(&SPLITS)
        }
    }
    fn split_selector(&mut self) -> Selector {
        self.pick(&SPLITS)
    }
    fn prim(&mut self) -> Prim {
        use Prim::*;
        match self.index(11) {
            0 => Pass,
            1 => Compact,
            2 => Scc,
            3 => Solve2Sat,
            4 => SolveHorn,
            5 => Resolve(self.selector()),
            6 => Failed(
                self.selector(),
                self.range(1, 2) as u8,
                self.range(1, 8) as u8,
            ),
            7 => Sym,
            8 => And,
            9 => Xor,
            _ => Noop,
        }
    }
    fn probe_body(&mut self) -> Prim {
        loop {
            let body = self.prim();
            if body.probe_safe() {
                return body;
            }
        }
    }
    fn repeatable_prim(&mut self) -> Prim {
        loop {
            let body = self.prim();
            if body.repeatable() {
                return body;
            }
        }
    }
    fn arms(&mut self) -> (Prim, Prim) {
        let a = self.prim();
        let mut b = self.prim();
        if a == b {
            b = if a == Prim::Noop {
                Prim::Pass
            } else {
                Prim::Noop
            };
        }
        (a, b)
    }
    fn branch_op(&mut self) -> BranchOp {
        match self.index(6) {
            0..=3 => BranchOp::Split(self.split_selector()),
            4 => BranchOp::Choice(self.pick(&ORDERS), self.split_selector()),
            _ => BranchOp::EqSplit(self.split_selector()),
        }
    }
    fn branch_arms(&mut self) -> (BranchOp, BranchOp) {
        let a = self.branch_op();
        let mut b = self.branch_op();
        while a == b {
            b = self.branch_op();
        }
        (a, b)
    }
    fn atom(&mut self, budget: Option<u16>, bounds: Bounds) -> Atom {
        let probe = budget.is_some();
        if self.index(4) == 0 {
            let kind = if probe {
                self.pick(&PROBE_RATIOS)
            } else {
                self.pick(&STRUCT_RATIOS)
            };
            return Atom::Ratio {
                kind,
                a: self.range(1, 8) as u8,
                b: self.range(1, 8) as u8,
            };
        }
        if probe && self.index(5) == 0 {
            let (_, hi) = Atom::key_bounds("probe.dslots", bounds, budget);
            return Atom::Growth(self.range(0, hi));
        }
        let key = if probe {
            self.pick(&[
                "probe.outcome",
                "probe.fuel",
                "probe.dvars",
                "probe.dclauses",
                "probe.dlits",
                "probe.dslots",
                "probe.peak_slots",
            ])
        } else {
            self.pick(&[
                "depth",
                "n",
                "m",
                "m2",
                "free_der_slots",
                "free_der_lits",
                "free_ext",
                "used_der_slots",
            ])
        };
        let op = if matches!(key, "depth" | "probe.outcome") {
            self.pick(&[">=", "<=", "=="])
        } else {
            self.pick(&[">=", "<="])
        };
        let (lo, hi) = Atom::key_bounds(key, bounds, budget);
        let k = self.range(lo, hi);
        if key == "probe.dslots" && op == ">=" {
            Atom::Growth(k)
        } else {
            Atom::Compare(
                key,
                op,
                if key == "probe.dslots" {
                    -(k as i32)
                } else {
                    k as i32
                },
            )
        }
    }
    fn pred(&mut self, budget: Option<u16>, bounds: Bounds) -> Pred {
        let first = self.atom(budget, bounds);
        let second = (self.index(4) == 0).then(|| (self.index(2) == 0, self.atom(None, bounds)));
        Pred(first, second)
    }
    fn mutate_atom(&mut self, atom: &mut Atom, budget: Option<u16>, bounds: Bounds) {
        match atom {
            Atom::Ratio { kind, a, b } => match self.index(3) {
                0 => *a = self.nudge(u32::from(*a), 1, 8) as u8,
                1 => *b = self.nudge(u32::from(*b), 1, 8) as u8,
                _ => {
                    *kind = if kind.is_probe() {
                        self.pick(&PROBE_RATIOS)
                    } else {
                        self.pick(&STRUCT_RATIOS)
                    }
                }
            },
            Atom::Growth(k) => {
                let (lo, hi) = Atom::key_bounds("probe.dslots", bounds, budget);
                *k = self.nudge(*k, lo, hi);
            }
            Atom::Compare(key, op, k) => {
                if self.index(3) == 0 {
                    *op = if matches!(*key, "depth" | "probe.outcome") {
                        self.pick(&[">=", "<=", "=="])
                    } else if *op == ">=" {
                        "<="
                    } else {
                        ">="
                    };
                    if *key == "probe.dslots" && *op == ">=" {
                        *atom = Atom::Growth(k.unsigned_abs());
                    }
                } else {
                    let (lo, hi) = Atom::key_bounds(key, bounds, budget);
                    let mag = self.nudge(k.unsigned_abs(), lo, hi);
                    *k = if *key == "probe.dslots" {
                        -(mag as i32)
                    } else {
                        mag as i32
                    };
                }
            }
        }
    }
    fn mutate_pred(&mut self, pred: &mut Pred, budget: Option<u16>, bounds: Bounds) {
        match self.index(5) {
            0 | 1 => self.mutate_atom(&mut pred.0, budget, bounds),
            2 => match &mut pred.1 {
                Some((and, b)) => match self.index(3) {
                    0 => *and = !*and,
                    1 => self.mutate_atom(b, None, bounds),
                    _ => pred.1 = None,
                },
                None => pred.1 = Some((self.index(2) == 0, self.atom(None, bounds))),
            },
            3 => pred.0 = self.atom(budget, bounds),
            _ => *pred = self.pred(budget, bounds),
        }
    }
    fn action(&mut self, bounds: Bounds) -> Action {
        match self.index(6) {
            0 | 1 => Action::One(self.prim()),
            2 => Action::Repeat(self.range(2, 4) as u8, self.repeatable_prim()),
            i => {
                let probe = (i >= 4).then(|| (self.pick(&BUDGETS), self.probe_body()));
                let (yes, no) = self.arms();
                Action::Guard {
                    probe,
                    pred: self.pred(probe.map(|(b, _)| b), bounds),
                    yes,
                    no,
                }
            }
        }
    }
    fn branch_plan(&mut self, bounds: Bounds) -> BranchPlan {
        if self.index(3) == 0 {
            let probe = (self.index(2) == 0).then(|| (self.pick(&BUDGETS), self.probe_body()));
            let (yes, no) = self.branch_arms();
            BranchPlan::Conditional {
                probe,
                pred: self.pred(probe.map(|(b, _)| b), bounds),
                yes,
                no,
            }
        } else {
            BranchPlan::Fixed(self.branch_op())
        }
    }
    fn change_prim(&mut self, p: &mut Prim, probe_only: bool) {
        match p {
            Prim::Resolve(v) if self.index(2) == 0 => *v = self.selector(),
            Prim::Failed(v, h, k) if self.index(2) == 0 => match self.index(3) {
                0 => *v = self.selector(),
                1 => *h = self.range(1, 2) as u8,
                _ => *k = self.nudge(u32::from(*k), 1, 8) as u8,
            },
            _ => {
                *p = if probe_only {
                    self.probe_body()
                } else {
                    self.prim()
                }
            }
        }
    }
    fn change_branch_op(&mut self, op: &mut BranchOp) {
        match op {
            BranchOp::Choice(ord, fallback) if self.index(2) == 0 => {
                if self.index(2) == 0 {
                    *ord = self.pick(&ORDERS);
                } else {
                    *fallback = self.split_selector();
                }
            }
            BranchOp::EqSplit(fallback) if self.index(2) == 0 => {
                *fallback = self.split_selector();
            }
            _ => *op = self.branch_op(),
        }
    }
    fn change_branch_plan(&mut self, plan: &mut BranchPlan, bounds: Bounds) {
        match plan {
            BranchPlan::Fixed(op) => {
                if self.index(3) == 0 {
                    let probe =
                        (self.index(2) == 0).then(|| (self.pick(&BUDGETS), self.probe_body()));
                    let mut other = self.branch_op();
                    while other == *op {
                        other = self.branch_op();
                    }
                    *plan = BranchPlan::Conditional {
                        probe,
                        pred: self.pred(probe.map(|(b, _)| b), bounds),
                        yes: *op,
                        no: other,
                    };
                } else {
                    self.change_branch_op(op);
                }
            }
            BranchPlan::Conditional {
                probe,
                pred,
                yes,
                no,
            } => match self.index(8) {
                0 => *plan = BranchPlan::Fixed(*yes),
                1 => std::mem::swap(yes, no),
                2 => {
                    if let Some((budget, body)) = probe.as_mut() {
                        if self.index(2) == 0 {
                            *budget = self.pick(&BUDGETS);
                            pred.clamp_to_budget(*budget);
                        } else {
                            self.change_prim(body, true);
                        }
                    } else {
                        let b = self.pick(&BUDGETS);
                        *probe = Some((b, self.probe_body()));
                        *pred = self.pred(Some(b), bounds);
                    }
                }
                3 if probe.is_some() => {
                    *probe = None;
                    *pred = self.pred(None, bounds);
                }
                4 => {
                    let mut cand = *yes;
                    self.change_branch_op(&mut cand);
                    if cand != *no {
                        *yes = cand;
                    }
                }
                5 => {
                    let mut cand = *no;
                    self.change_branch_op(&mut cand);
                    if cand != *yes {
                        *no = cand;
                    }
                }
                _ => self.mutate_pred(pred, probe.map(|(b, _)| b), bounds),
            },
        }
    }
    fn change_action(&mut self, action: &mut Action, bounds: Bounds) {
        match action {
            Action::One(p) if self.index(3) == 0 => {
                let probe = (self.index(2) == 0).then(|| {
                    (
                        self.pick(&BUDGETS),
                        if p.probe_safe() {
                            *p
                        } else {
                            self.probe_body()
                        },
                    )
                });
                let (yes, no) = self.arms();
                *action = Action::Guard {
                    probe,
                    pred: self.pred(probe.map(|(b, _)| b), bounds),
                    yes,
                    no,
                };
            }
            Action::One(p) => self.change_prim(p, false),
            Action::Repeat(n, p) => match self.index(3) {
                0 => *n = self.range(2, 4) as u8,
                1 => {
                    let mut next = *p;
                    self.change_prim(&mut next, false);
                    *p = if next.repeatable() {
                        next
                    } else {
                        self.repeatable_prim()
                    };
                }
                _ => *action = Action::One(*p),
            },
            Action::Guard {
                probe,
                pred,
                yes,
                no,
            } => match self.index(8) {
                0 => *action = Action::One(*yes),
                1 => std::mem::swap(yes, no),
                2 => {
                    if let Some((budget, body)) = probe.as_mut() {
                        if self.index(2) == 0 {
                            *budget = self.pick(&BUDGETS);
                            pred.clamp_to_budget(*budget);
                        } else {
                            self.change_prim(body, true);
                        }
                    } else {
                        let b = self.pick(&BUDGETS);
                        *probe = Some((b, self.probe_body()));
                        *pred = self.pred(Some(b), bounds);
                    }
                }
                3 if probe.is_some() => {
                    *probe = None;
                    *pred = self.pred(None, bounds);
                }
                4 => {
                    let mut p = *yes;
                    self.change_prim(&mut p, false);
                    if p != *no {
                        *yes = p;
                    }
                }
                5 => {
                    let mut p = *no;
                    self.change_prim(&mut p, false);
                    if p != *yes {
                        *no = p;
                    }
                }
                _ => self.mutate_pred(pred, probe.map(|(b, _)| b), bounds),
            },
        }
    }
}

#[derive(Clone)]
pub(super) struct Program {
    steps: Vec<Action>,
    depth: u8,
    leaf: u8,
    branch: BranchPlan,
}
impl Display for Program {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        for a in &self.steps {
            write!(f, "{a} ; ")?;
        }
        write!(
            f,
            "if depth >= {} or n <= {} then solve-leaf else ",
            self.depth, self.leaf
        )?;
        match self.branch {
            BranchPlan::Fixed(_) => write!(f, "{}", self.branch),
            BranchPlan::Conditional { .. } => write!(f, "{{ {} }}", self.branch),
        }
    }
}
impl Program {
    fn leaf_bounds(bounds: Bounds) -> (u32, u32) {
        let hi = bounds.max_n.saturating_sub(2).clamp(6, 18);
        (6, hi)
    }
    pub(super) fn random(seed: &mut u64, bounds: Bounds) -> Self {
        let mut r = Rng(seed);
        let (leaf_lo, leaf_hi) = Self::leaf_bounds(bounds);
        Self {
            steps: (0..r.range(1, 4)).map(|_| r.action(bounds)).collect(),
            depth: r.range(2, 12) as u8,
            leaf: r.range(leaf_lo, leaf_hi) as u8,
            branch: r.branch_plan(bounds),
        }
    }
    pub(super) fn mutate(&self, other: &Self, seed: &mut u64, bounds: Bounds) -> Self {
        let mut child = self.clone();
        let mut r = Rng(seed);
        let (leaf_lo, leaf_hi) = Self::leaf_bounds(bounds);
        for _ in 0..r.range(1, 2) {
            let i = r.index(child.steps.len());
            match r.index(12) {
                0 => child.depth = r.nudge(u32::from(child.depth), 2, 12) as u8,
                1 => child.leaf = r.nudge(u32::from(child.leaf), leaf_lo, leaf_hi) as u8,
                2 | 3 => r.change_branch_plan(&mut child.branch, bounds),
                4 => child.branch = other.branch,
                5 => child.steps[i] = r.pick(&other.steps),
                6 if child.steps.len() < 4 => child.steps.insert(i, r.action(bounds)),
                7 if child.steps.len() > 1 => {
                    child.steps.remove(i);
                }
                8 => child.steps[i] = r.action(bounds),
                _ => r.change_action(&mut child.steps[i], bounds),
            }
        }
        child
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pilot::ReversiblePilot;

    fn check_guard(probe: Option<(u16, Prim)>, pred: Pred, bounds: Bounds, text: &str) {
        if let Some((budget, body)) = probe {
            assert!(body.probe_safe(), "{text}");
            for atom in [Some(pred.0), pred.1.map(|(_, a)| a)].into_iter().flatten() {
                if let Atom::Compare("probe.fuel", _, k) = atom {
                    assert!(k >= 1 && k < i32::from(budget), "{text}");
                }
            }
        }
        for atom in [Some(pred.0), pred.1.map(|(_, a)| a)].into_iter().flatten() {
            match atom {
                Atom::Compare(key, op, k) => {
                    assert!(
                        !matches!(key, "remaining_live_slots" | "used_live_slots"),
                        "dead slot guard in {text}"
                    );
                    if op == "==" {
                        assert!(matches!(key, "depth" | "probe.outcome"), "{text}");
                    }
                    let (lo, hi) = Atom::key_bounds(key, bounds, probe.map(|(b, _)| b));
                    let mag = k.unsigned_abs();
                    assert!(
                        (lo..=hi).contains(&mag),
                        "out-of-range {key} {op} {k} not in {lo}..={hi}: {text}"
                    );
                }
                Atom::Growth(k) => {
                    assert!(k <= bounds.der_cap.clamp(1, 64), "{text}");
                }
                Atom::Ratio { .. } => {}
            }
        }
    }

    #[test]
    fn sampled_and_mutated_policies_compile_and_respect_bounds() {
        assert_eq!(Atom::Growth(0).to_string(), "probe.dslots >= 0");
        let bounds = Bounds {
            der_cap: 8,
            ext_cap: 4,
            max_n: 28,
            max_m: 120,
        };
        let mut seed = 56;
        let mut p = Program::random(&mut seed, bounds);
        let mut saw_zero = false;
        let mut saw_cond_branch = false;
        let mut saw_eqsplit = false;
        for _ in 0..1024 {
            let donor = Program::random(&mut seed, bounds);
            p = p.mutate(&donor, &mut seed, bounds);
            for program in [&donor, &p] {
                let text = program.to_string();
                assert!(!text.contains("-0"), "{text}");
                assert!(program.leaf <= 18, "{text}");
                for step in &program.steps {
                    match *step {
                        Action::Repeat(_, body) => assert!(body.repeatable(), "{text}"),
                        Action::Guard { probe, pred, .. } => {
                            check_guard(probe, pred, bounds, &text);
                        }
                        Action::One(_) => {}
                    }
                }
                if let BranchPlan::Conditional { probe, pred, .. } = program.branch {
                    saw_cond_branch = true;
                    check_guard(probe, pred, bounds, &text);
                }
                saw_zero |= text.contains("probe.dslots >= 0");
                saw_eqsplit |= text.contains("eqsplit @top-pair");
                ReversiblePilot::compile(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
            }
        }
        assert!(saw_zero);
        assert!(saw_cond_branch);
        assert!(saw_eqsplit);
    }
}

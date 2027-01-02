//! Bounded, closed Pilot sublanguage. A probe and its guard move together,
//! including during crossover, so a mutation cannot leave a stale probe read.
use super::suite::draw;
use std::fmt::{self, Display, Formatter};

struct Rng<'a>(&'a mut u64);
impl Rng<'_> {
    fn index(&mut self, n: usize) -> usize {
        (draw(self.0) % n as u64) as usize
    }
    fn pick<T: Copy>(&mut self, choices: &[T]) -> T {
        choices[self.index(choices.len())]
    }
    fn num(&mut self, low: u8, high: u8) -> u8 {
        low + self.index((high - low + 1) as usize) as u8
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Selector {
    Balanced,
    Big,
    Jw,
    Var,
    Shrink,
}
const SPLITS: [Selector; 4] = [
    Selector::Balanced,
    Selector::Jw,
    Selector::Big,
    Selector::Var,
];
impl Display for Selector {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Balanced => "@top-bal-var",
            Self::Big => "@top-big-var",
            Self::Jw => "@top-jw",
            Self::Var => "@top-var",
            Self::Shrink => "@top-bve-shrink",
        })
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Prim {
    Pass,
    Compact,
    Scc,
    Resolve(Selector),
    Failed(Selector, u8, u8),
    Sym,
    And,
    Xor,
    Noop,
}
impl Display for Prim {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        use Prim::*;
        match self {
            Pass => f.write_str("pass t0"),
            Compact => f.write_str("compact"),
            Scc => f.write_str("scc solve"),
            Resolve(v) => write!(f, "try resolve {v} else noop"),
            Failed(v, h, k) => write!(f, "try fl-local cands hops={h} limit={k} {v} else noop"),
            Sym => f.write_str("try sym-break mode=compact auto else noop"),
            And => f.write_str("try ext-def @top-pair else noop"),
            Xor => f.write_str("try ext-xor @top-pair else noop"),
            Noop => f.write_str("noop"),
        }
    }
}
impl Rng<'_> {
    fn selector(&mut self) -> Selector {
        if self.index(5) == 0 {
            Selector::Shrink
        } else {
            self.pick(&SPLITS)
        }
    }
    fn prim(&mut self) -> Prim {
        use Prim::*;
        match self.index(9) {
            0 => Pass,
            1 => Compact,
            2 => Scc,
            3 => Resolve(self.selector()),
            4 => Failed(self.selector(), self.num(1, 2), self.num(1, 8)),
            5 => Sym,
            6 => And,
            7 => Xor,
            _ => Noop,
        }
    }
    fn probe_body(&mut self) -> Prim {
        loop {
            let body = self.prim();
            if body != Prim::Noop {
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
}

#[derive(Clone, Copy)]
enum Atom {
    Compare(&'static str, &'static str, i32),
    Ratio { probe: bool, a: u8, b: u8 },
    // Store the magnitude. Negate the integer before formatting to avoid -0.
    Growth(u8),
}
impl Display for Atom {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compare(key, op, k) => write!(f, "{key} {op} {k}"),
            Self::Growth(k) => write!(f, "probe.dslots >= {}", -i32::from(*k)),
            Self::Ratio { probe, a, b } => {
                let (lhs, rhs) = if *probe {
                    ("probe.dlits", "probe.fuel")
                } else {
                    ("m2", "n")
                };
                write!(f, "{lhs} * {a} >= {rhs} * {b}")
            }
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
impl Rng<'_> {
    fn atom(&mut self, probe: bool) -> Atom {
        if self.index(5) == 0 {
            return Atom::Ratio {
                probe,
                a: self.num(1, 8),
                b: self.num(1, 8),
            };
        }
        if probe && self.index(4) == 0 {
            return Atom::Growth(self.num(0, 8));
        }
        let (key, hi) = if probe {
            self.pick(&[
                ("probe.outcome", 3),
                ("probe.fuel", 32),
                ("probe.dclauses", 8),
                ("probe.dlits", 24),
                ("probe.dslots", 8),
                ("probe.peak_slots", 8),
            ])
        } else {
            self.pick(&[
                ("depth", 8),
                ("n", 32),
                ("m", 96),
                ("m2", 32),
                ("free_der_slots", 8),
                ("free_der_lits", 128),
                ("free_ext", 4),
                ("used_der_slots", 8),
                ("remaining_live_slots", 64),
                ("used_live_slots", 8),
            ])
        };
        let op = if matches!(key, "depth" | "probe.outcome") {
            self.pick(&[">=", "<=", "=="])
        } else {
            self.pick(&[">=", "<="])
        };
        let k = i32::from(self.num(0, hi));
        if key == "probe.dslots" && op == ">=" {
            Atom::Growth(k as u8)
        } else {
            Atom::Compare(key, op, if key == "probe.dslots" { -k } else { k })
        }
    }
    fn pred(&mut self, probe: bool) -> Pred {
        let first = self.atom(probe);
        let second = (self.index(4) == 0).then(|| (self.index(2) == 0, self.atom(false)));
        Pred(first, second)
    }
}

const BUDGETS: [u8; 5] = [4, 8, 16, 32, 64];
#[derive(Clone, Copy)]
enum Action {
    One(Prim),
    Repeat(u8, Prim),
    Guard {
        probe: Option<(u8, Prim)>,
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
impl Rng<'_> {
    fn action(&mut self) -> Action {
        match self.index(5) {
            0 | 1 => Action::One(self.prim()),
            2 => Action::Repeat(self.num(2, 4), self.prim()),
            i => {
                let probe = (i == 4).then(|| (self.pick(&BUDGETS), self.probe_body()));
                let (yes, no) = self.arms();
                Action::Guard {
                    probe,
                    pred: self.pred(probe.is_some()),
                    yes,
                    no,
                }
            }
        }
    }
    fn branch(&mut self) -> Option<Selector> {
        (self.index(5) != 0).then(|| self.pick(&SPLITS))
    }
    fn change_prim(&mut self, p: &mut Prim) {
        match p {
            Prim::Resolve(v) | Prim::Failed(v, ..) if self.index(2) == 0 => *v = self.selector(),
            _ => *p = self.prim(),
        }
    }
    fn change_action(&mut self, action: &mut Action) {
        match action {
            Action::One(p) | Action::Repeat(_, p) if self.index(2) == 0 => {
                let (yes, no) = self.arms();
                *action = Action::Guard {
                    probe: Some((
                        self.pick(&BUDGETS),
                        if *p == Prim::Noop {
                            self.probe_body()
                        } else {
                            *p
                        },
                    )),
                    pred: self.pred(true),
                    yes,
                    no,
                }
            }
            Action::One(p) | Action::Repeat(_, p) => self.change_prim(p),
            Action::Guard {
                probe,
                pred,
                yes,
                no,
            } => match self.index(6) {
                0 => *action = Action::One(*yes),
                1 => std::mem::swap(yes, no),
                2 if probe.is_some() => probe.as_mut().unwrap().0 = self.pick(&BUDGETS),
                3 => {
                    let p = self.prim();
                    if p != *no {
                        *yes = p;
                    }
                }
                4 => match &mut pred.0 {
                    Atom::Ratio { a, b, .. } => {
                        if self.index(2) == 0 {
                            *a = self.num(1, 8)
                        } else {
                            *b = self.num(1, 8)
                        }
                    }
                    Atom::Growth(k) => *k = self.num(0, 8),
                    Atom::Compare(key, _, k) => {
                        *k = if *key == "probe.dslots" {
                            -i32::from(self.num(0, 8))
                        } else {
                            i32::from(self.num(0, 32))
                        }
                    }
                },
                _ => *pred = self.pred(probe.is_some()),
            },
        }
    }
}

#[derive(Clone)]
pub(super) struct Program {
    steps: Vec<Action>,
    depth: u8,
    leaf: u8,
    branch: Option<Selector>,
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
            Some(sel) => write!(f, "split {sel}"),
            None => f.write_str("try choicesplit @tightest-eo else split @top-bal-var"),
        }
    }
}
impl Program {
    pub(super) fn random(seed: &mut u64) -> Self {
        let mut r = Rng(seed);
        Self {
            steps: (0..r.num(1, 3)).map(|_| r.action()).collect(),
            depth: r.num(2, 14),
            leaf: r.num(10, 24),
            branch: r.branch(),
        }
    }
    pub(super) fn mutate(&self, other: &Self, seed: &mut u64) -> Self {
        let mut child = self.clone();
        let mut r = Rng(seed);
        for _ in 0..r.num(1, 2) {
            let i = r.index(child.steps.len());
            match r.index(10) {
                0 => child.depth = r.num(2, 14),
                1 => child.leaf = r.num(10, 24),
                2 => child.branch = r.branch(),
                3 => child.steps[i] = r.pick(&other.steps),
                4 if child.steps.len() < 3 => child.steps.insert(i, r.action()),
                5 if child.steps.len() > 1 => {
                    child.steps.remove(i);
                }
                6 => child.steps[i] = r.action(),
                _ => r.change_action(&mut child.steps[i]),
            }
        }
        child
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pilot::ReversiblePilot;
    #[test]
    fn sampled_and_mutated_policies_compile() {
        assert_eq!(Atom::Growth(0).to_string(), "probe.dslots >= 0");
        let mut seed = 55;
        let mut p = Program::random(&mut seed);
        let mut zero = false;
        for _ in 0..1024 {
            let donor = Program::random(&mut seed);
            p = p.mutate(&donor, &mut seed);
            for program in [&donor, &p] {
                let text = program.to_string();
                assert!(!text.contains("-0"), "{text}");
                for step in &program.steps {
                    if let Action::Guard { probe, pred, .. } = step {
                        assert!(!matches!(probe, Some((_, Prim::Noop))), "{text}");
                        for atom in [Some(pred.0), pred.1.map(|(_, a)| a)].into_iter().flatten() {
                            if let Atom::Compare(key, "==", _) = atom {
                                assert!(matches!(key, "depth" | "probe.outcome"), "{text}");
                            }
                        }
                    }
                }
                zero |= text.contains("probe.dslots >= 0");
                ReversiblePilot::compile(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
            }
        }
        assert!(zero);
    }
}

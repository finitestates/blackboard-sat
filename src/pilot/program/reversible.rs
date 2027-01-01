//! Opt-in interpreter for Pilot policies on a single reversible board.
//! The statement parser, arithmetic, selectors and write journal are shared
//! with Pilot. No Formula is materialized at a node, probe or return.
use super::*;
use crate::reversible::{BoardView, SearchStats, UBoard};
use ast::{Code, Stmt};
mod eval;
mod moves;

#[derive(Debug, PartialEq, Eq)]
pub enum PolicyError {
    Unsupported(String),
    Invalid(String),
    Execution(String),
}
impl std::fmt::Display for PolicyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported(name) => write!(f, "Unsupported Reversible Pilot primitive: {name}"),
            Self::Invalid(s) | Self::Execution(s) => f.write_str(s),
        }
    }
}
impl std::error::Error for PolicyError {}

struct Routine {
    params: Vec<String>,
    code: Code,
}
pub struct ReversiblePilot {
    routines: BTreeMap<String, Routine>,
    macros: Macros,
}

impl ReversiblePilot {
    /// A sequence is the entry point. Optional single-line macro definitions
    /// precede it. The target `rec` repeats the entry sequence.
    pub fn compile(source: &str) -> Result<Self, PolicyError> {
        let mut routines = BTreeMap::new();
        let mut root = Vec::new();
        for line in source.lines().map(str::trim).filter(|s| !s.is_empty()) {
            if let Some(def) = line.strip_prefix("macro ") {
                let (head, body) = def
                    .split_once('=')
                    .ok_or_else(|| PolicyError::Invalid("Expected macro NAME = body".into()))?;
                let (name, params) = call(head.trim()).map_err(PolicyError::Invalid)?;
                if name == "rec"
                    || routines.contains_key(name)
                    || params.iter().any(|p| !control::identifier(p))
                {
                    return Err(PolicyError::Invalid(format!("Invalid macro {head}")));
                }
                routines.insert(name.to_owned(), (params, body));
            } else {
                root.push(line);
            }
        }
        let entry = root.join(" ");
        routines.insert("rec".into(), (vec![], &entry));
        let mut compiled = BTreeMap::new();
        for (name, (params, body)) in &routines {
            let code = ast::parse_seq_with_locals(body, &params.iter().cloned().collect())
                .map_err(PolicyError::Invalid)?;
            for stmt in code.iter().flatten() {
                let unsupported = match stmt {
                    Stmt::Split(s)
                        if !matches!(
                            s.op.as_str(),
                            "split" | "choicesplit" | "cubesplit" | "clausesplit"
                        ) =>
                    {
                        Some(s.op.as_str())
                    }
                    Stmt::CallOrPrimitive { op, args, .. } if !routines.contains_key(op) => {
                        match op.as_str() {
                            "assume" | "resolve" | "res-pair" => None,
                            "add-clause" | "del-clause"
                                if args.split_whitespace().next() == Some("--rup") =>
                            {
                                None
                            }
                            "sym-break" if args.split_whitespace().any(|x| x == "mode=compact") => {
                                None
                            }
                            "fl-local" if args.split_whitespace().next() == Some("cands") => None,
                            _ => Some(op.as_str()),
                        }
                    }
                    Stmt::Solve { leaf: false } => Some("solve"),
                    Stmt::SymChain { .. } => Some("sym-chain"),
                    Stmt::Extra(op, _) if op != "decay" => Some(op.as_str()),
                    _ => None,
                };
                if let Some(op) = unsupported {
                    return Err(PolicyError::Unsupported(op.to_owned()));
                }
            }
            for token in body.split(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '@' | '-'))
            {
                if token.starts_with('@')
                    && !matches!(
                        token,
                        "@top-var"
                            | "@top-jw"
                            | "@top-bal-var"
                            | "@top-big-var"
                            | "@top-bve-shrink"
                            | "@top-amo-var"
                            | "@top-eo-var"
                            | "@smallest-eo"
                            | "@tightest-eo"
                            | "@top-sym"
                    )
                {
                    return Err(PolicyError::Unsupported(token.into()));
                }
            }
            compiled.insert(
                name.clone(),
                Routine {
                    params: params.clone(),
                    code: Arc::new(code),
                },
            );
        }
        Ok(Self {
            routines: compiled,
            macros: Macros::new(),
        })
    }

    pub fn solve_into(
        &self,
        f: &Formula,
        model: &mut [u8],
        stats: &mut SearchStats,
    ) -> Result<bool, PolicyError> {
        if f.num_vars > i32::MAX as usize || model.len() != f.num_vars + 1 {
            return Err(PolicyError::Invalid("Incorrect model buffer length".into()));
        }
        let mut session = Session::new(self, f).map_err(PolicyError::Execution)?;
        let result = session.solve(f).map_err(PolicyError::Execution)?;
        *stats = session.stats;
        if let Some(answer) = result {
            model.copy_from_slice(&answer);
            Ok(true)
        } else {
            Ok(false)
        }
    }
}

fn call(text: &str) -> Result<(&str, Vec<String>), String> {
    let Some((name, args)) = text.split_once('(') else {
        return Ok((text, vec![]));
    };
    let args = args.strip_suffix(')').ok_or("Missing ')' in macro call")?;
    Ok((
        name,
        if args.is_empty() {
            vec![]
        } else {
            args.split(',').map(|s| s.trim().to_owned()).collect()
        },
    ))
}

type ResultStep<T> = Result<T, StepError>;
fn miss(reason: &'static str) -> StepError {
    StepError::Target(reason, reason.into())
}
#[derive(Default)]
struct Locals {
    ints: BTreeMap<String, i64>,
    handles: BTreeMap<String, Vec<Lit>>,
    scratch: Vec<i64>,
    probe: BTreeMap<String, i64>,
}
enum Flow {
    Next,
    Break,
    Continue,
    Return,
    Restart,
    Answer(Option<Vec<u8>>),
    Split(Branch),
}
enum Choice {
    Cube(Vec<Lit>),
    Clause(Vec<Lit>),
}
struct Branch {
    choices: std::vec::IntoIter<Choice>,
    target: String,
    after: Option<(String, Vec<i64>)>,
}
struct Parent {
    branch: Branch,
    depth: usize,
    path: memory::Bank,
    lit: i64,
}

struct Session<'a> {
    policy: &'a ReversiblePilot,
    board: UBoard,
    memory: memory::Memory,
    undo: memory::MemoryUndo,
    mode: ExecMode,
    stats: SearchStats,
    work: Work,
    parents: Vec<Parent>,
    remaining: usize,
    bulk: control::Bulk,
    restricted: bool,
}

impl<'a> Session<'a> {
    fn new(policy: &'a ReversiblePilot, f: &Formula) -> Result<Self, String> {
        let n = f.num_vars;
        // Keep room for one compact eight-coordinate lex leader (36
        // literals), a root scope, child scopes, probes and the DFS suffix.
        let board = UBoard::with_marks(
            f,
            f.active_clause_count() + n + 8,
            f.input_lits() + 4 * n + 36,
            n,
            2 * n + 8,
        )?;
        Ok(Self {
            policy,
            board,
            memory: Default::default(),
            undo: Default::default(),
            mode: ExecMode::Node,
            stats: Default::default(),
            work: Default::default(),
            parents: vec![],
            remaining: 1_000_000,
            bulk: control::Bulk {
                slots: 262_144,
                held: 0,
                fuel: 10_000_000,
                remaining: None,
                interrupted: false,
            },
            restricted: false,
        })
    }

    fn enter(&mut self, mode: ExecMode) -> Result<usize, String> {
        if self.mode != ExecMode::Node {
            return Err("Nested probe or hook".into());
        }
        let depth = if mode == ExecMode::Hook {
            0
        } else {
            self.board.enter_scope()?
        };
        if mode != ExecMode::Node {
            self.undo.begin(mode);
        }
        self.mode = mode;
        Ok(depth)
    }

    fn leave(&mut self, depth: usize, commit: bool) -> Result<(), String> {
        let mode = std::mem::replace(&mut self.mode, ExecMode::Node);
        if mode != ExecMode::Hook {
            self.board.leave_scope(depth);
        }
        if mode == ExecMode::Hook && commit {
            self.undo.commit()?;
        } else if mode != ExecMode::Node {
            self.undo.rollback(&mut self.memory);
        }
        Ok(())
    }

    fn solve(&mut self, f: &Formula) -> Result<Option<Vec<u8>>, String> {
        loop {
            let root = self.enter(ExecMode::Node)?;
            self.restricted = false;
            let result = self.search(f);
            // Errors and restarts discard unfinished children without hooks.
            while let Some(parent) = self.parents.pop() {
                self.restore(parent);
            }
            self.leave(root, false)?;
            match result {
                Ok(Flow::Restart) => continue,
                Ok(Flow::Answer(None)) if self.restricted => {
                    // An explicit assumption only decides a restriction. Check a
                    // negative result on the restored, unrestricted board.
                    let Flow::Answer(answer) = self.dfs().map_err(String::from)? else {
                        unreachable!()
                    };
                    if answer.as_ref().is_some_and(|m| !f.verify_model(m)) {
                        return Err("Invalid fallback witness".into());
                    }
                    return Ok(answer);
                }
                Ok(Flow::Answer(answer)) => return Ok(answer),
                Ok(_) => return Err("Unresolved Pilot node".into()),
                Err(e) => return Err(e.into()),
            }
        }
    }

    fn restore(&mut self, parent: Parent) -> Branch {
        self.board.leave_scope(parent.depth);
        self.memory.path = parent.path;
        Arc::make_mut(&mut self.memory.trail).pop();
        parent.branch
    }

    fn child(&mut self, mut branch: Branch) -> ResultStep<Flow> {
        let choice = branch.choices.next().ok_or("Empty partition")?;
        let lit = match &choice {
            Choice::Cube(ls) => ls.first().map_or(0, |&l| lit_to_dimacs(l) as i64),
            Choice::Clause(_) => 0,
        };
        let depth = self.enter(ExecMode::Node)?;
        Arc::make_mut(&mut self.memory.trail).push(lit);
        self.parents.push(Parent {
            branch,
            depth,
            path: self.memory.path.clone(),
            lit,
        });
        let ok = match choice {
            Choice::Cube(ls) => ls
                .into_iter()
                .all(|l| self.board.propagate(Some(l), &mut self.stats)),
            Choice::Clause(c) => {
                self.board.append_clauses(&[c])?;
                self.board.propagate(None, &mut self.stats)
            }
        };
        Ok(if ok { Flow::Next } else { Flow::Answer(None) })
    }

    fn search(&mut self, f: &Formula) -> ResultStep<Flow> {
        let mut flow = if self.board.propagate(None, &mut self.stats) {
            Flow::Next
        } else {
            Flow::Answer(None)
        };
        loop {
            flow = match flow {
                Flow::Next => {
                    if self.board.active_clause_count() == 0 {
                        self.finish(vec![0; f.num_vars + 1])?
                    } else {
                        let name = self
                            .parents
                            .last()
                            .map_or("rec", |p| p.branch.target.as_str());
                        let routine = self
                            .policy
                            .routines
                            .get(name)
                            .ok_or_else(|| format!("Unknown macro {name}"))?;
                        let result = self.block(&routine.code, 0, &mut Locals::default(), 0)?;
                        match result {
                            Flow::Next | Flow::Return => self.dfs()?,
                            other => other,
                        }
                    }
                }
                Flow::Split(branch) => {
                    self.stats.decisions += 1;
                    self.child(branch)?
                }
                Flow::Answer(answer) => {
                    let Some(parent) = self.parents.pop() else {
                        if answer.as_ref().is_some_and(|m| !f.verify_model(m)) {
                            return Err("Invalid lifted Pilot witness".into());
                        }
                        return Ok(Flow::Answer(answer));
                    };
                    self.memory.child = memory::Child {
                        lit: parent.lit,
                        conflict: answer.is_none(),
                        depth: self.parents.len() + 1,
                        ..Default::default()
                    };
                    let branch = self.restore(parent);
                    if let Some((name, args)) = &branch.after {
                        self.hook(name, args)?;
                    }
                    if answer.is_none() && branch.choices.len() > 0 {
                        self.stats.backtracks += 1;
                        self.child(branch)?
                    } else {
                        Flow::Answer(answer)
                    }
                }
                Flow::Restart => return Ok(flow),
                _ => return Err("Loop control outside loop".into()),
            };
        }
    }

    fn finish(&self, mut answer: Vec<u8>) -> ResultStep<Flow> {
        self.board.complete_assignment(&mut answer)?;
        Ok(Flow::Answer(Some(answer)))
    }

    fn dfs(&mut self) -> ResultStep<Flow> {
        let mut answer = vec![0; self.board.num_vars() + 1];
        let mut s = SearchStats::default();
        let sat = self.board.solve_with_stats(&mut answer, &mut s)?;
        self.stats.decisions += s.decisions;
        self.stats.propagations += s.propagations;
        self.stats.backtracks += s.backtracks;
        self.stats.clause_visits += s.clause_visits;
        self.stats.lit_inspections += s.lit_inspections;
        if sat {
            self.finish(answer)
        } else {
            Ok(Flow::Answer(None))
        }
    }
}

#[cfg(test)]
mod tests;

/// Exercise the lower-level journal even for writes rejected by the
/// surface language inside a probe. Compare observable slots with Coq.
#[cfg(test)]
pub(crate) fn transaction_trace(f: &Formula, x: i32) -> Vec<String> {
    let policy = ReversiblePilot::compile("noop").unwrap();
    let mut s = Session::new(&policy, f).unwrap();
    let initial = s.board.clone();
    let mut out = vec![];
    for (mode, commit, value) in [
        (ExecMode::Probe, false, 3),
        (ExecMode::Hook, false, 5),
        (ExecMode::Hook, true, 7),
    ] {
        let before = s.memory.clone();
        let depth = s.enter(mode).unwrap();
        let mut locals = Locals::default();
        for v in [1, value] {
            let expr = control::parse_expr(&v.to_string()).unwrap();
            s.evaluate(&mut locals, &expr, Some("search.x")).unwrap();
        }
        if mode == ExecMode::Probe {
            s.board.propagate(Some(lit_from_dimacs(x)), &mut s.stats);
        }
        let blocked = s.primitive_guard().is_err();
        out.push(format!(
            "{} {} {blocked}",
            s.memory.search["x"],
            s.board == initial
        ));
        s.leave(depth, commit).unwrap();
        if !commit {
            assert_eq!(s.memory, before);
        }
        assert_eq!(s.board, initial);
        out.push(format!(
            "{} true false",
            s.memory.search.get("x").unwrap_or(&0)
        ));
    }
    out
}

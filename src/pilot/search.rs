//! Iterative policy DFS. Pending siblings share their parent and reconstruction trail.
use super::program::{Finish, Macros, Program};
use super::*;
use crate::reduce::UndoStack;
use crate::rfs::measured_leaf;

#[derive(Clone)]
struct Trail {
    previous: Option<(Arc<Trail>, Lit)>,
    undo: UndoStack,
}

impl Trail {
    fn lift(&self, model: &mut [u8]) {
        self.undo.reconstruct_self(model);
        if let Some((parent, lit)) = &self.previous {
            model[lit_var(*lit)] = u8::from(!lit_is_neg(*lit));
            parent.lift(model);
        }
    }
}

#[derive(Clone)]
struct Edge {
    parent: Arc<Formula>,
    trail: Arc<Trail>,
    lit: Lit,
    policy: Option<String>,
    depth: usize,
    ready: Option<Formula>,
}

#[derive(Default, Clone)]
struct Depth {
    nodes: u64,
    splits: u64,
    conflicts: u64,
    sat: u64,
    unsat: u64,
    t0_sat: u64,
    t0_unsat: u64,
    removed: usize,
    leaves: BTreeMap<usize, u64>,
    pairs: u64,
    imbalance: usize,
    first_size: Option<usize>,
}

#[derive(Clone)]
struct Branch {
    lit: Lit,
    ticks: u64,
    nodes: u64,
    splits: u64,
    sat: bool,
    incomplete: bool,
}

#[derive(Default, Clone)]
pub(super) struct Search {
    pub score: Score,
    pub selector_ns: u128,
    pub selector_ticks: u64,
    pub policy_nodes: u64,
    pub policy_splits: u64,
    pub leaf_calls: u64,
    pub native_calls: u64,
    pub max_depth: usize,
    pub witness: Option<Vec<u8>>,
    depths: BTreeMap<usize, Depth>,
    stack: Vec<Edge>,
    branch: Option<Branch>,
    pub paused: Option<Box<Search>>,
}

impl Search {
    pub fn telemetry(&self) -> String {
        let rows=self.depths.iter().map(|(d,r)|{
            let hist=r.leaves.iter().map(|(n,k)|format!(r#""{n}":{k}"#)).collect::<Vec<_>>().join(",");
            format!(r#"{{"depth":{d},"policy_nodes":{},"splits":{},"immediate_conflicts":{},"terminal_sat":{},"terminal_unsat":{},"t0_sat":{},"t0_unsat":{},"pass_lits_removed":{},"leaf_sizes":{{{hist}}},"sibling_pairs":{},"sibling_lit_gap_sum":{}}}"#,r.nodes,r.splits,r.conflicts,r.sat,r.unsat,r.t0_sat,r.t0_unsat,r.removed,r.pairs,r.imbalance)
        }).collect::<Vec<_>>().join(",");
        format!(r#"[{rows}]"#)
    }

    fn record(&mut self, p: &Program, d: usize) {
        let r = self.depths.entry(d).or_default();
        self.max_depth = self.max_depth.max(d);
        self.policy_nodes += 1;
        self.score.nodes += 1;
        r.nodes += 1;
        r.removed += p.removed;
        self.selector_ns += p.selectors.as_nanos();
        self.selector_ticks += p.selector_ticks;
        let t0 = u64::from(p.steps.last().is_some_and(|s| s == "pass:t0"));
        match p.terminal {
            Some("SAT") => {
                r.sat += 1;
                r.t0_sat += t0;
            }
            Some("UNSAT") => {
                r.unsat += 1;
                r.t0_unsat += t0;
            }
            _ => {}
        }
    }

    fn split(
        &mut self,
        formula: Formula,
        choice: Lit,
        policy: Option<String>,
        d: usize,
        trail: Arc<Trail>,
    ) {
        self.policy_splits += 1;
        self.score.splits += 1;
        self.depths.entry(d).or_default().splits += 1;
        let parent = Arc::new(formula);
        for lit in [lit_neg(choice), choice] {
            self.stack.push(Edge {
                parent: parent.clone(),
                trail: trail.clone(),
                lit,
                depth: d + 1,
                policy: policy.clone(),
                ready: None,
            });
        }
    }

    fn incomplete(&mut self, f: &Formula, reason: &'static str, d: usize, count: u64) {
        if self.score.stopped || self.score.stop_reason.is_none() {
            self.score.stop_reason = Some(reason);
        }
        self.score.incomplete = true;
        self.score.open_branches += count;
        if self.score.residual.is_none() {
            self.score.residual = Some(ResidualSummary::of(f, d, self.score.ticks()));
        }
    }

    fn finish(
        &mut self,
        f: &Formula,
        mode: Option<Finish>,
        config: RfsConfig,
        solo: bool,
        d: usize,
        base: usize,
    ) {
        if mode == Some(Finish::Leaf) {
            self.leaf_calls += 1;
            *self
                .depths
                .entry(d)
                .or_default()
                .leaves
                .entry(f.active_vars())
                .or_default() += 1;
            let (model, leaf) = measured_leaf(f);
            self.score.leaf.merge(&leaf);
            self.score.downstream += leaf.work;
            self.score.sat |= model.is_some();
            self.score.model = model;
        } else if solo {
            self.incomplete(f, "no_finish", base + d, 1);
        } else {
            self.native_calls += 1;
            self.score.solve(f, config);
        }
    }

    fn capture(&mut self, trail: &Trail) {
        if let Some(mut m) = self.score.model.take() {
            if self.witness.is_none() {
                trail.lift(&mut m);
                self.witness = Some(m);
            }
        }
    }

    fn close_branch(&mut self) {
        if let Some(b) = self.branch.take() {
            let s = &mut self.score;
            s.branches.push((
                format!("[{:+}]", lit_to_dimacs(b.lit)),
                s.verdict().into(),
                s.nodes - b.nodes,
                s.splits - b.splits,
                s.ticks() - b.ticks,
            ));
            s.sat |= b.sat;
            s.incomplete |= b.incomplete;
        }
    }

    // Snapshot before adding reporting-only cutoff state. An interrupted macro
    // restarts at its restricted input, never replaying completed policy nodes.
    fn pause(
        &mut self,
        edge: Edge,
        frame: &PilotFrame,
        cfg: &PilotConfig,
        partial: Option<&Program>,
    ) {
        let d = frame.depth + edge.depth;
        let f = partial
            .map(|p| &p.formula)
            .or(edge.ready.as_ref())
            .unwrap_or(&edge.parent);
        let reason = partial.and_then(|p| p.stop_reason).unwrap_or("cutoff");
        if cfg.solo && reason == "cutoff" {
            let mut saved = self.clone();
            saved.stack.push(edge.clone());
            self.paused = Some(Box::new(saved));
        }
        if let Some(p) = partial {
            self.score.downstream += p.work;
            self.record(p, edge.depth);
        }
        self.score.stopped = true;
        self.incomplete(f, reason, d, self.stack.len() as u64 + 1);
        self.close_branch();
    }

    pub fn evaluate(
        root: &Program,
        frame: &PilotFrame,
        cfg: &PilotConfig,
        macros: &Macros,
        limit: Option<u64>,
        resume: Option<Self>,
    ) -> Result<Self, String> {
        if root.exploratory && root.recurse.is_some() {
            return Err("Recursive search requires a problem-preserving opening".into());
        }
        let mut run = if let Some(saved) = resume {
            saved
        } else {
            let mut s = Self::default();
            s.score.opening = root.work;
            s.score.all_branches = cfg.eval_all_branches;
            s.record(root, 0);
            // Native one-shot evaluations historically count only solver nodes.
            if !cfg.solo && root.recurse.is_none() && root.finish.is_none() {
                s.score.nodes = 0;
            }
            let trail = Arc::new(Trail {
                previous: None,
                undo: root.undo.clone(),
            });
            if root.stopped {
                s.score.stopped = true;
                s.incomplete(
                    &root.formula,
                    root.stop_reason.unwrap_or("cutoff"),
                    frame.depth,
                    1,
                );
            } else if let Some(v) = root.terminal {
                s.score.sat = v == "SAT";
                if s.score.sat {
                    s.score.model = Some(
                        root.model
                            .clone()
                            .unwrap_or_else(|| vec![0; root.formula.num_vars + 1]),
                    );
                    s.capture(&trail);
                }
            } else if let Some(choice) = root.branch {
                s.split(root.formula.clone(), choice, root.recurse.clone(), 0, trail);
                if !cfg.solo && root.recurse.is_none() {
                    s.score.splits = 0;
                }
            } else if limit.is_some_and(|lim| s.score.ticks() >= lim) {
                s.score.stopped = true;
                s.incomplete(&root.formula, "cutoff", frame.depth, 1);
            } else {
                s.finish(
                    &root.formula,
                    root.finish,
                    make_rfs_cfg(frame, cfg, false, limit),
                    cfg.solo,
                    0,
                    frame.depth,
                );
                s.capture(&trail);
            }
            s
        };
        run.drive(frame, cfg, macros, limit)?;
        if let Some(m) = &mut run.witness {
            m.truncate(frame.formula.num_vars + 1);
            if !frame.formula.verify_model(m) {
                if root.exploratory {
                    run.witness = None;
                } else {
                    return Err("Policy witness failed input verification".into());
                }
            }
        }
        Ok(run)
    }

    fn drive(
        &mut self,
        frame: &PilotFrame,
        cfg: &PilotConfig,
        macros: &Macros,
        limit: Option<u64>,
    ) -> Result<(), String> {
        while let Some(mut edge) = self.stack.pop() {
            let d = edge.depth;
            if limit.is_some_and(|lim| self.score.ticks() >= lim) {
                self.pause(edge, frame, cfg, None);
                break;
            }
            if d == 1 && self.branch.is_none() {
                self.branch = Some(Branch {
                    lit: edge.lit,
                    ticks: self.score.ticks(),
                    nodes: self.score.nodes,
                    splits: self.score.splits,
                    sat: std::mem::take(&mut self.score.sat),
                    incomplete: std::mem::take(&mut self.score.incomplete),
                });
            }
            self.max_depth = self.max_depth.max(d);
            let child = if edge.ready.is_some() {
                edge.ready.take()
            } else {
                let child = restrict_formula_lits(&edge.parent, &[edge.lit]);
                let cost = transform_work(&edge.parent, child.as_ref());
                if d == 1 {
                    self.score.opening += cost;
                } else {
                    self.score.downstream += cost;
                }
                let row = self.depths.entry(d).or_default();
                let size = child.as_ref().map_or(0, Formula::input_lits);
                if let Some(first) = row.first_size.take() {
                    row.pairs += 1;
                    row.imbalance += first.abs_diff(size);
                } else {
                    row.first_size = Some(size);
                }
                if child.is_none() {
                    row.conflicts += 1;
                }
                child
            };
            if let Some(formula) = child {
                let mut trail = Trail {
                    previous: Some((edge.trail.clone(), edge.lit)),
                    undo: Default::default(),
                };
                if formula.input_lits() == 0 && (cfg.solo || edge.policy.is_some() || d > 1) {
                    self.score.sat = true;
                    self.score.model = Some(vec![0; formula.num_vars + 1]);
                } else if edge.policy.is_none() && cfg.solo {
                    self.incomplete(&formula, "eval_var_boundary", frame.depth + d, 1);
                } else if limit.is_some_and(|lim| self.score.ticks() >= lim) {
                    edge.ready = Some(formula);
                    self.pause(edge, frame, cfg, None);
                    break;
                } else if let Some(name) = &edge.policy {
                    let cf = PilotFrame {
                        formula,
                        depth: frame.depth + d,
                        subtree_flags: frame.subtree_flags,
                        label: String::new(),
                        work: Work::default(),
                        siblings: Siblings::Empty,
                        explored_siblings: vec![],
                    };
                    let mut prior = self.score.opening;
                    prior += self.score.downstream;
                    let mut p = Program::run_with_prior(&cf, cfg, macros, name, limit, prior)
                        .map_err(|e| format!("Policy {name} at depth {d}: {e}"))?;
                    if p.exploratory {
                        return Err(format!(
                            "Policy {name} used a non-preserving move at depth {d}"
                        ));
                    }
                    if p.stopped {
                        edge.ready = Some(cf.formula);
                        self.pause(edge, frame, cfg, Some(&p));
                        break;
                    }
                    self.record(&p, d);
                    self.score.downstream += p.work;
                    trail.undo = std::mem::take(&mut p.undo);
                    if let Some(v) = p.terminal {
                        if v == "SAT" {
                            self.score.sat = true;
                            self.score.model =
                                Some(p.model.unwrap_or_else(|| vec![0; p.formula.num_vars + 1]));
                        }
                    } else if let Some(choice) = p.branch {
                        if d >= 256 {
                            if !cfg.solo {
                                return Err("Policy exceeded 256 decision levels. Add a depth guard or solve".into());
                            }
                            self.score.stopped = true;
                            self.incomplete(
                                &p.formula,
                                "max_depth",
                                cf.depth,
                                self.stack.len() as u64 + 1,
                            );
                        } else {
                            self.split(p.formula, choice, p.recurse, d, Arc::new(trail));
                            continue;
                        }
                    } else {
                        self.finish(
                            &p.formula,
                            p.finish,
                            make_rfs_cfg(&cf, cfg, false, limit),
                            cfg.solo,
                            d,
                            frame.depth,
                        );
                    }
                } else {
                    self.finish(
                        &formula,
                        None,
                        make_rfs_cfg(frame, cfg, true, limit),
                        false,
                        d,
                        frame.depth,
                    );
                }
                self.capture(&trail);
            }
            let stop = self.score.stopped || (self.score.sat && !cfg.eval_all_branches);
            if stop || self.stack.last().is_none_or(|e| e.depth == 1) {
                self.close_branch();
            }
            if stop {
                break;
            }
        }
        Ok(())
    }
}

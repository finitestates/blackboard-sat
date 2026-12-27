//! Depth-first execution of recursive Pilot policies. No Rust recursion across decisions.
use super::*;
use super::program::{Finish, Macros, Program};
use crate::rfs::measured_leaf;

struct Edge {
    parent: Arc<Formula>,
    lit: Lit,
    policy: Option<String>,
    depth: usize,
}

#[derive(Default)]
pub(super) struct Search {
    pub score: Score,
    pub selector_ns: u128,
    pub policy_nodes: u64,
    pub policy_splits: u64,
    pub leaf_calls: u64,
    pub native_calls: u64,
    pub max_depth: usize,
}

impl Search {
    fn exhausted(&mut self, limit: Option<u64>) -> bool {
        if limit.is_some_and(|lim| self.score.ticks() >= lim) {
            self.score.stopped = true;
            self.score.stop_reason = Some("cutoff");
        }
        self.score.stopped
    }

    fn record_incomplete(&mut self, f: &Formula, reason: &'static str, depth: usize, extra_open: u64) {
        self.score.incomplete = true;
        if self.score.stopped || self.score.stop_reason.is_none() {
            self.score.stop_reason = Some(reason);
        }
        self.score.open_branches = self.score.open_branches.saturating_add(extra_open);
        if self.score.residual.is_none() {
            self.score.residual = Some(ResidualSummary::of(f, depth, self.score.ticks()));
        }
    }

    fn finish(&mut self, f: &Formula, mode: Option<Finish>, config: RfsConfig, solo: bool, depth: usize) {
        if self.exhausted(config.max_cache_ticks) {
            self.record_incomplete(f, "cutoff", depth, 1);
            return;
        }
        if mode == Some(Finish::Leaf) {
            self.leaf_calls += 1;
            let (model, leaf) = measured_leaf(f);
            self.score.leaf.merge(&leaf);
            self.score.downstream += leaf.work;
            self.score.sat |= model.is_some();
        } else if solo {
            self.record_incomplete(f, "no_finish", depth, 1);
        } else {
            self.native_calls += 1;
            self.score.solve(f, config);
        }
    }

    pub fn evaluate(root: &Program, frame: &PilotFrame, cfg: &PilotConfig,
                    macros: &Macros, limit: Option<u64>) -> Result<Self, String> {
        let mut search = Self {
            score: Score { opening: root.work, all_branches: cfg.eval_all_branches,
                           ..Score::default() },
            policy_nodes: 1,
            selector_ns: root.selectors.as_nanos(),
            ..Self::default()
        };
        let Some(first) = root.branch else {
            search.score.nodes = 1;
            search.finish(&root.formula, root.finish, make_rfs_cfg(frame, cfg, false, limit), cfg.solo, frame.depth);
            return Ok(search);
        };
        if root.exploratory && root.recurse.is_some() {
            return Err("Recursive search requires a problem-preserving opening".into());
        }
        search.score.nodes = 1;
        search.score.splits = 1;
        search.policy_splits = 1;
        let parent = Arc::new(root.formula.clone());
        let branch_lits = [first, lit_neg(first)];
        for (bi, &lit) in branch_lits.iter().enumerate() {
            if search.exhausted(limit) {
                let remaining = (branch_lits.len() - bi) as u64;
                search.record_incomplete(&root.formula, "cutoff", frame.depth, remaining);
                break;
            }
            let before = search.score.ticks();
            let nodes = search.score.nodes;
            let splits = search.score.splits;
            // Keep the first child's witness separate from the second child's verdict.
            let earlier_incomplete = std::mem::take(&mut search.score.incomplete);
            let earlier_sat = std::mem::take(&mut search.score.sat);
            let mut stack = vec![Edge {
                parent: parent.clone(), lit, policy: root.recurse.clone(), depth: 1,
            }];
            while let Some(edge) = stack.pop() {
                if search.exhausted(limit) {
                    let remaining = (stack.len() + 1 + (branch_lits.len() - bi - 1)) as u64;
                    search.record_incomplete(&edge.parent, "cutoff", frame.depth + edge.depth, remaining);
                    break;
                }
                search.max_depth = search.max_depth.max(edge.depth);
                let child = restrict_formula_lits(&edge.parent, &[edge.lit]);
                let cost = transform_work(&edge.parent, child.as_ref());
                if edge.depth == 1 { search.score.opening += cost; }
                else { search.score.downstream += cost; }
                let Some(formula) = child else { continue; };
                if formula.input_lits() == 0 {
                    search.score.sat = true;
                } else if let Some(name) = edge.policy {
                    if search.exhausted(limit) {
                        let remaining = (stack.len() + 1 + (branch_lits.len() - bi - 1)) as u64;
                        search.record_incomplete(&formula, "cutoff", frame.depth + edge.depth, remaining);
                        break;
                    }
                    let child_frame = PilotFrame {
                        formula, depth: frame.depth.saturating_add(edge.depth),
                        subtree_flags: frame.subtree_flags, label: String::new(),
                        work: Work::default(), siblings: Siblings::Empty,
                        explored_siblings: Vec::new(),
                    };
                    let mut prior = search.score.opening;
                    prior += search.score.downstream;
                    let p = Program::run_with_prior(&child_frame, cfg, macros, &name, limit, prior)
                        .map_err(|e| format!("Policy {name} at depth {}: {e}", edge.depth))?;
                    if p.exploratory {
                        return Err(format!("Policy {name} used a non-preserving move at depth {}", edge.depth));
                    }
                    search.selector_ns += p.selectors.as_nanos();
                    search.policy_nodes += 1;
                    search.score.nodes += 1;
                    search.score.downstream += p.work;
                    if p.stopped {
                        search.score.stopped = true;
                        let reason = p.stop_reason.unwrap_or("cutoff");
                        let remaining = (stack.len() + 1 + (branch_lits.len() - bi - 1)) as u64;
                        search.record_incomplete(&p.formula, reason, child_frame.depth, remaining);
                        break;
                    }
                    if let Some(v) = p.terminal {
                        search.score.sat |= v == "SAT";
                    } else if let Some(choice) = p.branch {
                        if edge.depth >= 256 {
                            if cfg.solo {
                                search.score.stopped = true;
                                let remaining = (stack.len() + 1 + (branch_lits.len() - bi - 1)) as u64;
                                search.record_incomplete(&p.formula, "max_depth", child_frame.depth, remaining);
                                break;
                            }
                            return Err("Policy exceeded 256 decision levels. Add a depth guard or solve".into());
                        }
                        search.policy_splits += 1;
                        search.score.splits += 1;
                        let local = Arc::new(p.formula);
                        for lit in [lit_neg(choice), choice] {
                            stack.push(Edge { parent: local.clone(), lit, policy: p.recurse.clone(),
                                              depth: edge.depth + 1 });
                        }
                    } else {
                        search.finish(&p.formula, p.finish, make_rfs_cfg(&child_frame, cfg, false, limit), cfg.solo, child_frame.depth);
                    }
                } else if cfg.solo {
                    // One-shot eval-var boundary: never delegate to RFS in solo mode.
                    search.record_incomplete(&formula, "eval_var_boundary", frame.depth + edge.depth, 1);
                } else {
                    // A one-shot eval-var inside a policy delegates its children to RFS.
                    search.finish(&formula, None, make_rfs_cfg(frame, cfg, true, limit), false, frame.depth + edge.depth);
                }
                if search.score.stopped || (search.score.sat && !cfg.eval_all_branches) { break; }
            }
            let verdict = search.score.verdict().to_string();
            search.score.incomplete |= earlier_incomplete;
            search.score.sat |= earlier_sat;
            search.score.branches.push((format!("[{:+}]", lit_to_dimacs(lit)), verdict,
                search.score.nodes - nodes, search.score.splits - splits, search.score.ticks() - before));
            if search.score.stopped || (search.score.sat && !cfg.eval_all_branches) { break; }
        }
        Ok(search)
    }
}

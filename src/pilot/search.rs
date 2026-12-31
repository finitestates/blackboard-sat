//! Iterative policy DFS. Pending siblings share their parent and reconstruction trail.
mod checkpoint;
mod diagnostics;
use super::program::{BranchStep, Finish, Macros, Program, SplitKind};
use super::*;
use crate::reduce::UndoStack;
use crate::rfs::measured_leaf;
use diagnostics::OpenStats;

// Live DFS and checkpoint replay must dispatch the same anonymous policy.
fn policy_source<'a>(name: &'a str, root_source: &'a str) -> &'a str {
    if name == "__root__" {
        root_source
    } else {
        name
    }
}

#[derive(Clone)]
struct Trail {
    prior: History,
    previous: Option<(Arc<Trail>, BranchStep)>,
    undo: UndoStack,
    // Derived on replay. Only one charge per ancestor, regardless of siblings.
    retained: usize,
}

impl Trail {
    fn lift(&self, model: &mut [u8]) {
        let mut current = self;
        loop {
            current.undo.reconstruct_self(model);
            let Some((parent, step)) = &current.previous else {
                break;
            };
            step.lift(model);
            current = parent;
        }
    }

    fn lift_steps<'a>(&'a self, steps: usize, model: &mut [u8]) -> &'a Trail {
        let mut current = self;
        for _ in 0..steps {
            current.undo.reconstruct_self(model);
            let Some((parent, step)) = &current.previous else {
                break;
            };
            step.lift(model);
            current = parent;
        }
        current
    }
}

#[derive(Clone, Default)]
struct AndGroup {
    compact: bool,
    depth: usize,
    stack_base: usize,
    remaining: usize,
    cur_comp: usize,
    open_before: u64,
    comp_vars: Vec<Vec<usize>>,
    merged_model: Vec<u8>,
}

#[derive(Clone)]
struct Edge {
    component: Option<Arc<Formula>>,
    path: memory::Bank,
    trail_lits: memory::TrailLits,
    after: Option<Arc<str>>,
    parent: Arc<Formula>,
    trail: Arc<Trail>,
    step: BranchStep,
    policy: Option<String>,
    depth: usize,
    ready: Option<Formula>,
}

#[derive(Clone, Default)]
struct Visit {
    before: memory::Child,
    path: memory::Bank,
    trail: memory::TrailLits,
    lit: i64,
    cost: u64,
    nodes: u64,
    open: u64,
    satisfied: bool,
    removed: u64,
    imbalance: u64,
    after: Option<Arc<str>>,
}
#[derive(Default, Clone)]
struct Depth {
    weight: f64,
    profile: flight::Profile,
    owner: String,
    split_name: String,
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

#[derive(Clone, Default)]
struct Branch {
    step: BranchStep,
    cost: u64,
    nodes: u64,
    splits: u64,
    sat: bool,
    incomplete: bool,
}

#[derive(Default, Clone)]
pub(super) struct Search {
    scc_cost: u64,
    equivs: u64,
    leaf_cost: u64,
    pub memory: memory::Memory,
    visits: Vec<Visit>,
    and_stack: Vec<AndGroup>,
    restarts: u64,
    root_prior: Option<History>,
    counts: BTreeMap<String, u64>,
    pub score: Score,
    last: String,
    last_cost: u64,
    last_depth: usize,
    completed: u64,
    covered: f64,
    min_vars: Option<usize>,
    open: OpenStats,
    progress: Vec<String>,
    sampled_bucket: u64,
    dropped_samples: u64,
    pub selector_ns: u128,
    pub selector_cost: u64,
    pub policy_nodes: u64,
    pub policy_splits: u64,
    pub leaf_calls: u64,
    pub native_calls: u64,
    pub max_depth: usize,
    pub witness: Option<Vec<u8>>,
    depths: BTreeMap<usize, Depth>,
    stack: Vec<Edge>,
    branch: Option<Branch>,
    graph_node: u64,
    graph_cost: u64,
    scc_history: adaptive::Window,
    probes: adaptive::Window,
    recent: u32,
    samples: u32,
    pub paused: Option<Box<Search>>,
}

impl Search {
    fn frontier_slots(&self) -> usize {
        // Edges at the same depth share a path, trail and frozen hook.
        // Policy names are owned by individual edges.
        let mut held = self.stack.len() + self.visits.len();
        let mut edges = self.stack.as_slice();
        while let Some(e) = edges.first() {
            let count = edges.partition_point(|other| other.depth == e.depth);
            held += count * e.policy.as_ref().map_or(0, |s| s.len().div_ceil(128))
                + e.path.len()
                + e.trail_lits.len().div_ceil(32)
                + e.after.as_ref().map_or(0, |s| s.len().div_ceil(128));
            edges = &edges[count..];
        }
        for v in &self.visits {
            held += v.path.len()
                + v.trail.len().div_ceil(32)
                + v.after.as_ref().map_or(0, |s| s.len().div_ceil(128));
        }
        held
    }
    fn observe(&mut self, conflict: bool) {
        self.recent = (self.recent << 1) | u32::from(conflict);
        self.samples = (self.samples + 1).min(32);
    }
    fn raw_work(&self) -> Work {
        let mut w = self.score.opening;
        w += self.score.downstream;
        for d in self.depths.values() {
            w += d.profile.metered;
        }
        w
    }
    fn prior(&self, limits: FlightLimits, solver_limit: Option<u64>) -> History {
        let mut work = self.score.opening;
        work += self.score.downstream;
        History {
            memory: self.memory.clone(),
            counts: self.counts.clone(),
            limits,
            solver_limit,
            work,
            selectors: self.selector_cost,
            nodes: self.policy_nodes,
            graph_node: self.graph_node,
            graph_cost: self.graph_cost,
            scc_history: self.scc_history.clone(),
            probes: self.probes.clone(),
            bits: self.recent,
            samples: self.samples,
        }
    }

    pub fn fallback_report(&self, json: bool) -> String {
        let mut total = 0;
        let mut reasons = Vec::new();
        for (key, row) in self.combined_profile().rows {
            if let Some(reason) = key.strip_prefix("reason:") {
                total += row.calls;
                reasons.push(format!(r#""{}":{}"#, json_escape(reason), row.calls));
            }
        }
        let rows = reasons.join(",");
        if json {
            format!(r#"{{"event":"fallbacks","total":{total},"reasons":{{{rows}}}}}"#)
        } else {
            format!("Fallbacks {total}  {rows}")
        }
    }

    pub fn profile_json(&self, cfg: &PilotConfig, limit: Option<u64>) -> String {
        let mut all = self.combined_profile();
        all.last.clone_from(&self.last);
        let solver = self.score.cost();
        let excess = solver
            .saturating_add(self.selector_cost)
            .saturating_sub(cfg.flight.budget(limit).unwrap_or(u64::MAX));
        let mut json = all.json();
        json.pop();
        json.push_str(&format!(
            r#","registers":{},"last_child":{}"#,
            self.memory.json(),
            self.memory.child.json()
        ));
        json.push_str(&format!(r#","overshoot_cost":{excess}}}"#));
        json
    }
    pub(in crate::pilot) fn operations(&self) -> BTreeMap<String, u64> {
        self.combined_profile()
            .rows
            .into_iter()
            .filter(|(k, _)| !k.starts_with("macro:"))
            .map(|(k, v)| (k, v.cost))
            .collect()
    }
    pub(in crate::pilot) fn breakdown(&self) -> String {
        let profile = self.combined_profile();
        let ops = profile
            .rows
            .iter()
            .filter(|(k, _)| !k.starts_with("macro:"))
            .map(|(k, v)| format!(r#""{}":{}"#, json_escape(k), v.cost))
            .collect::<Vec<_>>()
            .join(",");
        let mut sizes = BTreeMap::new();
        for d in self.depths.values() {
            for (n, count) in &d.leaves {
                *sizes.entry(*n).or_insert(0u64) += count;
            }
        }
        let hist = sizes
            .iter()
            .map(|(k, v)| format!(r#""{k}":{v}"#))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#""selector_cost":{},"operations":{{{ops}}},"leaf_sizes":{{{hist}}},"registers":{}"#,
            self.selector_cost,
            self.memory.json()
        )
    }
    pub fn telemetry(&self) -> String {
        let rows=self.depths.iter().map(|(d,r)|{
            let hist=r.leaves.iter().map(|(n,k)|format!(r#""{n}":{k}"#)).collect::<Vec<_>>().join(",");
            format!(r#"{{"depth":{d},"policy_nodes":{},"splits":{},"immediate_conflicts":{},"terminal_sat":{},"terminal_unsat":{},"t0_sat":{},"t0_unsat":{},"pass_lits_removed":{},"leaf_sizes":{{{hist}}},"sibling_pairs":{},"sibling_lit_gap_sum":{},"profile":{}}}"#,r.nodes,r.splits,r.conflicts,r.sat,r.unsat,r.t0_sat,r.t0_unsat,r.removed,r.pairs,r.imbalance,r.profile.json())
        }).collect::<Vec<_>>().join(",");
        format!(r#"[{rows}]"#)
    }

    fn record(&mut self, p: &Program, d: usize) {
        if let Some(min) = &mut self.min_vars {
            let vars = if p.terminal.is_some() || p.formula.unsat_on_load {
                0
            } else {
                p.formula.active_vars()
            };
            *min = (*min).min(vars);
            if vars > 0 {
                self.open.record(vars, p.formula.input_lits());
            }
        }
        let r = self.depths.entry(d).or_default();
        self.max_depth = self.max_depth.max(d);
        self.memory = p.memory.clone();
        self.scc_cost += p
            .selector_cache
            .profile
            .rows
            .get("scc")
            .map_or(0, |r| r.cost);
        self.equivs += p
            .selector_cache
            .profile
            .probes
            .get("scc_equivs")
            .copied()
            .unwrap_or(0);
        self.policy_nodes += 1;
        self.score.nodes += 1;
        r.nodes += 1;
        r.removed += p.removed;
        self.graph_node = p.graph_node;
        self.graph_cost = p.graph_cost;
        self.scc_history = p.scc_history.clone();
        self.probes = p.probes.clone();
        r.profile.merge(&p.selector_cache.profile);
        for (key, row) in &p.selector_cache.profile.rows {
            let delta = if key.starts_with('@') {
                row.misses
            } else if key.starts_with("attempt:") || key.starts_with("recovered:") {
                row.calls
            } else {
                continue;
            };
            if delta > 0 {
                *self.counts.entry(key.clone()).or_default() += delta;
            }
        }
        if !p.selector_cache.profile.last.is_empty() {
            self.last.clone_from(&p.selector_cache.profile.last);
            self.last_cost = p.selector_cache.profile.last_cost;
            self.last_depth = d;
        }
        r.owner.clone_from(&p.owner);
        if p.branch.is_some() {
            r.split_name = p
                .steps
                .last()
                .and_then(|s| s.split_whitespace().next())
                .unwrap_or("split")
                .into();
        }
        self.selector_ns += p.selectors.as_nanos();
        self.selector_cost += p.selector_cost;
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
        choice: SplitKind,
        policy: Option<String>,
        after: Option<Arc<str>>,
        d: usize,
        trail: Arc<Trail>,
        cfg: &PilotConfig,
    ) -> Result<(), String> {
        let per_edge = 1 + policy.as_ref().map_or(0, |s| s.len().div_ceil(128));
        let held = self.frontier_slots()
            + self.memory.slots()
            + trail.retained
            + after.as_ref().map_or(0, |s| s.len().div_ceil(128));
        reserve_slots(
            held.saturating_add(per_edge.saturating_mul(choice.width())),
            cfg.live_slots,
        )?;
        self.stack
            .try_reserve(choice.width())
            .map_err(|_| "Frontier allocation failed")?;
        trace::decision(&self.memory, d);
        self.policy_splits += 1;
        self.score.splits += 1;
        self.depths.entry(d).or_default().splits += 1;
        if let SplitKind::Factor(ref comp_vars, compact) = choice {
            self.and_stack.push(AndGroup {
                compact,
                depth: d,
                stack_base: self.stack.len(),
                remaining: comp_vars.len(),
                cur_comp: 0,
                open_before: self.score.open_branches,
                comp_vars: comp_vars.iter().map(|(_, vars)| vars.clone()).collect(),
                merged_model: vec![0u8; formula.num_vars + 1],
            });
        }
        let parent = Arc::new(formula);
        self.depths.entry(d + 1).or_default().first_size = None;
        let children = choice.children();
        let branch_count = children.len();
        let (trace_kind, trace_data, trace_detail) = match &choice {
            SplitKind::Factor(_, compact) => (
                "factor",
                format!(
                    r#"{{"split_kind":"factor","branches":{branch_count},"compact":{compact}}}"#
                ),
                format!("factor compact={compact} components={branch_count}"),
            ),
            SplitKind::Lit(lit) => {
                let dl = lit_to_dimacs(*lit);
                (
                    "split",
                    format!(r#"{{"split_kind":"lit","branches":{branch_count},"lit":{dl}}}"#),
                    format!("split {dl} branches={branch_count}"),
                )
            }
            SplitKind::Eq(v1, v2) => (
                "split",
                format!(r#"{{"split_kind":"eq","branches":{branch_count},"vars":[{v1},{v2}]}}"#),
                format!("eqsplit {v1} {v2} branches={branch_count}"),
            ),
            SplitKind::Xor(vars) => (
                "split",
                format!(r#"{{"split_kind":"xor","branches":{branch_count},"vars":{vars:?}}}"#),
                format!("xorsplit {vars:?} branches={branch_count}"),
            ),
            SplitKind::Clause(lits) => {
                let dl: Vec<i32> = lits.iter().copied().map(lit_to_dimacs).collect();
                (
                    "split",
                    format!(r#"{{"split_kind":"clause","branches":{branch_count},"lits":{dl:?}}}"#),
                    format!("clausesplit {dl:?} branches={branch_count}"),
                )
            }
            SplitKind::Choice(lits) => {
                let dl: Vec<i32> = lits.iter().copied().map(lit_to_dimacs).collect();
                (
                    "split",
                    format!(r#"{{"split_kind":"choice","branches":{branch_count},"lits":{dl:?}}}"#),
                    format!("choicesplit {dl:?} branches={branch_count}"),
                )
            }
            SplitKind::Ms(_) => (
                "split",
                format!(r#"{{"split_kind":"ms","branches":{branch_count}}}"#),
                format!("cubesplit ms branches={branch_count}"),
            ),
            SplitKind::Cubes(_) => (
                "split",
                format!(r#"{{"split_kind":"cubes","branches":{branch_count}}}"#),
                format!("cubesplit branches={branch_count}"),
            ),
        };
        trace::record_with_data(
            self.policy_nodes.saturating_sub(1),
            d,
            trace_kind,
            0,
            || trace_data,
            || trace_detail,
        );
        let weight = if d == 0 { 1.0 } else { self.depths[&d].weight };
        self.depths.get_mut(&(d + 1)).unwrap().weight = weight / branch_count as f64;
        for step in children.into_iter().rev() {
            self.stack.push(Edge {
                component: choice.component(&step),
                path: self.memory.path.clone(),
                trail_lits: self.memory.trail.clone(),
                after: after.clone(),
                parent: parent.clone(),
                trail: trail.clone(),
                step,
                depth: d + 1,
                policy: policy.clone(),
                ready: None,
            });
        }
        Ok(())
    }

    fn incomplete(&mut self, f: &Formula, reason: &'static str, d: usize, count: u64) {
        if self.score.stopped || self.score.stop_reason.is_none() {
            self.score.stop_reason = Some(reason);
        }
        self.score.incomplete = true;
        self.score.open_branches += count;
        if self.score.residual.is_none() {
            self.score.residual = Some(ResidualSummary::of(f, d, self.score.cost()));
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
        let before = self.score.cost();
        if let Some(Finish::Leaf(active)) = mode {
            self.leaf_calls += 1;
            *self
                .depths
                .entry(d)
                .or_default()
                .leaves
                .entry(active)
                .or_default() += 1;
            let (model, leaf) = measured_leaf(f);
            self.score.leaf.merge(&leaf);
            self.score.downstream += leaf.work;
            self.leaf_cost += self.score.cost() - before;
            self.score.sat |= model.is_some();
            self.score.model = model;
        } else if solo {
            self.incomplete(f, "no_finish", base + d, 1);
        } else {
            self.native_calls += 1;
            self.score.solve(f, config);
        }
        if matches!(mode, Some(Finish::Leaf(_))) || !solo {
            if mode.is_some() {
                trace::attribute(d, self.score.cost() - before);
            }
            let r = self.depths.entry(d).or_default();
            let name = if matches!(mode, Some(Finish::Leaf(_))) {
                "solve-leaf"
            } else {
                "solve"
            };
            r.profile.charge(name, &r.owner, self.score.cost() - before);
            self.last = name.into();
            self.last_cost = self.score.cost() - before;
            self.last_depth = d;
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

    fn capture_at(&mut self, trail: &Trail, mut cur_depth: usize) {
        let Some(mut m) = self.score.model.take() else {
            return;
        };
        let mut cur_trail = trail;
        while let Some(group) = self.and_stack.last_mut() {
            let steps = cur_depth.saturating_sub(group.depth);
            cur_trail = cur_trail.lift_steps(steps, &mut m);
            let completed = group.depth..cur_depth;
            cur_depth = group.depth;
            let comp_idx = group.cur_comp;
            for (i, &v) in group.comp_vars[comp_idx].iter().enumerate() {
                let src = if group.compact { i + 1 } else { v };
                if v < group.merged_model.len() && src < m.len() {
                    group.merged_model[v] = m[src];
                }
            }
            // A component witness proves only the visits below its AND boundary.
            for visit in &mut self.visits[completed] {
                visit.satisfied = true;
            }
            let depth = self.depths.get_mut(&group.depth).unwrap();
            let row = &mut depth.profile;
            let n = group.comp_vars[comp_idx].len() as u64;
            row.bill(
                "factor:merge",
                &depth.owner,
                Work::new(n + 1),
                &mut self.selector_cost,
                false,
            );
            trace::attribute(group.depth, row.last_cost);
            let comp_floor = group.stack_base + group.remaining - 1;
            self.stack.truncate(comp_floor);
            group.remaining -= 1;
            group.cur_comp += 1;
            if group.remaining > 0 {
                self.score.sat = false;
                return;
            }
            let done = self.and_stack.pop().unwrap();
            m = done.merged_model;
        }
        for visit in &mut self.visits[..cur_depth] {
            visit.satisfied = true;
        }
        self.score.sat = true;
        if self.witness.is_none() {
            cur_trail.lift(&mut m);
            self.witness = Some(m);
        }
    }

    fn do_restart(
        &mut self,
        frame: &PilotFrame,
        cfg: &PilotConfig,
        macros: &Macros,
        root_source: &str,
        limit: Option<u64>,
    ) -> Result<bool, String> {
        loop {
            if self.restarts >= 1024 {
                return Err("Search exceeded 1024 restarts".into());
            }
            self.restarts += 1;
            let discarded = (self.stack.len() + self.visits.len() + self.and_stack.len()) as u64;
            self.stack.clear();
            self.visits.clear();
            self.and_stack.clear();
            self.branch = None;
            self.covered = 0.0;
            self.memory.path = Default::default();
            self.memory.trail = Default::default();
            self.memory.frames.clear();
            self.memory.child = Default::default();

            let w = Work::new(1 + discarded);
            let profile = &mut self.depths.entry(0).or_default().profile;
            profile.bill("restart", "restart", w, &mut self.selector_cost, false);
            self.last = "restart".into();
            self.last_cost = profile.last_cost;
            self.last_depth = 0;
            let restart_num = self.restarts;
            trace::record_with_data(
                self.policy_nodes.saturating_sub(1),
                frame.depth,
                "restart",
                self.last_cost,
                || format!(r#"{{"restart":{restart_num},"discarded":{discarded}}}"#),
                || format!("restart #{restart_num} discarded={discarded}"),
            );

            if let Some(reason) = cfg
                .flight
                .stop(limit, self.score.cost(), self.selector_cost)
            {
                self.score.stopped = true;
                self.incomplete(&frame.formula, reason, frame.depth, 1);
                return Ok(false);
            }

            let prior = self.prior(cfg.flight, limit);
            self.root_prior = Some(prior.clone());
            let new_root = Program::run_with_prior(frame, cfg, macros, root_source, limit, prior)?;
            if new_root.exploratory {
                return Err("Recursive search requires a problem-preserving opening".into());
            }
            self.score.downstream += new_root.work;
            self.record(&new_root, 0);
            let trail = Arc::new(Trail {
                prior: Default::default(),
                previous: None,
                undo: new_root.undo.clone(),
                retained: new_root.undo_slots,
            });
            if new_root.stopped {
                self.score.stopped = true;
                self.incomplete(
                    &new_root.formula,
                    new_root.stop_reason.unwrap_or("cutoff"),
                    frame.depth,
                    1,
                );
                return Ok(false);
            }
            if new_root.restart {
                continue;
            }
            if let Some(v) = new_root.terminal {
                self.score.sat = v == "SAT";
                if self.score.sat {
                    self.score.model = Some(
                        new_root
                            .model
                            .clone()
                            .unwrap_or_else(|| vec![0; new_root.formula.num_vars + 1]),
                    );
                    self.capture(&trail);
                }
                return Ok(false);
            }
            if let Some(choice) = new_root.branch.clone() {
                self.split(
                    new_root.formula.clone(),
                    choice,
                    new_root.recurse.clone(),
                    new_root.after.clone(),
                    0,
                    trail,
                    cfg,
                )?;
                return Ok(true);
            }
            if let Some(reason) = cfg
                .flight
                .stop(limit, self.score.cost(), self.selector_cost)
            {
                self.score.stopped = true;
                self.incomplete(&new_root.formula, reason, frame.depth, 1);
                return Ok(false);
            }
            self.finish(
                &new_root.formula,
                new_root.finish,
                make_rfs_cfg(
                    frame,
                    cfg,
                    false,
                    cfg.flight.solver_limit(limit, self.selector_cost),
                ),
                cfg.solo,
                0,
                frame.depth,
            );
            self.capture(&trail);
            return Ok(false);
        }
    }

    fn close_branch(&mut self) {
        if let Some(b) = self.branch.take() {
            let s = &mut self.score;
            s.branches.push((
                b.step.label(),
                if matches!(b.step,BranchStep::Component{index,..} if !s.stopped && self.and_stack.first().is_some_and(|g| g.depth==0 && g.cur_comp>index)) { "SAT".into() } else { s.verdict().into() },
                s.nodes - b.nodes,
                s.splits - b.splits,
                s.cost() - b.cost,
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
        limit: Option<u64>,
    ) {
        let d = frame.depth + edge.depth;
        let f = partial
            .map(|p| &p.formula)
            .or(edge.ready.as_ref())
            .unwrap_or(&edge.parent);
        let reason = partial
            .and_then(|p| p.stop_reason)
            .or_else(|| {
                cfg.flight
                    .stop(limit, self.score.cost(), self.selector_cost)
            })
            .unwrap_or("cutoff");
        if cfg.solo && (reason.ends_with("cutoff") || reason.ends_with("_fuel")) {
            // Samples are command output, not checkpoint state.
            let progress = std::mem::take(&mut self.progress);
            let mut saved = self.clone();
            self.progress = progress;
            saved.dropped_samples = 0;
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
        details: bool,
    ) -> Result<Self, String> {
        if root.exploratory && (root.recurse.is_some() || root.restart) {
            return Err("Recursive search requires a problem-preserving opening".into());
        }
        let mut run = if let Some(saved) = resume {
            saved
        } else {
            let mut s = Self::default();
            if details {
                s.min_vars = Some(frame.formula.active_vars());
            }
            s.score.opening = root.work;
            s.score.all_branches = cfg.eval_all_branches;
            s.record(root, 0);
            // Native one-shot evaluations historically count only solver nodes.
            if !cfg.solo && root.recurse.is_none() && root.finish.is_none() {
                s.score.nodes = 0;
            }
            let trail = Arc::new(Trail {
                prior: Default::default(),
                previous: None,
                undo: root.undo.clone(),
                retained: root.undo_slots,
            });
            if root.stopped {
                s.score.stopped = true;
                s.incomplete(
                    &root.formula,
                    root.stop_reason.unwrap_or("cutoff"),
                    frame.depth,
                    1,
                );
            } else if root.restart {
                s.do_restart(frame, cfg, macros, &root.source, limit)?;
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
            } else if let Some(choice) = root.branch.clone() {
                s.split(
                    root.formula.clone(),
                    choice,
                    root.recurse.clone(),
                    root.after.clone(),
                    0,
                    trail,
                    cfg,
                )?;
                if !cfg.solo && root.recurse.is_none() {
                    s.score.splits = 0;
                }
            } else if let Some(reason) = cfg.flight.stop(limit, s.score.cost(), s.selector_cost) {
                s.score.stopped = true;
                s.incomplete(&root.formula, reason, frame.depth, 1);
            } else {
                s.finish(
                    &root.formula,
                    root.finish,
                    make_rfs_cfg(
                        frame,
                        cfg,
                        false,
                        cfg.flight.solver_limit(limit, s.selector_cost),
                    ),
                    cfg.solo,
                    0,
                    frame.depth,
                );
                s.capture(&trail);
            }
            s
        };
        if run.stack.is_empty()
            && !run.score.stopped
            && !run.score.incomplete
            && run.policy_splits == 0
        {
            run.completed = 1;
            run.covered = 1.0;
        }
        run.drive(frame, cfg, macros, &root.source, limit)?;
        run.commit_outcome(cfg, limit);
        if let Some(interval) = cfg.flight.sample {
            run.sample(interval, true);
            if let Some(saved) = &mut run.paused {
                saved.sampled_bucket = run.sampled_bucket;
            }
        }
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

    // Every candidate outcome, including final AND merges and hook returns,
    // passes here before it can become a published result.
    fn commit_outcome(&mut self, cfg: &PilotConfig, limit: Option<u64>) -> bool {
        if !self.score.stopped {
            if let Some(reason) = cfg
                .flight
                .stop(limit, self.score.cost(), self.selector_cost)
            {
                self.score.stopped = true;
                self.score.stop_reason = Some(reason);
                self.score.sat = false;
                self.score.model = None;
                self.witness = None;
                self.score.incomplete = true;
            }
        }
        self.score.stopped
    }

    fn drive(
        &mut self,
        frame: &PilotFrame,
        cfg: &PilotConfig,
        macros: &Macros,
        root_source: &str,
        limit: Option<u64>,
    ) -> Result<(), String> {
        while !self.stack.is_empty() {
            if let Some(interval) = cfg.flight.sample {
                self.sample(interval, false);
            }
            let mut edge = self.stack.pop().unwrap();
            let d = edge.depth;
            if cfg
                .flight
                .stop(limit, self.score.cost(), self.selector_cost)
                .is_some()
            {
                self.pause(edge, frame, cfg, None, limit);
                break;
            }
            if d == 1 && self.branch.is_none() {
                self.branch = Some(Branch {
                    step: edge.step.clone(),
                    cost: self.score.cost(),
                    nodes: self.score.nodes,
                    splits: self.score.splits,
                    sat: std::mem::take(&mut self.score.sat),
                    incomplete: std::mem::take(&mut self.score.incomplete),
                });
            }
            self.max_depth = self.max_depth.max(d);
            trace::edge(d, &edge.step);
            self.memory.path = edge.path.clone();
            let step_lit = edge.step.decision_lit();
            reserve_slots(
                self.frontier_slots()
                    + edge.trail.retained
                    + self.memory.slots()
                    + 2
                    + edge.after.as_ref().map_or(0, |s| s.len().div_ceil(128)),
                cfg.live_slots,
            )?;
            let mut next_trail = (*edge.trail_lits).clone();
            next_trail.push(step_lit);
            self.memory.trail = Arc::new(next_trail);
            let child = if edge.ready.is_some() {
                edge.ready.take()
            } else {
                let mut decision = edge.step.decision();
                if let BranchStep::Component { index, .. } = edge.step {
                    let group = self.and_stack.last().ok_or("Missing component group")?;
                    if group.compact {
                        decision.ids =
                            Arc::new(group.comp_vars[index].iter().map(|&v| v as i64).collect());
                    }
                }
                let mapped = decision.ids.len() as u64;
                let width = decision.cube.len() as u64;
                self.memory.frames.push(decision);
                let child = match &edge.component {
                    Some(f) => Some((**f).clone()),
                    None => edge.step.apply(&edge.parent)?,
                };
                let size = child.as_ref().map_or(0, Formula::input_lits);
                self.visits.push(Visit {
                    before: memory::Child {
                        work: self.raw_work(),
                        solver_cost: self.score.cost(),
                        selector_cost: self.selector_cost,
                        leaf_cost: self.leaf_cost,
                        scc_cost: self.scc_cost,
                        equivs: self.equivs,
                        splits: self.score.splits,
                        leaf_calls: self.leaf_calls,
                        ..Default::default()
                    },
                    path: edge.path.clone(),
                    trail: edge.trail_lits.clone(),
                    lit: step_lit,
                    cost: self.score.cost() + self.selector_cost,
                    nodes: self.score.nodes,
                    open: self.score.open_branches,
                    satisfied: false,
                    removed: edge.parent.input_lits().saturating_sub(size) as u64,
                    imbalance: self.depths[&d]
                        .first_size
                        .map_or(0, |v| v.abs_diff(size) as u64),
                    after: edge.after.clone(),
                });

                let before = self.score.cost();
                let mut cost = match &edge.component {
                    Some(f) => transform_work(f, Some(f)),
                    None => transform_work(&edge.parent, child.as_ref()),
                };
                cost.tick(width + mapped);
                if d == 1 {
                    self.score.opening += cost;
                } else {
                    self.score.downstream += cost;
                }
                let parent = &self.depths[&(d - 1)];
                let (name, owner) = (parent.split_name.clone(), parent.owner.clone());
                let row = self.depths.entry(d).or_default();
                row.profile
                    .charge(&name, &owner, self.score.cost() - before);
                trace::attribute(d - 1, self.score.cost() - before);
                self.last = name;
                self.last_cost = self.score.cost() - before;
                self.last_depth = d;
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
            if let Some(min) = &mut self.min_vars {
                *min = (*min).min(child.as_ref().map_or(0, Formula::active_vars));
            }
            let open_before = self.score.open_branches;
            let mut conflict = child.is_none();
            if let Some(formula) = child {
                let mut trail = Trail {
                    prior: self.prior(cfg.flight, limit),
                    previous: Some((edge.trail.clone(), edge.step.clone())),
                    undo: Default::default(),
                    retained: edge.trail.retained + edge.trail.prior.memory.slots(),
                };
                if formula.input_lits() == 0 && (cfg.solo || edge.policy.is_some() || d > 1) {
                    self.score.sat = true;
                    self.score.model = Some(vec![0; formula.num_vars + 1]);
                } else if edge.policy.is_none() && cfg.solo {
                    self.incomplete(&formula, "eval_var_boundary", frame.depth + d, 1);
                } else if cfg
                    .flight
                    .stop(limit, self.score.cost(), self.selector_cost)
                    .is_some()
                {
                    edge.ready = Some(formula);
                    self.pause(edge, frame, cfg, None, limit);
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
                    let prior = trail.prior.clone();
                    let mut p = Program::run_reserved(
                        &cf,
                        cfg,
                        macros,
                        policy_source(name, root_source),
                        limit,
                        prior,
                        self.frontier_slots() + trail.retained,
                    )
                    .map_err(|e| format!("Policy {name} at depth {d}: {e}"))?;
                    if p.exploratory {
                        return Err(format!(
                            "Policy {name} used a non-preserving move at depth {d}"
                        ));
                    }
                    if p.stopped {
                        edge.ready = Some(cf.formula);
                        self.pause(edge, frame, cfg, Some(&p), limit);
                        break;
                    }
                    self.record(&p, d);
                    self.score.downstream += p.work;
                    trail.retained += p.undo_slots;
                    trail.undo = std::mem::take(&mut p.undo);
                    if p.restart {
                        if self.do_restart(frame, cfg, macros, root_source, limit)? {
                            continue;
                        } else {
                            break;
                        }
                    }
                    if let Some(v) = p.terminal {
                        conflict = v == "UNSAT";
                        if v == "SAT" {
                            self.score.sat = true;
                            self.score.model =
                                Some(p.model.unwrap_or_else(|| vec![0; p.formula.num_vars + 1]));
                        }
                    } else if let Some(choice) = p.branch {
                        if d >= cfg.flight.max_depth {
                            if !cfg.solo {
                                return Err(format!("Policy exceeded {} decision levels. Add a depth guard or solve",cfg.flight.max_depth));
                            }
                            self.score.stopped = true;
                            self.incomplete(
                                &p.formula,
                                "max_depth",
                                cf.depth,
                                self.stack.len() as u64 + 1,
                            );
                        } else {
                            self.observe(false);
                            self.split(
                                p.formula,
                                choice,
                                p.recurse,
                                p.after,
                                d,
                                Arc::new(trail),
                                cfg,
                            )?;
                            continue;
                        }
                    } else {
                        self.finish(
                            &p.formula,
                            p.finish,
                            make_rfs_cfg(
                                &cf,
                                cfg,
                                false,
                                cfg.flight.solver_limit(limit, self.selector_cost),
                            ),
                            cfg.solo,
                            d,
                            frame.depth,
                        );
                        conflict =
                            p.finish.is_some() && self.score.model.is_none() && !self.score.stopped;
                    }
                } else {
                    self.finish(
                        &formula,
                        None,
                        make_rfs_cfg(
                            frame,
                            cfg,
                            true,
                            cfg.flight.solver_limit(limit, self.selector_cost),
                        ),
                        false,
                        d,
                        frame.depth,
                    );
                }
                self.capture_at(&trail, d);
            }
            if !self.score.stopped && !self.score.sat {
                while let Some(group) = self.and_stack.last() {
                    let comp_floor = group.stack_base + group.remaining - 1;
                    if self.stack.len() == comp_floor {
                        let done = self.and_stack.pop().unwrap();
                        if self.score.open_branches > done.open_before {
                            self.score.open_branches += (done.remaining - 1) as u64;
                        }
                        self.stack.truncate(done.stack_base);
                    } else {
                        break;
                    }
                }
            }
            if !self.score.stopped && self.score.open_branches == open_before {
                self.completed += 1;
                self.covered += self.depths[&d].weight;
            }
            self.observe(conflict);
            let stop = self.score.stopped || (self.score.sat && !cfg.eval_all_branches);
            if !self.score.stopped {
                let next = if stop {
                    0
                } else {
                    self.stack.last().map_or(0, |e| e.depth)
                };
                while !self.visits.is_empty() && self.visits.len() >= next {
                    let depth = self.visits.len();
                    let v = self.visits.pop().unwrap();
                    self.memory.path = v.path;
                    self.memory.trail = v.trail;
                    let decision = self.memory.frames.pop().ok_or("Missing decision frame")?;
                    if self.score.open_branches != v.open {
                        continue;
                    }
                    self.memory.child = memory::Child {
                        work: self.raw_work().delta(v.before.work),
                        decision,
                        solver_cost: self.score.cost().saturating_sub(v.before.solver_cost),
                        selector_cost: self.selector_cost.saturating_sub(v.before.selector_cost),
                        leaf_cost: self.leaf_cost.saturating_sub(v.before.leaf_cost),
                        scc_cost: self.scc_cost.saturating_sub(v.before.scc_cost),
                        equivs: self.equivs.saturating_sub(v.before.equivs),
                        splits: self.score.splits.saturating_sub(v.before.splits),
                        leaf_calls: self.leaf_calls.saturating_sub(v.before.leaf_calls),

                        depth,
                        lit: v.lit,
                        cost: (self.score.cost() + self.selector_cost).saturating_sub(v.cost),
                        nodes: self.score.nodes.saturating_sub(v.nodes),
                        conflict: !v.satisfied,
                        removed: v.removed,
                        imbalance: v.imbalance,
                    };
                    trace::returned(depth, &self.memory.child);
                    if let Some(name) = v.after {
                        let start = Instant::now();
                        let mut w = Work::new(1);
                        let retained =
                            self.frontier_slots() + edge.trail.retained + name.len().div_ceil(128);
                        let writes = super::program::run_hook(
                            &mut self.memory,
                            macros,
                            &name,
                            &mut w,
                            cfg,
                            retained,
                        );
                        let hook_name = name.split('(').next().unwrap_or(&name);
                        let profile = &mut self
                            .depths
                            .get_mut(&depth)
                            .ok_or("Invalid hook depth")?
                            .profile;
                        profile.bill("after", hook_name, w, &mut self.selector_cost, false);
                        let writes = writes?;
                        *profile.invocations.entry(hook_name.to_owned()).or_default() += 1;
                        self.last = "after".into();
                        self.last_cost = profile.last_cost;
                        self.last_depth = depth;
                        trace::attribute(depth - 1, self.last_cost);
                        self.selector_ns += start.elapsed().as_nanos();
                        let child_json = self.memory.child.json();
                        trace::record_with_data(
                            self.policy_nodes.saturating_sub(1),
                            frame.depth + depth,
                            "after",
                            self.last_cost,
                            || {
                                format!(
                                    r#"{{"hook":"{}","child":{child_json},"writes":{}}}"#,
                                    json_escape(hook_name),
                                    json_str_slice(&writes)
                                )
                            },
                            || format!("{name} {child_json} {}", writes.join(", ")),
                        );
                    }
                }
            }
            let stop = if stop || self.stack.is_empty() {
                self.commit_outcome(cfg, limit) || stop
            } else {
                false
            };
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

//! Native T0 and Pilot share initialization, atomic sweeps and SCC analysis.
//! Only the caller decides which operations to schedule and when to repeat.
use super::*;

pub(super) fn prepare_reduction<'a>(
    original: &Formula,
    bb: &'a Arc<GlobalBlackboard>,
    cfg: ReduceConfig,
    scratch: &'a mut ReduceScratch,
) -> Result<ReduceCtx<'a>, ReduceStats> {
    let mut stats = ReduceStats {
        init_vars: original.active_vars(),
        init_clauses: original.num_clauses() + original.unit_lits.len(),
        init_lits: original.input_lits(),
        ..ReduceStats::default()
    };

    if original.unsat_on_load || bb.is_unsat() {
        bb.mark_unsat();
        stats.solved_by = Some("parse_unsat");
        finalize_reduce_stats(
            &mut stats,
            original,
            ReduceStopReason::TerminalUnsat,
            cfg.trace_context,
        );
        return Err(stats);
    }

    for &u in &original.unit_lits {
        stats.work.literal_reads += 1;
        stats.work.word_ops += 1;
        if bb.publish_unit(u) == PublishRes::GlobalUnsat {
            stats.solved_by = Some("init_unit_unsat");
            finalize_reduce_stats(
                &mut stats,
                original,
                ReduceStopReason::TerminalUnsat,
                cfg.trace_context,
            );
            return Err(stats);
        }
    }

    scratch.ensure_vars(original.num_vars);
    scratch.recorded_bb[..=original.num_vars].fill(false);
    scratch.eliminated_var[..=original.num_vars].fill(false);
    scratch.fl_probe.clear_cache();

    stats.work.bytes_copied += original.payload_bytes() + 2 * (original.num_vars as u64 + 1);
    Ok(ReduceCtx {
        cur: original.clone(),
        orig_vars: original.num_vars,
        bb,
        undo: UndoStack::default(),
        cfg,
        scratch,
        stats,
        xor: None,
        amo: None,
    })
}

fn lift_cost(stats: &mut ReduceStats, n: usize, undo: &UndoStack) {
    stats.work.word_ops += n as u64 + undo.ops.len() as u64;
    stats.work.bytes_copied += n as u64 + 1;
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum SccMode {
    Full,
    Equiv,
    Solve,
}
#[derive(Default)]
pub(crate) struct ResidualCounts {
    pub active: bool,
    pub lengths: bool,
    pub binary: bool,
    pub mixed: bool,
    seen: Vec<bool>,
    pub n: u64,
    pub m2: u64,
    pub m3: u64,
    pub long: u64,
}
impl ResidualCounts {
    pub(super) fn observe(&mut self, c: &[Lit], w: &mut Work) {
        if self.lengths {
            match c.len() {
                2 => self.m2 += 1,
                3 => self.m3 += 1,
                _ => self.long += 1,
            }
            w.word_ops += 2;
        } else if self.binary {
            self.mixed |= c.len() != 2;
            w.word_ops += 2;
        }
        if !self.active {
            return;
        }
        for &l in c {
            w.literal_reads += 1;
            w.word_ops += 1;
            let i = lit_var(l);
            if !self.seen[i] {
                self.seen[i] = true;
                self.n += 1;
                w.word_ops += 1;
                w.bytes_copied += 1;
            }
        }
    }
}
impl ReduceCtx<'_> {
    pub(crate) fn residual(&self) -> &Formula {
        &self.cur
    }
    pub(crate) fn publications(&self) -> (usize, usize) {
        let (u, _, e, _, _) = self.bb.stats_summary();
        (u, e)
    }
    pub(crate) fn normal_work(&self) -> Work {
        self.stats.work
    }
    pub(crate) fn epoch(&self) -> usize {
        self.bb.epoch()
    }
    pub(crate) fn compact_once(
        &mut self,
        resolve: bool,
        mut counts: Option<&mut ResidualCounts>,
    ) -> Tier0Step {
        let original_num_vars = self.orig_vars;
        let Self {
            cur,
            bb,
            scratch,
            stats,
            undo,
            ..
        } = self;
        stats.t0_runs += 1;
        stats.work.word_ops += 2; // read and test the epoch
        if let Some(c) = counts.as_deref_mut() {
            if c.lengths {
                stats.work.bytes_copied += 24;
            } else if c.binary {
                stats.work.bytes_copied += 1;
            }
            if c.active {
                c.seen.resize(original_num_vars + 1, false);
                stats.work.bytes_copied += original_num_vars as u64 + 1 + 8;
            }
        }
        match unit_and_equiv_reduce(cur, bb, scratch, stats, resolve, counts) {
            Ok(f) => *cur = f,
            Err(()) => {
                bb.mark_unsat();
                stats.solved_by = Some("t0_compact_unsat");
                return Tier0Step::Unsat;
            }
        }
        let before = undo.ops.len();
        record_new_bb_elims(bb, original_num_vars, &mut scratch.recorded_bb, undo);
        stats.work.word_ops += original_num_vars as u64;
        stats.work.bytes_copied += 9 * (undo.ops.len() - before) as u64;
        if cur.num_clauses() == 0 && cur.unit_lits.is_empty() {
            let mut model = vec![0u8; original_num_vars + 1];
            lift_cost(stats, original_num_vars, undo);
            undo.reconstruct(bb, original_num_vars, &mut model);
            stats.solved_by = Some("t0_compact_sat");
            return Tier0Step::Sat(model);
        }
        Tier0Step::Continue
    }

    pub(crate) fn scc_once(&mut self, mode: SccMode, all_binary: Option<bool>) -> Tier0Step {
        let original_num_vars = self.orig_vars;
        let Self {
            cur,
            bb,
            scratch,
            stats,
            undo,
            ..
        } = self;
        stats.work.word_ops += 2;
        if mode == SccMode::Solve {
            stats.work.word_ops += 1;
            if !all_binary.unwrap_or_else(|| {
                (0..cur.num_clauses()).all(|i| {
                    stats.work.clause_visits += 1;
                    cur.clause(i).len() == 2
                })
            }) {
                return Tier0Step::Continue;
            }
        }
        if !(0..cur.num_clauses()).any(|i| {
            stats.work.clause_visits += 1;
            cur.clause(i).len() == 2
        }) {
            return Tier0Step::Continue;
        }

        if !scratch.trail.lits.is_empty() {
            stats.work.trail_pops += scratch.trail.lits.len() as u64;
            for &l in &scratch.trail.lits {
                let v = lit_var(l);
                scratch.trail.vals[v] = 0;
                scratch.trail.levels[v] = u32::MAX;
                scratch.trail.deps[v] = 0;
            }
            scratch.trail.lits.clear();
        }
        let mut bin = BinaryGraph::from_formula(cur);
        // Graph construction inspects every header and both endpoints of
        // each binary. With an empty trail the dynamic scan reads precisely
        // three literals of each longer clause. No second accounting scan.
        let edges = bin.static_edges as u64;
        let clauses = cur.num_clauses() as u64;
        let n = original_num_vars as u64;
        stats.work.clause_visits += 2 * clauses;
        stats.work.literal_reads += edges + 3 * (clauses - edges / 2);
        stats.work.literal_writes += edges;
        // Per sign: adjacency descriptor (24), four u32 arrays, on_stack
        // (1); resetting index, component and on_stack touches 9 more bytes.
        stats.work.bytes_copied += 2 * (n + 1) * 41 + 2 * n * 9;
        stats.work.word_ops += edges + 2 * n;
        let result = bin.scc_mode(
            &mut scratch.trail,
            &cur.lit_slab,
            &cur.clause_offs,
            bb,
            mode != SccMode::Solve,
            mode != SccMode::Equiv,
        );
        stats.work.scc_vertices += bin.scc_vertices;
        stats.work.scc_edges += bin.scc_edges;
        stats.work.trail_pushes += scratch.trail.lits.len() as u64;
        match result {
            PropResult::Conflict => {
                bb.mark_unsat();
                stats.solved_by = Some("t0_2sat_unsat");
                return Tier0Step::Unsat;
            }
            PropResult::SatModel(mut m) => {
                stats.work.word_ops += n;
                stats.work.bytes_copied += n + 1;
                lift_cost(stats, original_num_vars, undo);
                undo.reconstruct(bb, original_num_vars, &mut m);
                stats.solved_by = Some("t0_2sat_sat");
                return Tier0Step::Sat(m);
            }
            PropResult::NoChange | PropResult::Enqueued => {}
        }

        for &u in &scratch.trail.lits {
            if bb.publish_unit(u) == PublishRes::GlobalUnsat {
                stats.solved_by = Some("t0_trail_unsat");
                return Tier0Step::Unsat;
            }
        }

        Tier0Step::Continue
    }
    // Observe the actual native loop only during an explicitly traced Pilot pass.
    fn native_step(&mut self, scc: bool) -> Tier0Step {
        let snapshot = crate::pilot::trace::native_position()
            .map(|pos| (pos, self.normal_work(), self.publications()));
        let result = if scc {
            self.scc_once(SccMode::Full, None)
        } else {
            self.compact_once(true, None)
        };
        if let Some(((node, depth), before, (u, e))) = snapshot {
            let now = self.normal_work();
            let (nu, ne) = self.publications();
            let action = if scc { "scc" } else { "compact" };
            crate::pilot::trace::primitive(
                node,
                depth,
                action,
                now.cache_ticks() - before.cache_ticks(),
                nu - u,
                ne - e,
                self.cur.num_clauses(),
            );
            if scc {
                let key = match result {
                    Tier0Step::Sat(_) => "models",
                    Tier0Step::Unsat => "conflicts",
                    _ if now.scc_vertices == before.scc_vertices => "skipped",
                    _ if nu == u && ne == e => "idle",
                    _ => "productive",
                };
                crate::pilot::trace::record(node, depth, "outcome", 0, || key.into());
            }
        }
        result
    }
    pub(super) fn run_tier0_to_fixpoint(&mut self) -> Tier0Step {
        loop {
            let epoch = self.epoch();
            match self.native_step(false) {
                Tier0Step::Continue if epoch == self.epoch() => {}
                Tier0Step::Continue => continue,
                done => return done,
            }
            match self.native_step(true) {
                Tier0Step::Continue if epoch != self.epoch() => continue,
                done => return done,
            }
        }
    }
}

/// A private board and chronological undo stack live for one normalization.
/// The recipe may stop without committing an intermediate formula.
pub(crate) fn normalize_with(
    original: &Formula,
    run: impl FnOnce(&mut ReduceCtx<'_>) -> Result<Option<Tier0Step>, String>,
) -> Result<(Option<ReduceOutcome>, Work), String> {
    let bb = Arc::new(GlobalBlackboard::new(original.num_vars));
    let mut scratch = ReduceScratch::new(original.num_vars);
    let mut ctx = match prepare_reduction(original, &bb, ReduceConfig::full(), &mut scratch) {
        Ok(c) => c,
        Err(stats) => return Ok((Some(ReduceOutcome::Unsat), stats.work)),
    };
    let outcome = match run(&mut ctx)? {
        None => None,
        Some(Tier0Step::Continue) => Some(ReduceOutcome::Reduced(ctx.cur, ctx.undo)),
        Some(Tier0Step::Sat(m)) => Some(ReduceOutcome::Sat(m)),
        Some(Tier0Step::Unsat) => Some(ReduceOutcome::Unsat),
    };
    Ok((outcome, ctx.stats.work))
}

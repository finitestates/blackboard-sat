use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit};
use crate::prop::PropResult;
use crate::reduce::{reduce_root_to_fixpoint, ReduceOutcome, ReduceStats, UndoStack};
use crate::scheduler::{SolveOutcome, Solver, SolverStats};

/// Exact O(n + L) Connected-Component Factoring (AND-split: `F = F_1 /\ ... /\ F_k`).
/// Returns `None` if `formula` is already a single connected component (or empty),
/// otherwise returns a list of `(sub_formula, local_to_global_vars)` sorted smallest-first.
pub(crate) fn split_connected_components(formula: &Formula) -> Option<Vec<(Formula, Vec<usize>)>> {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    if n == 0 || m <= 1 {
        return None;
    }

    let mut parent: Vec<usize> = (0..=n).collect();
    let mut active = vec![false; n + 1];

    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }

    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        let v0 = lit_var(cl[0]);
        active[v0] = true;
        let r0 = find(&mut parent, v0);
        for &l in &cl[1..] {
            let v = lit_var(l);
            active[v] = true;
            let rv = find(&mut parent, v);
            if r0 != rv {
                parent[rv] = r0;
            }
        }
    }

    // Group active variables and clauses by root component.
    let mut root_to_cid: HashMap<usize, usize> = HashMap::new();
    let mut comp_vars: Vec<Vec<usize>> = Vec::new();
    let mut var_to_local: Vec<(usize, usize)> = vec![(usize::MAX, 0); n + 1];

    for v in 1..=n {
        if !active[v] {
            continue;
        }
        let r = find(&mut parent, v);
        let comp_idx = *root_to_cid.entry(r).or_insert_with(|| {
            let idx = comp_vars.len();
            comp_vars.push(vec![0]); // 1-indexed local variables (slot 0 unused)
            idx
        });
        let local_v = comp_vars[comp_idx].len();
        comp_vars[comp_idx].push(v);
        var_to_local[v] = (comp_idx, local_v);
    }

    if comp_vars.len() <= 1 {
        return None;
    }

    let k = comp_vars.len();
    let mut comp_slabs: Vec<Vec<Lit>> = vec![Vec::new(); k];
    let mut comp_offs: Vec<Vec<u32>> = vec![vec![0]; k];

    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        let (comp_idx, _) = var_to_local[lit_var(cl[0])];
        let slab = &mut comp_slabs[comp_idx];
        for &l in cl {
            let (_, lv) = var_to_local[lit_var(l)];
            let mapped = if lit_is_neg(l) {
                lit_neg(lit_pos(lv))
            } else {
                lit_pos(lv)
            };
            slab.push(mapped);
        }
        comp_offs[comp_idx].push(slab.len() as u32);
    }

    let mut out: Vec<(Formula, Vec<usize>)> = Vec::with_capacity(k);
    for idx in 0..k {
        let sub_n = comp_vars[idx].len() - 1;
        let sub_f = Formula {
            num_vars: sub_n,
            lit_slab: std::mem::take(&mut comp_slabs[idx]),
            clause_offs: std::mem::take(&mut comp_offs[idx]),
            unit_lits: Vec::new(),
            unsat_on_load: false,
        };
        out.push((sub_f, std::mem::take(&mut comp_vars[idx])));
    }

    // Solve smallest components first so small UNSAT cores refute immediately without touching decoys!
    out.sort_unstable_by_key(|(f, _)| f.lit_slab.len());
    Some(out)
}

/// Metered connected-component count over active variables (clauses + unit_lits).
pub(crate) fn count_connected_components(
    formula: &Formula,
    w: &mut crate::work::Work,
) -> usize {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    if n == 0 || (m == 0 && formula.unit_lits.is_empty()) {
        w.word_ops += 1;
        return 0;
    }
    let mut parent: Vec<usize> = (0..=n).collect();
    let mut active = vec![false; n + 1];
    w.bytes_copied += (n + 1) as u64 * 9;
    w.word_ops += (n + 1) as u64;

    fn find(parent: &mut [usize], mut x: usize, w: &mut crate::work::Work) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            w.bytes_copied += 8;
            x = parent[x];
            w.word_ops += 2;
        }
        w.word_ops += 1;
        x
    }

    for &u in &formula.unit_lits {
        let v = lit_var(u);
        w.literal_reads += 1;
        w.word_ops += 2;
        if v > 0 && v <= n {
            active[v] = true;
            w.bytes_copied += 1;
        }
    }
    for cid in 0..m {
        w.clause_visits += 1;
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        let v0 = lit_var(cl[0]);
        w.literal_reads += 1;
        active[v0] = true;
        w.bytes_copied += 1;
        let r0 = find(&mut parent, v0, w);
        for &l in &cl[1..] {
            let v = lit_var(l);
            w.literal_reads += 1;
            active[v] = true;
            w.bytes_copied += 1;
            let rv = find(&mut parent, v, w);
            if r0 != rv {
                parent[rv] = r0;
                w.bytes_copied += 8;
                w.word_ops += 1;
            }
        }
    }
    let mut roots = std::collections::BTreeSet::new();
    for v in 1..=n {
        w.word_ops += 1;
        if active[v] {
            let r = find(&mut parent, v, w);
            w.word_ops += 1;
            if roots.insert(r) { w.bytes_copied += 8; }
        }
    }
    roots.len()
}

/// Metered connected-component factoring preserving original variable IDs
/// `1..=formula.num_vars` (handling both clauses and `unit_lits`).
/// Returns `None` if `formula` has <= 1 component; otherwise returns `(sub_formula, active_vars)`
/// sorted deterministically smallest-first by `(lit_count, min_var)`.
pub(crate) fn split_connected_components_orig(
    formula: &Formula,
    w: &mut crate::work::Work,
) -> Option<Vec<(Formula, Vec<usize>)>> {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    if formula.unsat_on_load || n == 0 || (m + formula.unit_lits.len()) <= 1 {
        w.word_ops += 1;
        return None;
    }
    let mut parent: Vec<usize> = (0..=n).collect();
    let mut active = vec![false; n + 1];
    w.bytes_copied += (n + 1) as u64 * 9;
    w.word_ops += (n + 1) as u64;

    fn find(parent: &mut [usize], mut x: usize, w: &mut crate::work::Work) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            w.bytes_copied += 8;
            x = parent[x];
            w.word_ops += 2;
        }
        w.word_ops += 1;
        x
    }

    for &u in &formula.unit_lits {
        let v = lit_var(u);
        w.literal_reads += 1;
        w.word_ops += 2;
        if v > 0 && v <= n {
            active[v] = true;
            w.bytes_copied += 1;
        }
    }
    for cid in 0..m {
        w.clause_visits += 1;
        let cl = formula.clause(cid);
        if cl.is_empty() {
            return None;
        }
        let v0 = lit_var(cl[0]);
        w.literal_reads += 1;
        active[v0] = true;
        w.bytes_copied += 1;
        let r0 = find(&mut parent, v0, w);
        for &l in &cl[1..] {
            let v = lit_var(l);
            w.literal_reads += 1;
            active[v] = true;
            w.bytes_copied += 1;
            let rv = find(&mut parent, v, w);
            if r0 != rv {
                parent[rv] = r0;
                w.bytes_copied += 8;
                w.word_ops += 1;
            }
        }
    }

    let mut root_to_cid: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
    let mut comp_vars: Vec<Vec<usize>> = Vec::new();
    let mut var_to_comp: Vec<usize> = vec![usize::MAX; n + 1];
    w.bytes_copied += (n + 1) as u64 * 8;

    for v in 1..=n {
        w.word_ops += 1;
        if !active[v] {
            continue;
        }
        let r = find(&mut parent, v, w);
        let comp_idx = *root_to_cid.entry(r).or_insert_with(|| {
            w.bytes_copied += 16;
            let idx = comp_vars.len();
            comp_vars.push(Vec::new());
            idx
        });
        w.word_ops += 2;
        w.bytes_copied += 16;
        comp_vars[comp_idx].push(v);
        var_to_comp[v] = comp_idx;
    }

    if comp_vars.len() <= 1 {
        return None;
    }

    let k = comp_vars.len();
    w.bytes_copied += 4 * k as u64; // initial offsets
    let mut comp_slabs: Vec<Vec<Lit>> = vec![Vec::new(); k];
    let mut comp_offs: Vec<Vec<u32>> = vec![vec![0]; k];
    let mut comp_units: Vec<Vec<Lit>> = vec![Vec::new(); k];

    for &u in &formula.unit_lits {
        let v = lit_var(u);
        if v > 0 && v <= n && var_to_comp[v] != usize::MAX {
            comp_units[var_to_comp[v]].push(u);
            w.literal_reads += 1;
            w.word_ops += 3;
            w.bytes_copied += 4;
            w.literal_writes += 1;
        }
    }
    for cid in 0..m {
        let cl = formula.clause(cid);
        if cl.is_empty() {
            continue;
        }
        let comp_idx = var_to_comp[lit_var(cl[0])];
        w.clause_visits += 1;
        w.literal_reads += cl.len() as u64;
        w.word_ops += 2;
        let slab = &mut comp_slabs[comp_idx];
        slab.extend_from_slice(cl);
        comp_offs[comp_idx].push(slab.len() as u32);
        w.literal_writes += cl.len() as u64;
        w.bytes_copied += 4 * cl.len() as u64 + 4;
    }

    let mut out: Vec<(Formula, Vec<usize>)> = Vec::with_capacity(k);
    for idx in 0..k {
        let sub_f = Formula {
            num_vars: n,
            lit_slab: std::mem::take(&mut comp_slabs[idx]),
            clause_offs: std::mem::take(&mut comp_offs[idx]),
            unit_lits: std::mem::take(&mut comp_units[idx]),
            unsat_on_load: false,
        };
        out.push((sub_f, std::mem::take(&mut comp_vars[idx])));
    }

    out.sort_by_key(|(f, vars)| {
        (
            f.lit_slab.len() + f.unit_lits.len(),
            vars.first().copied().unwrap_or(usize::MAX),
        )
    });
    w.word_ops += k as u64 * (1 + k.max(1).ilog2() as u64);
    Some(out)
}

fn add_stats(dst: &mut SolverStats, src: &SolverStats) {
    dst.splits += src.splits;
    dst.conflicts += src.conflicts;
    dst.backjumps += src.backjumps;
    dst.learned_bins += src.learned_bins;
    dst.cnf_props += src.cnf_props;
    dst.xor_props += src.xor_props;
    dst.amo_props += src.amo_props;
    dst.gauss_calls += src.gauss_calls;
    dst.packing_conflicts += src.packing_conflicts;
    dst.horn_exits += src.horn_exits;
    dst.failed_lits += src.failed_lits;
}

/// Clean Exact-Algebra + Connected-Component Factoring + Blackboard Cube-and-Conquer driver:
/// 1. Regime I: Restart-to-Top Fixpoint Reduction Ladder (Tiers 0–4: ELS, GF(2), AMO/EO, Cross-Algebra, PLE/BVE/BCE, HBR/SSR).
/// 2. Regime I (AND-split): Exact O(n + L) Connected-Component Factoring (`F = F_1 /\ ... /\ F_k`, smallest first).
/// 3. Regime II (Expander Fall-Through): Exact `deps: u128` 1-UIP CBJ + Schaefer-island search (1 or N threads).
#[allow(dead_code)]
pub fn solve_parallel(
    formula: &Formula,
    threads: usize,
) -> (SolveOutcome, SolverStats, Arc<GlobalBlackboard>) {
    let (outcome, stats, _rstats, bb) = solve_parallel_detailed(formula, threads);
    (outcome, stats, bb)
}

pub fn solve_parallel_detailed(
    formula: &Formula,
    threads: usize,
) -> (SolveOutcome, SolverStats, ReduceStats, Arc<GlobalBlackboard>) {
    let bb = Arc::new(GlobalBlackboard::new(formula.num_vars));

    // Step 0 (Regime I): Restart-to-Top Fixpoint Reduction Ladder (Tiers 0–4).
    let (reduced, undo, rstats) = match reduce_root_to_fixpoint(formula, &bb) {
        (ReduceOutcome::Unsat, rs) => {
            return (SolveOutcome::Unsat, SolverStats::default(), rs, bb)
        }
        (ReduceOutcome::Sat(m), rs) => {
            return (SolveOutcome::Sat(m), SolverStats::default(), rs, bb)
        }
        (ReduceOutcome::Reduced(rf, u), rs) => (rf, u, rs),
    };

    // Step 1 (Regime I AND-split): Exact Connected-Component Factoring!
    if let Some(components) = split_connected_components(&reduced) {
        let mut combined_model = vec![0u8; formula.num_vars + 1];
        let mut total_stats = SolverStats::default();
        for (sub_f, local_to_global) in components {
            let (sub_out, sub_stats, _sub_rs, _sub_bb) = solve_parallel_detailed(&sub_f, threads);
            add_stats(&mut total_stats, &sub_stats);
            match sub_out {
                SolveOutcome::Unsat => {
                    bb.mark_unsat();
                    return (SolveOutcome::Unsat, total_stats, rstats, bb);
                }
                SolveOutcome::Interrupted => {
                    return (SolveOutcome::Interrupted, total_stats, rstats, bb);
                }
                SolveOutcome::Sat(sub_model) => {
                    for lv in 1..local_to_global.len() {
                        combined_model[local_to_global[lv]] = sub_model[lv];
                    }
                }
            }
        }
        undo.reconstruct(&bb, formula.num_vars, &mut combined_model);
        return (SolveOutcome::Sat(combined_model), total_stats, rstats, bb);
    }

    // Step 2 (Regime II): Single connected irreducible core -> Exact `deps: u128` Expander Engine.
    // If equisatisfiable contractions (PLE/BVE/BCE) ran, use a clean search blackboard so no
    // pre-elimination binaries/XORs referencing removed variables can leak into Regime II.
    let bb_search = if rstats.t3_ple_vars + rstats.t3_bve_vars + rstats.t3_bce_clauses > 0 {
        Arc::new(GlobalBlackboard::new(reduced.num_vars))
    } else {
        bb
    };
    solve_connected_core(&reduced, &undo, formula.num_vars, bb_search, rstats, threads)
}

fn solve_connected_core(
    formula: &Formula,
    undo: &UndoStack,
    orig_num_vars: usize,
    bb: Arc<GlobalBlackboard>,
    rstats: ReduceStats,
    threads: usize,
) -> (SolveOutcome, SolverStats, ReduceStats, Arc<GlobalBlackboard>) {
    let stop = Arc::new(AtomicBool::new(false));

    if threads <= 1 {
        let mut solver = Solver::new(formula, Arc::clone(&bb));
        let outcome = match solver.solve_under_cube(&[], &stop) {
            SolveOutcome::Sat(mut m) => {
                undo.reconstruct(&bb, orig_num_vars, &mut m);
                SolveOutcome::Sat(m)
            }
            other => other,
        };
        let stats = solver.stats();
        return (outcome, stats, rstats, bb);
    }

    // Parallel Cube-and-Conquer over the single connected irreducible core.
    let mut root = Solver::new(formula, Arc::clone(&bb));
    match root.deduce_to_quiescence() {
        PropResult::Conflict => {
            bb.mark_unsat();
            return (SolveOutcome::Unsat, root.stats(), rstats, bb);
        }
        PropResult::SatModel(mut m) => {
            undo.reconstruct(&bb, orig_num_vars, &mut m);
            return (SolveOutcome::Sat(m), root.stats(), rstats, bb);
        }
        PropResult::NoChange | PropResult::Enqueued => {}
    }

    let target_cubes = (threads * 8).clamp(8, 256);
    let mut cubes: Vec<Vec<Lit>> = vec![Vec::new()];
    let mut next_cubes: Vec<Vec<Lit>> = Vec::new();

    while cubes.len() < target_cubes {
        next_cubes.clear();
        let mut expanded_any = false;
        for cube in cubes.drain(..) {
            root.backtrack_to(0);
            let mut ok = true;
            for &l in &cube {
                let ev = root.trail.eval(l);
                if ev < 0 {
                    ok = false;
                    break;
                }
                if ev == 0 && root.trail.new_decision(l).is_err() {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            match root.propagate_cheap() {
                PropResult::Conflict => continue,
                PropResult::SatModel(mut m) => {
                    undo.reconstruct(&bb, orig_num_vars, &mut m);
                    return (SolveOutcome::Sat(m), root.stats(), rstats, bb);
                }
                PropResult::NoChange | PropResult::Enqueued => {}
            }
            if let Some(lit) = root.brancher.pick_branch_lit(
                &root.trail,
                &root.cnf.lit_slab,
                &root.cnf.clause_offs,
                &root.xor,
                root.horn.best_flip(),
            ) {
                let mut left = cube.clone();
                left.push(lit);
                let mut right = cube;
                right.push(lit_neg(lit));
                next_cubes.push(left);
                next_cubes.push(right);
                expanded_any = true;
            } else {
                let mut m = root.trail.extract_model();
                undo.reconstruct(&bb, orig_num_vars, &mut m);
                return (SolveOutcome::Sat(m), root.stats(), rstats, bb);
            }
        }
        std::mem::swap(&mut cubes, &mut next_cubes);
        if !expanded_any || cubes.is_empty() {
            break;
        }
    }

    if cubes.is_empty() {
        bb.mark_unsat();
        return (SolveOutcome::Unsat, root.stats(), rstats, bb);
    }

    let next_idx = AtomicUsize::new(0);
    let sat_model: Mutex<Option<Vec<u8>>> = Mutex::new(None);
    let total_stats: Mutex<SolverStats> = Mutex::new(root.stats());
    let num_workers = threads.min(cubes.len());

    thread::scope(|s| {
        for _ in 0..num_workers {
            let bb_ref = Arc::clone(&bb);
            let stop_ref = Arc::clone(&stop);
            let cubes_ref = &cubes;
            let idx_ref = &next_idx;
            let model_ref = &sat_model;
            let stats_ref = &total_stats;

            s.spawn(move || {
                let mut worker = Solver::new(formula, bb_ref);
                loop {
                    if stop_ref.load(Ordering::Relaxed) {
                        break;
                    }
                    let cid = idx_ref.fetch_add(1, Ordering::Relaxed);
                    if cid >= cubes_ref.len() {
                        break;
                    }
                    match worker.solve_under_cube(&cubes_ref[cid], &stop_ref) {
                        SolveOutcome::Sat(m) => {
                            let mut guard = model_ref.lock().unwrap();
                            if guard.is_none() {
                                *guard = Some(m);
                            }
                            stop_ref.store(true, Ordering::Release);
                            break;
                        }
                        SolveOutcome::Unsat => {}
                        SolveOutcome::Interrupted => break,
                    }
                }
                let ws = worker.stats();
                let mut guard = stats_ref.lock().unwrap();
                add_stats(&mut guard, &ws);
            });
        }
    });

    let final_stats = total_stats.into_inner().unwrap();
    let outcome = match sat_model.into_inner().unwrap() {
        Some(mut m) => {
            undo.reconstruct(&bb, orig_num_vars, &mut m);
            SolveOutcome::Sat(m)
        }
        None => SolveOutcome::Unsat,
    };
    (outcome, final_stats, rstats, bb)
}

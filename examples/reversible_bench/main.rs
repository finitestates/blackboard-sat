//! cargo run --release --example reversible_bench > samples.csv
mod inputs;
use blackboard_sat::{
    alloc,
    lit::Formula,
    pilot::ReversiblePilot,
    reversible::{Board, SearchStats, UBoard},
    rfs::{solve_rfs_parallel, RfsConfig},
    scheduler::SolveOutcome,
};
use std::time::Instant;

#[global_allocator]
static TRACK: alloc::TrackingAlloc = alloc::TrackingAlloc;

#[derive(Clone, Copy, Debug)]
enum Engine {
    Rfs,
    Dfs,
    Bve,
    Pilot,
}

const POLICY: &str = "
    if depth == 0 then {
        try sym-break mode=compact auto else noop ;
        try fl-local cands hops=1 limit=4 @top-var else noop
    } ;
    if depth >= 2 or n <= 22 then solve-leaf else {
        try choicesplit @tightest-eo else split @top-jw
    }";

fn solve(
    engine: Engine,
    f: &Formula,
    policy: &ReversiblePilot,
) -> (SolveOutcome, Option<u64>, SearchStats) {
    if matches!(engine, Engine::Rfs) {
        let (out, stats, root) = solve_rfs_parallel(f, RfsConfig::default(), 1);
        // RFS exposes split, unit-removal and bit-leaf counters. The tree
        // has one first child per expanded node and one root.
        let native = SearchStats {
            decisions: stats.splits,
            propagations: (root.units_removed + stats.tree_reduce.units_removed) as u64,
            backtracks: stats
                .nodes
                .saturating_sub(1 + stats.splits + stats.comp_splits),
            clause_visits: stats.leaf_stats.clause_checks,
            lit_inspections: 0,
        };
        return (out, Some(stats.work.ticks), native);
    }
    let mut stats = SearchStats::default();
    let mut model = vec![0; f.num_vars + 1];
    let sat = if matches!(engine, Engine::Pilot) {
        policy.solve_into(f, &mut model, &mut stats).unwrap()
    } else if matches!(engine, Engine::Bve) {
        // A reproducible baseline policy: one ascending pass, one input's
        // worth of literal space and one frame per variable.
        let mut bve =
            UBoard::with_capacity(f, f.num_clauses() + f.num_vars, f.input_lits(), f.num_vars)
                .unwrap();
        let depth = (1..=f.num_vars)
            .filter(|&x| bve.bve_step_fwd(x).is_ok())
            .count();
        let sat = bve.solve_with_stats(&mut model, &mut stats).unwrap();
        if sat {
            bve.lift_model(&mut model).unwrap();
        }
        assert!(bve.bve_steps_bwd(depth));
        sat
    } else {
        Board::new(f)
            .unwrap()
            .solve_with_stats(&mut model, &mut stats)
            .unwrap()
    };
    (
        if sat {
            SolveOutcome::Sat(model)
        } else {
            SolveOutcome::Unsat
        },
        None,
        stats,
    )
}

fn benchmark(family: &str, id: usize, f: Formula) {
    let policy = ReversiblePilot::compile(POLICY).unwrap();
    let mut verdict = None;
    let mut engines = [Engine::Rfs, Engine::Dfs, Engine::Bve, Engine::Pilot];
    for round in 0..=9 {
        for engine in engines {
            let baseline = alloc::live_bytes();
            let count = alloc::alloc_count();
            alloc::reset_peak();
            let start = Instant::now();
            let (answer, ticks, stats) = solve(engine, &f, &policy);
            let ns = start.elapsed().as_nanos();
            let peak = alloc::peak_bytes() - baseline;
            let allocations = alloc::alloc_count() - count;
            let sat = match answer {
                SolveOutcome::Sat(model) => {
                    assert!(
                        f.verify_model(&model),
                        "invalid {engine:?} model: {family} n={} id={id}",
                        f.num_vars
                    );
                    true
                }
                SolveOutcome::Unsat => false,
                SolveOutcome::Interrupted => panic!("unexpected interruption"),
            };
            assert_eq!(
                *verdict.get_or_insert(sat),
                sat,
                "{engine:?} disagrees on {family} n={} id={id}",
                f.num_vars
            );
            if round != 0 {
                let inspections = if ticks.is_none() {
                    stats.lit_inspections.to_string()
                } else {
                    String::new()
                };
                let counters = format!(
                    "{},{},{},{},{}",
                    stats.decisions,
                    stats.propagations,
                    stats.backtracks,
                    stats.clause_visits,
                    inspections
                );
                println!(
                    "{family},{},{id},{engine:?},{round},{sat},{ns},{peak},{allocations},{},{counters}",
                    f.num_vars,
                    ticks.map(|v| v.to_string()).unwrap_or_default()
                );
            }
        }
        engines.rotate_left(1);
    }
}

fn main() {
    if let Some(dir) = std::env::args().nth(1) {
        let root = std::path::Path::new(&dir);
        for (split, name, n, planted) in [
            ("train", "planted3", 80, true),
            ("held", "planted3", 96, true),
            ("held", "random3", 64, false),
        ] {
            let folder = root.join(split);
            std::fs::create_dir_all(&folder).unwrap();
            for seed in 101..=106 {
                let m = if planted { 5 * n } else { 17 * n / 4 };
                let path = folder.join(format!("{name}-{n}-{seed}.cnf"));
                std::fs::write(path, inputs::random_three(n, m, seed, planted)).unwrap();
            }
        }
        return;
    }

    println!("family,vars,id,engine,round,sat,ns,peak_bytes,allocations,rfs_ticks,decisions,propagations,backtracks,clause_visits,lit_inspections");
    inputs::suite(benchmark);
}

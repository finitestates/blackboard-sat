//! cargo run --release --example reversible_bench > samples.csv
mod inputs;
use blackboard_sat::{
    alloc,
    lit::Formula,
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
}

fn solve(engine: Engine, f: &Formula) -> (SolveOutcome, Option<u64>, Option<SearchStats>) {
    if matches!(engine, Engine::Rfs) {
        let (out, stats, _) = solve_rfs_parallel(f, RfsConfig::default(), 1);
        return (out, Some(stats.work.ticks), None);
    }
    let mut stats = SearchStats::default();
    let mut model = vec![0; f.num_vars + 1];
    let sat = if matches!(engine, Engine::Bve) {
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
        Some(stats),
    )
}

fn benchmark(family: &str, id: usize, f: Formula) {
    let mut verdict = None;
    let mut engines = [Engine::Rfs, Engine::Dfs, Engine::Bve];
    for round in 0..=9 {
        for engine in engines {
            let baseline = alloc::live_bytes();
            let count = alloc::alloc_count();
            alloc::reset_peak();
            let start = Instant::now();
            let (answer, ticks, stats) = solve(engine, &f);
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
                let counters = stats.map_or_else(
                    || ",,,,".to_string(),
                    |s| {
                        format!(
                            "{},{},{},{},{}",
                            s.decisions,
                            s.propagations,
                            s.backtracks,
                            s.clause_visits,
                            s.lit_inspections
                        )
                    },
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
    println!("family,vars,id,engine,round,sat,ns,peak_bytes,allocations,rfs_ticks,decisions,propagations,backtracks,clause_visits,lit_inspections");
    inputs::suite(benchmark);
}

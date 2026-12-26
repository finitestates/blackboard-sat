mod alloc;
mod amk;
mod autarky;
mod blackboard;
mod branch;
mod fl_probe;
mod gates;
mod lit;
mod oneway_bin;
mod parallel;
mod prop;
mod reduce;
mod rfs;
mod scheduler;
mod subsumption;
mod trail;
mod vivify;

use std::env;
use std::fs;
use std::process;
use std::sync::Arc;
use std::time::Instant;

use crate::alloc::TrackingAlloc;
use crate::blackboard::GlobalBlackboard;
use crate::lit::Formula;
use crate::parallel::solve_parallel_detailed;
use crate::reduce::{
    format_dimacs_model, parse_solver_model, reduce_with_config, LadderSpec, ReduceConfig,
    ReduceOutcome, WitnessFile,
};
use crate::rfs::{solve_rfs_parallel, RfsConfig, SplitRule};
use crate::scheduler::SolveOutcome;

#[global_allocator]
static GLOBAL_ALLOC: TrackingAlloc = TrackingAlloc;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "Usage:\n  blackboard_sat <file.cnf> [--threads N] [--verify] [--model] [--meter] [--stats] [--leaf-limit N] [--ladder <csv|default|none>] [--split <sp-cube4|sp-tau4|beam2-tau4|up-big|big-ms|polar-heavy|asymm-ms|sym-ms|vanilla-ms>] [--trace-depth D]\n  blackboard_sat <file.cnf> --compile|--compile-fast|--reduce-only [--out <compiled.cnf>] [--witness <file.undo>] [--verify] [--model] [--ladder <spec>]\n  blackboard_sat [orig.cnf] --reconstruct <file.undo> <solver_model.txt> [--verify] [--out <full_model.txt>]"
        );
        process::exit(2);
    }

    let mut path: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut witness_path: Option<String> = None;
    let mut reconstruct_paths: Option<(String, String)> = None;
    let mut threads: usize = 1;
    let mut verify = false;
    let mut print_model = false;
    let mut meter = false;
    let mut show_stats = false;
    let mut reduce_only = false;
    let mut compile_fast = false;
    let mut use_legacy_scheduler = false;
    let mut leaf_limit: usize = 12;
    let mut trace_depth: Option<usize> = None;
    let mut ladder: Option<LadderSpec> = None;
    let mut split_rule = SplitRule::default();

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" | "-t" => {
                i += 1;
                if i < args.len() {
                    threads = args[i].parse().unwrap_or(1).max(1);
                }
            }
            "--out" | "-o" => {
                i += 1;
                if i < args.len() {
                    out_path = Some(args[i].clone());
                }
            }
            "--witness" | "-w" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --witness");
                    process::exit(2);
                }
                witness_path = Some(args[i].clone());
            }
            "--reconstruct" => {
                if i + 2 >= args.len() {
                    eprintln!("Usage: --reconstruct <file.undo> <solver_model.txt>");
                    process::exit(2);
                }
                reconstruct_paths = Some((args[i + 1].clone(), args[i + 2].clone()));
                i += 2;
            }
            "--verify" => verify = true,
            "--model" => print_model = true,
            "--meter" => meter = true,
            "--stats" => show_stats = true,
            "--reduce-only" | "--compile" => reduce_only = true,
            "--compile-fast" => {
                reduce_only = true;
                compile_fast = true;
            }
            // RFS is now the default solver; keep `--rfs` accepted as a no-op compatibility alias.
            "--rfs" => use_legacy_scheduler = false,
            "--legacy-scheduler" => use_legacy_scheduler = true,
            "--leaf-limit" => {
                i += 1;
                if i < args.len() {
                    leaf_limit = args[i].parse().unwrap_or(12);
                }
            }
            "--trace-depth" => {
                i += 1;
                if i < args.len() {
                    trace_depth = args[i].parse().ok();
                }
            }
            "--ladder" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --ladder");
                    process::exit(2);
                }
                match LadderSpec::parse(&args[i]) {
                    Ok(spec) => ladder = Some(spec),
                    Err(e) => {
                        eprintln!("Invalid --ladder spec: {e}");
                        process::exit(2);
                    }
                }
            }
            "--split" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --split");
                    process::exit(2);
                }
                match SplitRule::parse(&args[i]) {
                    Ok(rule) => split_rule = rule,
                    Err(e) => {
                        eprintln!("Invalid --split rule: {e}");
                        process::exit(2);
                    }
                }
            }
            arg if !arg.starts_with('-') => path = Some(arg.to_string()),
            other => {
                eprintln!("Unknown flag: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }

    // Standalone witness reconstruction mode: lift external solver model back to original variables.
    if let Some((w_path, m_path)) = reconstruct_paths {
        let w_text = fs::read_to_string(&w_path).unwrap_or_else(|e| {
            eprintln!("Failed to read witness file {w_path}: {e}");
            process::exit(2);
        });
        let witness = WitnessFile::parse(&w_text).unwrap_or_else(|e| {
            eprintln!("Witness parse error in {w_path}: {e}");
            process::exit(2);
        });
        let m_text = fs::read_to_string(&m_path).unwrap_or_else(|e| {
            eprintln!("Failed to read solver model file {m_path}: {e}");
            process::exit(2);
        });
        let reduced_model = parse_solver_model(&m_text, witness.reduced_vars).unwrap_or_else(|e| {
            eprintln!("Model parse error in {m_path}: {e}");
            process::exit(2);
        });
        let full_model = witness.reconstruct_model(&reduced_model);
        if verify {
            let Some(cnf_path) = path else {
                eprintln!("--verify with --reconstruct requires original <file.cnf>");
                process::exit(2);
            };
            let text = fs::read_to_string(&cnf_path).unwrap_or_else(|e| {
                eprintln!("Failed to read {cnf_path}: {e}");
                process::exit(2);
            });
            let formula = Formula::parse_dimacs(&text).unwrap_or_else(|e| {
                eprintln!("DIMACS parse error: {e}");
                process::exit(2);
            });
            if !formula.verify_model(&full_model) {
                eprintln!("FATAL: reconstructed model verification FAILED for {cnf_path}!");
                process::exit(1);
            }
        }
        let dimacs_model = format_dimacs_model(&full_model);
        if let Some(op) = out_path {
            fs::write(&op, format!("s SATISFIABLE\n{dimacs_model}")).unwrap_or_else(|e| {
                eprintln!("Failed to write reconstructed model to {op}: {e}");
                process::exit(2);
            });
            println!("s SATISFIABLE");
        } else {
            println!("s SATISFIABLE");
            print!("{dimacs_model}");
        }
        return;
    }

    let Some(cnf_path) = path else {
        eprintln!("Missing DIMACS CNF file path");
        process::exit(2);
    };

    let text = fs::read_to_string(&cnf_path).unwrap_or_else(|e| {
        eprintln!("Failed to read {cnf_path}: {e}");
        process::exit(2);
    });
    let formula = Formula::parse_dimacs(&text).unwrap_or_else(|e| {
        eprintln!("DIMACS parse error: {e}");
        process::exit(2);
    });

    alloc::reset_peak();
    let t0 = Instant::now();

    if reduce_only {
        let bb = Arc::new(GlobalBlackboard::new(formula.num_vars));
        let mut rcfg = if compile_fast {
            ReduceConfig::compiler_algebraic()
        } else {
            ReduceConfig::full()
        };
        if let Some(l) = ladder {
            rcfg = rcfg.with_ladder(l);
        }
        let (outcome, rstats) = reduce_with_config(&formula, &bb, rcfg);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let peak_kb = alloc::peak_bytes() as f64 / 1024.0;
        let (bb_u, bb_b, bb_e, bb_x, bb_s) = bb.stats_summary();

        match outcome {
            ReduceOutcome::Sat(model) => {
                if verify && !formula.verify_model(&model) {
                    eprintln!("FATAL: model verification FAILED for {cnf_path}!");
                    process::exit(1);
                }
                println!("s SATISFIABLE");
                if print_model {
                    print!("{}", format_dimacs_model(&model));
                }
            }
            ReduceOutcome::Unsat => {
                println!("s UNSATISFIABLE");
            }
            ReduceOutcome::Reduced(rf, undo) => {
                let (compacted, l2g) = rf.compact_dense();
                if let Some(op) = out_path {
                    fs::write(&op, compacted.to_dimacs()).unwrap_or_else(|e| {
                        eprintln!("Failed to write reduced CNF to {op}: {e}");
                        process::exit(2);
                    });
                }
                if let Some(wp) = witness_path {
                    let wf = WitnessFile {
                        orig_vars: formula.num_vars,
                        reduced_vars: compacted.num_vars,
                        remap: l2g,
                        undo,
                    };
                    fs::write(&wp, wf.to_witness_string()).unwrap_or_else(|e| {
                        eprintln!("Failed to write witness file to {wp}: {e}");
                        process::exit(2);
                    });
                }
                println!("s REDUCED");
            }
        }
        println!(
            "c reduce time={:.2}ms {} bb=(u:{},b:{},e:{},x:{},s:{}) peak={:.1}KB",
            elapsed_ms,
            rstats.format_summary(),
            bb_u,
            bb_b,
            bb_e,
            bb_x,
            bb_s,
            peak_kb
        );
        return;
    }

    if !use_legacy_scheduler {
        let cfg = RfsConfig {
            leaf_limit,
            trace_depth,
            ladder,
            split_rule,
        };
        let (outcome, rfs_stats, rstats) = solve_rfs_parallel(&formula, cfg, threads);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let peak_kb = alloc::peak_bytes() as f64 / 1024.0;
        match outcome {
            SolveOutcome::Sat(model) => {
                if verify && !formula.verify_model(&model) {
                    eprintln!("FATAL: RFS model verification FAILED for {cnf_path}!");
                    process::exit(1);
                }
                println!("s SATISFIABLE");
                if print_model {
                    print!("{}", format_dimacs_model(&model));
                }
            }
            SolveOutcome::Unsat => println!("s UNSATISFIABLE"),
            SolveOutcome::Interrupted => println!("s UNKNOWN"),
        }
        if show_stats || meter {
            println!("c reduce {}", rstats.format_summary());
            println!(
                "c rfs time={:.2}ms leaf_limit={} {} peak={:.1}KB lits={} threads={}",
                elapsed_ms,
                leaf_limit,
                rfs_stats.format_summary(),
                peak_kb,
                formula.input_lits(),
                threads
            );
        }
        return;
    }

    eprintln!("c WARNING: --legacy-scheduler is deprecated; RFS is now the default solver.");
    let (outcome, stats, rstats, bb) = solve_parallel_detailed(&formula, threads);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let peak_kb = alloc::peak_bytes() as f64 / 1024.0;
    let (bb_u, bb_b, bb_e, bb_x, bb_s) = bb.stats_summary();

    match outcome {
        SolveOutcome::Sat(model) => {
            if verify && !formula.verify_model(&model) {
                eprintln!("FATAL: model verification FAILED for {cnf_path}!");
                process::exit(1);
            }
            println!("s SATISFIABLE");
            if show_stats || meter {
                println!("c reduce {}", rstats.format_summary());
                println!(
                    "c time={:.2}ms threads={} splits={} conflicts={} bj={} lbin={} props={} xor_props={} amo_props={} gauss={} pack_conf={} horn={} bb=(u:{},b:{},e:{},x:{},s:{}) peak={:.1}KB lits={}",
                    elapsed_ms, threads, stats.splits, stats.conflicts, stats.backjumps, stats.learned_bins,
                    stats.cnf_props, stats.xor_props, stats.amo_props, stats.gauss_calls, stats.packing_conflicts,
                    stats.horn_exits, bb_u, bb_b, bb_e, bb_x, bb_s, peak_kb, formula.input_lits()
                );
            }
        }
        SolveOutcome::Unsat => {
            println!("s UNSATISFIABLE");
            if show_stats || meter {
                println!("c reduce {}", rstats.format_summary());
                println!(
                    "c time={:.2}ms threads={} splits={} conflicts={} bj={} lbin={} props={} xor_props={} amo_props={} gauss={} pack_conf={} horn={} bb=(u:{},b:{},e:{},x:{},s:{}) peak={:.1}KB lits={}",
                    elapsed_ms, threads, stats.splits, stats.conflicts, stats.backjumps, stats.learned_bins,
                    stats.cnf_props, stats.xor_props, stats.amo_props, stats.gauss_calls, stats.packing_conflicts,
                    stats.horn_exits, bb_u, bb_b, bb_e, bb_x, bb_s, peak_kb, formula.input_lits()
                );
            }
        }
        SolveOutcome::Interrupted => {
            println!("s UNKNOWN");
        }
    }
}

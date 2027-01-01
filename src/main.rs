use std::env;
use std::fs;
use std::process;
use std::sync::Arc;
use std::time::Instant;

use blackboard_sat::alloc::{self, TrackingAlloc};
use blackboard_sat::blackboard::GlobalBlackboard;
use blackboard_sat::lit::Formula;
use blackboard_sat::observatory::{
    formula_fingerprint, json_escape, FormulaSnap, ObsLevel, Observatory, ParsedTrace,
};
use blackboard_sat::parallel::solve_parallel_detailed;
use blackboard_sat::pilot;
use blackboard_sat::reduce::{
    format_dimacs_model, parse_solver_model, reduce_with_config, FlFssMetric, LadderSpec,
    ReduceConfig, ReduceOutcome, WitnessFile, DEFAULT_FL_FSS_REACH,
};
use blackboard_sat::rfs::{
    replay_to_node, solve_rfs_parallel_obs_at_depth, solve_rfs_parallel_obs_with_rod, RfsConfig,
    SatRodMode, SplitRule, SubtreeFlags,
};
use blackboard_sat::scheduler::SolveOutcome;

#[global_allocator]
static GLOBAL_ALLOC: TrackingAlloc = TrackingAlloc;

fn start_pilot(input: Option<Box<dyn std::io::BufRead>>, formula: Formula, config: pilot::PilotConfig) {
    if let Some(input) = input {
        let status = pilot::run_pilot_io_with_status(
            formula, config, input, std::io::stdout().lock(),
        );
        process::exit(status);
    }
    pilot::run_pilot(formula, config);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let help = matches!(args.get(1).map(String::as_str), Some("-h" | "--help"));
    if args.len() < 2 || help {
        eprintln!(
            "Usage:\n  blackboard_sat --reversible-pilot <file.cnf> PROGRAM [--model]\n  blackboard_sat --reversible <file.cnf> [--model]\n  blackboard_sat <file.cnf> (-e PROGRAM | --pilot-eval PROGRAM | --pilot-file PATH) [--pilot | --pilot-solo] [--json] [--cutoff COST]\n    Default solo. Exit 10 SAT, 20 UNSAT, 2 error, 0 otherwise.\n  blackboard_sat <file.cnf> [--threads N] [--cutoff <cost>] [--verify] [--model] [--meter] [--stats] [--leaf-limit N] [--root-leaf] [--fl-reach <R|off>] [--fl-metric <raw|effective>] [--sat-rod <N|ballistic|off>] [--ladder <csv|default|none>] [--split <sp-cube4|sp-tau4|beam2-tau4|up-big|big-ms|polar-heavy|asymm-ms|sym-ms|vanilla-ms>] [--trace-depth D] [--observe <trace.jsonl>] [--obs-level <nodes|passes>] [--seed N]\n  blackboard_sat <file.cnf> --compile|--compile-fast|--reduce-only [--out <compiled.cnf>] [--witness <file.undo>] [--verify] [--model] [--ladder <spec>]\n  blackboard_sat [orig.cnf] --reconstruct <file.undo> <solver_model.txt> [--verify] [--out <full_model.txt>]\n  blackboard_sat --replay <orig.cnf> <trace.jsonl> [--at-node <node_path>] [--strict-replay] [--out <node.cnf>] [--counterfactual] [--split <rule>] [--ladder <spec>] [--leaf-limit N] [--root-leaf] [--fl-reach <R|off>] [--fl-metric <raw|effective>] [--threads N] [--observe <cf.jsonl>] [--obs-level <nodes|passes>] [--verify]\n  blackboard_sat --pilot|--pilot-solo <file.cnf> [--split <rule>] [--ladder <spec>] [--leaf-limit N] [--root-leaf] [--fl-reach <R|off>] [--fl-metric <raw|effective>] [--json] [--eval-all] [--profile <auto|full|in-tree|low>] [--cutoff <cost>]\n  blackboard_sat --pilot|--pilot-solo --replay <orig.cnf> <trace.jsonl> [--at-node <node_path>] [--strict-replay] [--split <rule>] [--ladder <spec>] [--leaf-limit N] [--root-leaf] [--fl-reach <R|off>] [--fl-metric <raw|effective>] [--json] [--eval-all] [--profile <auto|full|in-tree|low>] [--cutoff <cost>]"
        );
        process::exit(if help { 0 } else { 2 });
    }

    if matches!(args[1].as_str(), "--reversible" | "--reversible-pilot") {
        let pilot = args[1] == "--reversible-pilot";
        let required = 3 + usize::from(pilot);
        if args.len() != required && !(args.len() == required + 1 && args[required] == "--model") {
            eprintln!(
                "Usage: blackboard_sat {} <file.cnf>{} [--model]",
                args[1],
                if pilot { " PROGRAM" } else { "" }
            );
            process::exit(2);
        }
        let outcome = (|| -> Result<_, String> {
            let text = fs::read_to_string(&args[2]).map_err(|e| e.to_string())?;
            let formula = Formula::parse_dimacs(&text)?;
            // The shared parser expands the variable count for oversized
            // literals. This solver requires the declared bound up front.
            for line in text.lines() {
                let mut fields = line.split_whitespace();
                if fields.next() == Some("p") && fields.next() == Some("cnf") {
                    if fields.next().and_then(|s| s.parse().ok()) != Some(formula.num_vars) {
                        return Err("Invalid DIMACS variable bound".into());
                    }
                    break;
                }
            }
            let mut model = vec![0; formula.num_vars + 1];
            let sat = if pilot {
                blackboard_sat::pilot::ReversiblePilot::compile(&args[3])
                    .and_then(|p| p.solve_into(&formula, &mut model, &mut Default::default()))
                    .map_err(|e| e.to_string())?
            } else {
                blackboard_sat::reversible::Board::new(&formula)?.solve_into(&mut model)?
            };
            if !sat {
                return Ok(None);
            }
            if !formula.verify_model(&model) {
                return Err("Reversible model verification failed".into());
            }
            Ok(Some(model))
        })();
        match outcome {
            Ok(Some(model)) => {
                println!("s SATISFIABLE");
                if args.len() == required + 1 {
                    print!("{}", format_dimacs_model(&model));
                }
                process::exit(10);
            }
            Ok(None) => {
                println!("s UNSATISFIABLE");
                process::exit(20);
            }
            Err(message) => {
                eprintln!("{message}");
                process::exit(2);
            }
        }
    }

    let mut path: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut witness_path: Option<String> = None;
    let mut reconstruct_paths: Option<(String, String)> = None;
    let mut replay_paths: Option<(String, String)> = None;
    let mut at_node: String = String::from("0");
    let mut counterfactual = false;
    let mut pilot_input:Option<Box<dyn std::io::BufRead>> = None;
    let mut pilot_mode = false;
    let mut pilot_solo = false;
    let mut json_mode = false;
    let mut eval_all_branches = false;
    let mut pilot_profile_mode = pilot::PilotProfileMode::Auto;
    let mut strict_replay = false;
    let mut pilot_cutoff_cost: Option<u64> = None;
    let mut observe_path: Option<String> = None;
    let mut obs_level = ObsLevel::Nodes;
    let mut seed: Option<u64> = None;
    let mut threads: usize = 1;
    let mut verify = false;
    let mut print_model = false;
    let mut meter = false;
    let mut show_stats = false;
    let mut reduce_only = false;
    let mut compile_fast = false;
    let mut use_legacy_scheduler = false;
    let mut root_leaf = false;
    let mut leaf_limit: usize = 12;
    let mut fl_fss_reach: Option<f64> = Some(DEFAULT_FL_FSS_REACH);
    let mut fl_fss_metric: FlFssMetric = FlFssMetric::Raw;
    let mut sat_rod_mode = SatRodMode::Off;
    let mut trace_depth: Option<usize> = None;
    let mut ladder: Option<LadderSpec> = None;
    let mut ladder_raw: Option<String> = None;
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
            "--replay" => {
                if i + 2 >= args.len() {
                    eprintln!("Usage: --replay <orig.cnf> <trace.jsonl>");
                    process::exit(2);
                }
                replay_paths = Some((args[i + 1].clone(), args[i + 2].clone()));
                i += 2;
            }
            "--at-node" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --at-node");
                    process::exit(2);
                }
                at_node = args[i].clone();
            }
            "--strict-replay" => strict_replay = true,
            "--counterfactual" => counterfactual = true,
            "-e" | "--pilot-eval" | "--pilot-file" => {
                if pilot_input.is_some() {
                    eprintln!("Specify only one of -e/--pilot-eval and --pilot-file");
                    process::exit(2);
                }
                let flag = &args[i];
                i += 1;
                let Some(value) = args.get(i) else {
                    eprintln!("Missing argument for {flag}");
                    process::exit(2);
                };
                pilot_input = Some(if flag == "--pilot-file" {
                    let file = fs::File::open(value).unwrap_or_else(|err| {
                        eprintln!("Cannot read Pilot file {value}: {err}");
                        process::exit(2);
                    });
                    Box::new(std::io::BufReader::new(file))
                } else {
                    if value.trim().is_empty() || value.contains(['\r', '\n']) {
                        eprintln!("Expected one nonempty Pilot sequence for {flag}");
                        process::exit(2);
                    }
                    Box::new(std::io::Cursor::new(format!("eval-seq --model {value}\nquit\n")))
                });
            }
            "--pilot" => pilot_mode = true,
            "--pilot-solo" => {
                pilot_mode = true;
                pilot_solo = true;
            }
            "--json" => json_mode = true,
            "--eval-all" => eval_all_branches = true,
            "--profile" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --profile");
                    process::exit(2);
                }
                match pilot::PilotProfileMode::parse(&args[i]) {
                    Ok(m) => pilot_profile_mode = m,
                    Err(e) => {
                        eprintln!("{e}");
                        process::exit(2);
                    }
                }
            }
            "--cutoff" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --cutoff");
                    process::exit(2);
                }
                match args[i].parse::<u64>() {
                    Ok(v) => pilot_cutoff_cost = Some(v),
                    Err(_) => {
                        eprintln!("Invalid --cutoff '{}': expected integer SolverCost", args[i]);
                        process::exit(2);
                    }
                }
            }
            "--observe" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --observe");
                    process::exit(2);
                }
                observe_path = Some(args[i].clone());
            }
            "--obs-level" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --obs-level");
                    process::exit(2);
                }
                match ObsLevel::parse(&args[i]) {
                    Ok(lvl) => obs_level = lvl,
                    Err(e) => {
                        eprintln!("{e}");
                        process::exit(2);
                    }
                }
            }
            "--seed" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --seed");
                    process::exit(2);
                }
                match args[i].parse::<u64>() {
                    Ok(s) => seed = Some(s),
                    Err(e) => {
                        eprintln!("Invalid --seed '{}': {e}", args[i]);
                        process::exit(2);
                    }
                }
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
            "--root-leaf" => root_leaf = true,
            "--leaf-limit" => {
                i += 1;
                if i < args.len() {
                    leaf_limit = args[i].parse().unwrap_or(12);
                }
            }
            "--sat-rod" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --sat-rod");
                    process::exit(2);
                }
                match SatRodMode::parse(&args[i]) {
                    Ok(mode) => sat_rod_mode = mode,
                    Err(e) => {
                        eprintln!("{e}");
                        process::exit(2);
                    }
                }
            }
            "--fl-reach" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --fl-reach");
                    process::exit(2);
                }
                let raw = args[i].trim().to_ascii_lowercase();
                if raw == "off" || raw == "none" || raw == "inf" {
                    fl_fss_reach = None;
                } else {
                    match raw.parse::<f64>() {
                        Ok(v) if v.is_finite() && v >= 0.0 => fl_fss_reach = Some(v),
                        _ => {
                            eprintln!("Invalid --fl-reach value: {} (expected non-negative number or 'off')", args[i]);
                            process::exit(2);
                        }
                    }
                }
            }
            "--fl-metric" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("Missing argument for --fl-metric");
                    process::exit(2);
                }
                match FlFssMetric::parse(&args[i]) {
                    Ok(fm) => fl_fss_metric = fm,
                    Err(e) => {
                        eprintln!("{e}");
                        process::exit(2);
                    }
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
                    Ok(spec) => {
                        ladder = Some(spec);
                        ladder_raw = Some(args[i].clone());
                    }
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

    if pilot_input.is_some() && !pilot_mode {
        pilot_mode = true;
        pilot_solo = true;
    }

    // Standalone observatory replay & counterfactual analysis mode.
    if let Some((orig_cnf_path, trace_path)) = replay_paths {
        let cnf_text = fs::read_to_string(&orig_cnf_path).unwrap_or_else(|e| {
            eprintln!("Failed to read {orig_cnf_path}: {e}");
            process::exit(2);
        });
        let orig_formula = Formula::parse_dimacs(&cnf_text).unwrap_or_else(|e| {
            eprintln!("DIMACS parse error in {orig_cnf_path}: {e}");
            process::exit(2);
        });
        let trace_text = fs::read_to_string(&trace_path).unwrap_or_else(|e| {
            eprintln!("Failed to read trace {trace_path}: {e}");
            process::exit(2);
        });
        let trace = ParsedTrace::parse_jsonl(&trace_text).unwrap_or_else(|e| {
            eprintln!("Observatory trace parse error in {trace_path}: {e}");
            process::exit(2);
        });
        let replayed = replay_to_node(&orig_formula, &trace, &at_node).unwrap_or_else(|e| {
            eprintln!("Replay error for node '{at_node}': {e}");
            process::exit(1);
        });
        if strict_replay && !replayed.fully_verified {
            eprintln!("Replay requires a recorded formula hash at every hop");
            process::exit(2);
        }
        let snap = FormulaSnap::of(&replayed.formula);
        if pilot_mode && json_mode {
            println!(
                "{{\"event\":\"replay_ok\",\"node_path\":\"{}\",\"depth\":{},\"verified_hops\":{},\"fully_verified\":{},\"hash\":\"{}\",\"vars\":{},\"clauses\":{},\"lits\":{},\"bins\":{}}}",
                replayed.node_path,
                replayed.depth,
                replayed.verified_hops,
                replayed.fully_verified,
                replayed.formula_hash,
                snap.vars,
                snap.clauses,
                snap.lits,
                snap.bins
            );
        } else {
            println!(
                "c replay {} node={} depth={} verified_hops={} fully_verified={} hash={} vars={} clauses={} lits={} bins={}",
                if replayed.fully_verified { "verified" } else { "reconstructed" },
                replayed.node_path,
                replayed.depth,
                replayed.verified_hops,
                replayed.fully_verified,
                replayed.formula_hash,
                snap.vars,
                snap.clauses,
                snap.lits,
                snap.bins
            );
        }
        if let Some(op) = out_path {
            fs::write(&op, replayed.formula.to_dimacs()).unwrap_or_else(|e| {
                eprintln!("Failed to write replayed node CNF to {op}: {e}");
                process::exit(2);
            });
            if pilot_mode && json_mode {
                println!(
                    "{{\"event\":\"wrote_cnf\",\"path\":\"{}\"}}",
                    json_escape(&op)
                );
            } else {
                println!("c wrote replayed node CNF to {op}");
            }
        }
        if pilot_mode {
            start_pilot(
                pilot_input,
                replayed.formula,
                pilot::PilotConfig {
                    flight: Default::default(),
                    hook_fuel: 65_536,
                    live_slots: 262_144,
                    leaf_limit,
                    root_leaf,
                    fl_fss_reach,
                    fl_fss_metric,
                    json_mode,
                    eval_all_branches,
                    start_label: format!("replay:{}", replayed.node_path),
                    start_depth: replayed.depth,
                    start_flags: replayed.subtree_flags,
                    profile_mode: pilot_profile_mode,
                    cutoff_cost: pilot_cutoff_cost,
                    split_rule,
                    ladder,
                    solo: pilot_solo,
                },
            );
            return;
        }
        if counterfactual {
            alloc::reset_peak();
            let t0 = Instant::now();
            let obs: Option<Arc<Observatory>> = match &observe_path {
                Some(p) => match Observatory::from_file(p, obs_level) {
                    Ok(o) => {
                        let arc = Arc::new(o);
                        arc.emit_run_header_with_root(
                            &replayed.formula_hash,
                            snap,
                            seed,
                            split_rule.name(),
                            ladder_raw.as_deref(),
                            leaf_limit,
                            root_leaf,
                            threads,
                            fl_fss_reach,
                        );
                        Some(arc)
                    }
                    Err(e) => {
                        eprintln!("{e}");
                        process::exit(2);
                    }
                },
                None => None,
            };
            let cfg = RfsConfig {
                leaf_limit,
                root_leaf,
                trace_depth,
                ladder,
                split_rule,
                fl_fss_reach,
                fl_fss_metric,
                start_in_tree: (replayed.depth > 0).then_some(replayed.subtree_flags),
                max_solver_cost: pilot_cutoff_cost,
            };
            let (outcome, rfs_stats, _rstats) = solve_rfs_parallel_obs_at_depth(
                &replayed.formula,
                cfg,
                threads,
                obs.as_ref(),
                replayed.depth,
            );
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let peak_bytes = alloc::peak_bytes();
            let verdict = match &outcome {
                SolveOutcome::Sat(model) => {
                    if verify && !replayed.formula.verify_model(model) {
                        eprintln!("FATAL: counterfactual model verification FAILED!");
                        process::exit(1);
                    }
                    "sat"
                }
                SolveOutcome::Unsat => "unsat",
                SolveOutcome::Interrupted => "unknown",
            };
            if let Some(o) = &obs {
                o.emit_run_footer(
                    verdict,
                    &rfs_stats.work,
                    rfs_stats.nodes,
                    rfs_stats.splits,
                    rfs_stats.space_closed,
                    elapsed_ms,
                    peak_bytes,
                    rfs_stats.peak_os_threads,
                );
            }
            println!(
                "c counterfactual node={} split={} verdict={} time={:.2}ms {} {}",
                replayed.node_path,
                split_rule.name(),
                verdict,
                elapsed_ms,
                rfs_stats.format_summary(),
                rfs_stats.work.format_compact()
            );
        }
        return;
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

    if pilot_mode {
        start_pilot(
            pilot_input,
            formula,
            pilot::PilotConfig {
                flight: Default::default(),
                hook_fuel: 65_536,
                live_slots: 262_144,
                leaf_limit,
                root_leaf,
                fl_fss_reach,
                fl_fss_metric,
                json_mode,
                eval_all_branches,
                start_label: "root".to_string(),
                start_depth: 0,
                start_flags: SubtreeFlags::default(),
                profile_mode: pilot_profile_mode,
                cutoff_cost: pilot_cutoff_cost,
                split_rule,
                ladder,
                solo: pilot_solo,
            },
        );
        return;
    }

    if reduce_only {
        let bb = Arc::new(GlobalBlackboard::new(formula.num_vars));
        let mut rcfg = if compile_fast {
            ReduceConfig::compiler_algebraic()
        } else {
            ReduceConfig::full()
        }
        .with_fl_fss_reach(fl_fss_reach)
        .with_fl_fss_metric(fl_fss_metric);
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
        println!("c work {}", rstats.work.format_compact());
        return;
    }

    if !use_legacy_scheduler {
        let obs: Option<Arc<Observatory>> = match &observe_path {
            Some(p) => match Observatory::from_file(p, obs_level) {
                Ok(o) => {
                    let arc = Arc::new(o);
                    let root_hash = formula_fingerprint(&formula);
                    let init_snap = FormulaSnap::of(&formula);
                    arc.emit_run_header_with_root(
                        &root_hash,
                        init_snap,
                        seed,
                        split_rule.name(),
                        ladder_raw.as_deref(),
                        leaf_limit,
                        root_leaf,
                        threads,
                        fl_fss_reach,
                    );
                    Some(arc)
                }
                Err(e) => {
                    eprintln!("{e}");
                    process::exit(2);
                }
            },
            None => None,
        };
        let cfg = RfsConfig {
            leaf_limit,
            root_leaf,
            trace_depth,
            ladder,
            split_rule,
            fl_fss_reach,
            fl_fss_metric,
            max_solver_cost: pilot_cutoff_cost,
            ..RfsConfig::default()
        };
        let (outcome, rfs_stats, rstats, sat_rod_report) =
            solve_rfs_parallel_obs_with_rod(&formula, cfg, threads, obs.as_ref(), sat_rod_mode);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let peak_bytes = alloc::peak_bytes();
        let peak_kb = peak_bytes as f64 / 1024.0;
        let verdict = match &outcome {
            SolveOutcome::Sat(_) => "sat",
            SolveOutcome::Unsat => "unsat",
            SolveOutcome::Interrupted => "unknown",
        };
        if let Some(o) = &obs {
            o.emit_run_footer(
                verdict,
                &rfs_stats.work,
                rfs_stats.nodes,
                rfs_stats.splits,
                rfs_stats.space_closed,
                elapsed_ms,
                peak_bytes,
                rfs_stats.peak_os_threads,
            );
        }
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
            if let Some(rep) = sat_rod_report {
                println!(
                    "c sat_rod mode={} parallel={} hit={} fl={} dfs_visits={} cost={}",
                    rep.mode.label(),
                    rep.parallel,
                    rep.hit,
                    rep.fl_used,
                    rep.dfs_visits,
                    rep.cost
                );
            }
            println!("c reduce {}", rstats.format_summary());
            println!(
                "c rfs time={:.2}ms leaf_limit={} root_leaf={} {} peak={:.1}KB lits={} threads={}",
                elapsed_ms,
                leaf_limit,
                root_leaf,
                rfs_stats.format_summary(),
                peak_kb,
                formula.input_lits(),
                threads
            );
            println!("c {}", rfs_stats.leaf_stats.summary());
            println!("c work {}", rfs_stats.work.format_compact());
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

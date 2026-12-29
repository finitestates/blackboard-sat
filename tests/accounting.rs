//! Cross-layer accounting invariants. Run with cargo test --test accounting.
use blackboard_sat::{
    blackboard::GlobalBlackboard,
    lit::Formula,
    observatory::formula_fingerprint,
    pilot::{run_pilot_io, PilotConfig},
    prop::xor::WatchedXor,
    reduce::{reduce_with_config, LadderSpec, ReduceConfig},
    rfs::{
        preview_split_cubes, solve_rfs, solve_rfs_parallel, solve_rfs_parallel_obs_with_rod,
        RfsConfig, SatRodMode, SplitRule,
    },
    scheduler::SolveOutcome,
    trail::Trail,
};
use std::{io::Cursor, sync::Arc};

fn parse(text: &str) -> Formula {
    Formula::parse_dimacs(text).unwrap()
}

fn config() -> RfsConfig {
    RfsConfig {
        leaf_limit: 0,
        ladder: Some(LadderSpec::parse("none").unwrap()),
        split_rule: SplitRule::VanillaMs,
        ..RfsConfig::default()
    }
}

fn pilot(f: Formula, script: &str) -> String {
    let mut buf = Vec::new();
    run_pilot_io(
        f,
        PilotConfig {
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(script.as_bytes()),
        &mut buf,
    );
    String::from_utf8(buf).unwrap()
}

#[test]
fn xor_exit_and_copy_cost_are_independent_of_allocation() {
    let mut f = parse("p cnf 4 8\n1 2 -3 0\n1 -2 3 0\n-1 2 3 0\n-1 -2 -3 0\n1 2 -4 0\n1 -2 4 0\n-1 2 4 0\n-1 -2 -4 0\n");
    let mut x = WatchedXor::from_formula(&f);
    let mut trail = Trail::new(f.num_vars);
    x.propagate(&mut trail);
    x.run_gauss_exit(
        &mut trail,
        &f.lit_slab,
        &f.clause_offs,
        &GlobalBlackboard::new(f.num_vars),
    );
    assert!(x.rref_word_ops > 0);
    let cfg = RfsConfig {
        ladder: Some(LadderSpec::parse("xor").unwrap()),
        ..config()
    };
    let (_, before, rs) = solve_rfs(&f, cfg);
    assert_eq!(rs.solved_by, Some("t1_xor_sat"));
    // Isolate GF(2) work from the mandatory v6 normalization.
    let t0 = reduce_with_config(&f, &Arc::new(GlobalBlackboard::new(4)),
        ReduceConfig::full().with_ladder(LadderSpec::parse("none").unwrap())).1;
    assert_eq!(before.work.word_ops, t0.work.word_ops + x.rref_word_ops);
    let hash = formula_fingerprint(&f);
    f.lit_slab.reserve_exact(4096);
    f.unit_lits.reserve(2048);
    f.clause_offs.reserve(1024);
    assert_eq!(formula_fingerprint(&f), hash);
    assert_eq!(before.work, solve_rfs(&f, cfg).1.work);
}

#[test]
fn pending_t0_counts_the_same_work_as_a_normal_terminal_pass() {
    let f = parse("p cnf 2 1\n1 2 0\n");
    let run = |rounds| {
        let mut cfg = ReduceConfig::full();
        cfg.max_rounds = rounds;
        reduce_with_config(&f, &Arc::new(GlobalBlackboard::new(2)), cfg).1
    };
    let flushed = run(0);
    assert_eq!(flushed.work, run(1).work);
    assert_eq!(flushed.t0_runs, 1);
    assert_eq!(flushed.final_bins, 1);
    assert_eq!(flushed.work.scc_vertices, 4);
    assert_eq!(flushed.work.scc_edges, 2);
    assert_eq!(flushed.work.literal_reads, 4); // compact + graph construction
}

#[test]
fn pilot_can_visit_the_only_satisfying_branch_beyond_the_preview() {
    let mut text = String::from("p cnf 70 70\n");
    for v in 1..=70 {
        text.push_str(&format!("{v} "));
    }
    text.push_str("0\n");
    for v in 1..70 {
        text.push_str(&format!("-{v} 0\n"));
    }
    let f = parse(&text);
    assert_eq!(preview_split_cubes(&f, SplitRule::VanillaMs).len(), 70);
    let log = pilot(f, "eval-split vanilla-ms\nsplit vanilla-ms 69\nquit\n");
    assert!(log.lines().any(|l| l.contains("\"eval_split\"")
        && l.contains("\"verdict\":\"SAT\"")
        && l.contains("\"num_branches\":70")
        && l.contains("\"label\":\"b69\"")));
    assert!(log.contains("vanilla-ms:b69"));
    let no_plan = pilot(parse("p cnf 1 1\n1 0\n"), "eval-split vanilla-ms\n");
    assert!(no_plan.contains("No split plan"));
    assert!(!no_plan.contains("UNSAT"));
}

#[test]
fn pilot_does_not_infer_unsat_from_a_partial_cover() {
    let log = pilot(parse("p cnf 2 1\n1 0\n"), "eval-branch -1 | -1 2\n");
    assert!(log.contains("\"verdict\":\"PARTIAL\""));
    assert!(log.contains("\"logical_verdict\":\"UNKNOWN\""));
}

#[test]
fn pilot_cutoff_keeps_the_model_and_marks_missing_work() {
    let log = pilot(
        parse("p cnf 3 1\n1 2 3 0\n"),
        "eval-all on\ncutoff 12\neval-var 1\nsweep 1\n",
    );
    let event = log.lines().find(|l| l.contains("\"eval_var\"")).unwrap();
    assert!(event.contains("\"verdict\":\"CUTOFF\""));
    assert!(event.contains("\"logical_verdict\":\"SAT\""));
    assert!(event.contains("\"complete\":false"));
    let sweep = log.lines().find(|l| l.contains("\"sweep\"")).unwrap();
    let (complete, rest) = sweep.split_once("\"incomplete\":").unwrap();
    assert!(!complete.contains("\"var:1\""));
    assert!(rest.contains("\"var:1\""));
}

#[test]
fn pilot_preserves_sibling_order_and_undoable_terminal_costs() {
    let log = pilot(
        parse("p cnf 3 1\n1 2 3 0\n"),
        "branch 1 | -1 2 | -1 -2\nnext\nnext\nundo all\npass full\nstatus\nundo\n",
    );
    assert!(log.contains("manual:b2"));
    let mut statuses = log
        .lines()
        .filter(|l| l.contains("\"event\":\"status\""))
        .rev();
    assert!(statuses.next().unwrap().contains("\"cum_ticks\":0,"));
    let terminal = statuses.next().unwrap();
    assert!(terminal.contains("pass:full:SAT"));
    assert!(!terminal.contains("\"cum_ticks\":0,"));
}

#[test]
fn successful_components_keep_the_union_of_refuted_mass() {
    let f = parse("p cnf 6 2\n1 2 3 0\n4 5 6 0\n");
    for threads in [1, 2, 4] {
        let (out, st, _) = solve_rfs_parallel(&f, config(), threads);
        assert!(matches!(out, SolveOutcome::Sat(m) if f.verify_model(&m)));
        assert_eq!(st.space_closed, 15.0 / 64.0);
    }
}

#[test]
fn exhaustive_tree_preserves_the_work_vector_on_all_workers() {
    let mut text = String::from("p cnf 7 128\n");
    for bits in 0..128 {
        for v in 1..=7 {
            let l = if bits & (1 << (7 - v)) == 0 { v } else { -v };
            text.push_str(&format!("{l} "));
        }
        text.push_str("0\n");
    }
    let f = parse(&text);
    for rule in [SplitRule::VanillaMs, SplitRule::SpCube4] {
        let cfg = RfsConfig {
            split_rule: rule,
            ..config()
        };
        let (_, expected, _) = solve_rfs(&f, cfg);
        assert!(expected.splits > 1);
        for threads in [2, 4] {
            let (out, st, _) = solve_rfs_parallel(&f, cfg, threads);
            assert!(matches!(out, SolveOutcome::Unsat));
            assert_eq!((st.nodes, st.splits), (expected.nodes, expected.splits));
            assert_eq!(st.work, expected.work);
            assert_eq!(st.space_closed, 1.0);
        }
    }
}

#[test]
fn rod_visits_and_cutoff_are_separate_from_rfs_nodes() {
    let mut text = String::from("p cnf 41 42\n");
    for v in 1..=41 {
        text.push_str(&format!("{v} "));
    }
    text.push_str("0\n");
    for v in 1..=41 {
        text.push_str(&format!("{v} 0\n"));
    }
    let f = parse(&text);
    let (out, st, _, rep) =
        solve_rfs_parallel_obs_with_rod(&f, config(), 1, None, SatRodMode::Budget(8));
    let r = rep.unwrap();
    assert!(matches!(out, SolveOutcome::Sat(m) if f.verify_model(&m)));
    assert_eq!((r.dfs_visits, r.fl_used, st.nodes), (1, 0, 0));
    assert_eq!(r.ticks, st.work.cache_ticks());
    assert!(r.ticks > 0);
    for mode in [SatRodMode::Off, SatRodMode::Budget(8)] {
        let cfg = RfsConfig {
            max_cache_ticks: Some(0),
            ..config()
        };
        let (out, st, _, _) = solve_rfs_parallel_obs_with_rod(&f, cfg, 4, None, mode);
        assert!(matches!(out, SolveOutcome::Interrupted));
        assert!(st.work.is_zero());
        assert_eq!(st.nodes, 0);
    }
}

#[test]
fn pilot_next_undo_preserves_siblings() {
    let f = parse("p cnf 4 3\n1 2 3 0\n-1 2 4 0\n-2 -3 -4 0\n");
    let log = pilot(
        f,
        "branch 1 | -1 2 | -1 -2\nnext\nundo\nnext\nnext\n",
    );
    assert!(!log.contains("\"event\":\"error\""));
    let labels: Vec<&str> = log
        .lines()
        .filter(|l| l.contains("\"event\":\"status\""))
        .collect();
    assert!(labels.len() >= 6);
    assert!(labels[3].contains("\"label\":\"manual:b0[1]\"") && labels[3].contains("\"siblings\":2"));
    assert!(labels[4].contains("\"label\":\"manual:b1[-1, 2]\"") && labels[4].contains("\"siblings\":1"));
    assert!(labels[5].contains("\"label\":\"manual:b2[-1, -2]\"") && labels[5].contains("\"siblings\":0"));
}

#[test]
fn pilot_respects_configured_split_rule_and_ladder() {
    let mut text = String::from("p cnf 5 32\n");
    for bits in 0..32 {
        for v in 1..=5 {
            let l = if bits & (1 << (5 - v)) == 0 { v } else { -v };
            text.push_str(&format!("{l} "));
        }
        text.push_str("0\n");
    }
    let f = parse(&text);
    let rcfg = RfsConfig {
        leaf_limit: 0,
        split_rule: SplitRule::VanillaMs,
        ladder: Some(LadderSpec::parse("none").unwrap()),
        ..RfsConfig::default()
    };
    let (_, expected, _) = solve_rfs(&f, rcfg.clone());
    let mut buf = Vec::new();
    run_pilot_io(
        f,
        PilotConfig {
            leaf_limit: 0,
            split_rule: SplitRule::VanillaMs,
            ladder: Some(LadderSpec::parse("none").unwrap()),
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(b"auto\n"),
        &mut buf,
    );
    let log = String::from_utf8(buf).unwrap();
    let auto_line = log.lines().find(|l| l.contains("\"event\":\"autopilot\"")).unwrap();
    assert!(auto_line.contains("\"split\":\"vanilla-ms\""));
    assert!(auto_line.contains(&format!("\"cache_ticks\":{}", expected.work.cache_ticks())));
}

#[test]
fn pilot_rejects_malformed_split_index() {
    let f = parse("p cnf 4 3\n1 2 3 0\n-1 2 4 0\n-2 -3 -4 0\n");
    let log = pilot(f, "split sp-cube4 -1\nsplit sp-cube4 bogus\nstatus\n");
    let errs: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"error\"")).collect();
    assert_eq!(errs.len(), 2);
    let last_status = log.lines().filter(|l| l.contains("\"event\":\"status\"")).last().unwrap();
    assert!(last_status.contains("\"step\":0,") && last_status.contains("\"label\":\"root\""));
}

#[test]
fn pilot_probe_and_wave_vars_use_undecided_not_open() {
    let f = parse("p cnf 4 3\n1 2 3 0\n-1 2 4 0\n-2 -3 -4 0\n");
    let log = pilot(f, "probe 1\nwave-vars 2\n");
    let probe_line = log.lines().find(|l| l.contains("\"event\":\"probe\"")).unwrap();
    assert!(probe_line.contains("\"status\":\"UNDECIDED\""));
    assert!(!probe_line.contains("\"status\":\"OPEN\""));
    let wv_line = log.lines().find(|l| l.contains("\"event\":\"wave_vars\"")).unwrap();
    assert!(wv_line.contains("\"pos_status\":\"UNDECIDED\""));
    assert!(wv_line.contains("\"pos_fl_gate\":"));
    assert!(wv_line.contains("\"neg_fl_gate\":"));
}

#[test]
fn pilot_json_help_lists_all_commands() {
    let f = parse("p cnf 3 1\n1 2 3 0\n");
    let log = pilot(f, "help\n");
    let help_line = log.lines().find(|l| l.contains("\"event\":\"help\"")).unwrap();
    for cmd in ["profile", "cutoff", "wave-vars", "preview-er", "explain"] {
        assert!(help_line.contains(cmd), "missing {cmd} in JSON help: {help_line}");
    }
}

#[test]
fn pilot_per_hash_cutoff_and_effective_profiles() {
    let f = parse("p cnf 5 6\n1 2 3 0\n-1 2 4 0\n-2 -3 5 0\n3 -4 -5 0\n-1 -4 5 0\n1 -3 -5 0\n");
    let log = pilot(
        f,
        "mark root\nauto\ncutoff 1.2x\neval-var 1\nsplit sp-cube4 0\nauto\ncutoff\ngoto root\ncutoff\n",
    );
    let eval_var = log.lines().find(|l| l.contains("\"event\":\"eval_var\"")).unwrap();
    assert!(eval_var.contains("\"profile\":\"full\""));
    assert!(eval_var.contains("\"child_profile\":\"tree\""));
    let cutoffs: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"cutoff\"")).collect();
    assert_eq!(cutoffs.len(), 3);
    assert_eq!(cutoffs[0], cutoffs[2]);
    assert!(cutoffs[0].contains("\"baseline_hash\":"));
    assert_ne!(cutoffs[0], cutoffs[1]);
}

#[test]
fn pilot_explain_reports_pass_costs_and_decisive_passes() {
    let mut text = String::from("p cnf 5 32\n");
    for bits in 0..32 {
        for v in 1..=5 {
            let l = if bits & (1 << (5 - v)) == 0 { v } else { -v };
            text.push_str(&format!("{l} "));
        }
        text.push_str("0\n");
    }
    let f = parse(&text);
    let log = pilot(f, "sweep-ops 2\nexplain 1\nexplain auto\n");
    let explains: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"explain\"")).collect();
    assert_eq!(explains.len(), 2);
    assert!(explains[0].contains("\"pass_diffs\":"));
    assert!(explains[0].contains("\"baseline_decisive\":"));
    assert!(explains[0].contains("\"move_decisive\":"));
    assert!(explains[1].contains("\"passes\":"));
    assert!(explains[1].contains("\"decisive\":"));
}

#[test]
fn pilot_apply_commits_ranked_sweep_move() {
    let mut text = String::from("p cnf 5 32\n");
    for bits in 0..32 {
        for v in 1..=5 {
            let l = if bits & (1 << (5 - v)) == 0 { v } else { -v };
            text.push_str(&format!("{l} "));
        }
        text.push_str("0\n");
    }
    let f = parse(&text);
    // Find a non-autopilot rank by running sweep-ops then applying rank 1 (or 2 if 1 is autopilot)
    let log = pilot(f, "sweep-ops 2\napply 1\napply 2\n");
    assert!(log.contains("\"event\":\"apply\""), "expected apply event: {log}");
    // Step should advance to 1 once a non-autopilot move is applied
    assert!(log.contains("\"event\":\"status\",\"step\":1,"), "expected step 1 after apply: {log}");
}

#[test]
fn pilot_diff_reports_vars_bins_equivs_and_shortened_clauses() {
    let f = parse("p cnf 5 4\n1 2 3 0\n-1 2 4 0\n2 4 5 0\n-2 -4 5 0\n");
    let log = pilot(f, "mark init\ndef-or 2 4\ndiff init\npass t0\ndiff\n");
    let diffs: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"diff\"")).collect();
    assert_eq!(diffs.len(), 2);
    assert!(diffs[0].contains("\"from\":\"init\""));
    assert!(diffs[0].contains("\"new_vars\":[6]"));
    assert!(diffs[0].contains("\"dm2\":"));
    assert!(diffs[1].contains("\"from\":\"step:1(def-or:z6)\""));
}

#[test]
fn pilot_path_siblings_and_ascend() {
    let f = parse("p cnf 5 3\n1 2 3 0\n-1 2 4 0\n-2 -3 5 0\n");
    let log = pilot(
        f,
        "branch 1 | -1\nsiblings\nbranch 2 | -2\npath\nsiblings\nascend\npath\nsiblings\n",
    );
    assert!(!log.contains("\"event\":\"error\""), "unexpected error: {log}");
    let ascend_line = log.lines().find(|l| l.contains("\"event\":\"ascend\"")).unwrap();
    assert!(ascend_line.contains("\"from_step\":2,\"ancestor_step\":1"));
    assert!(ascend_line.contains("\"entered\":\"manual:b1[-1]\""));
    let sibs: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"siblings\"")).collect();
    assert_eq!(sibs.len(), 3);
    assert!(sibs[0].contains("\"remaining\":[\"manual:b1[-1]\"]"));
    assert!(sibs[1].contains("\"remaining\":[\"manual:b1[-2]\"]"));
    assert!(sibs[2].contains("\"explored\":[\"manual:b0[1]\",\"manual:b1[-1]\"]"));
    assert!(sibs[2].contains("\"remaining\":[]"));
    let paths: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"path\"")).collect();
    assert_eq!(paths.len(), 2);
    assert!(paths[0].contains("\"len\":3"));
    assert!(paths[1].contains("\"len\":3"));
}

#[test]
fn tier0_up_scc_does_not_double_count_clause_scan() {
    let f = parse("p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n");
    let cfg = ReduceConfig::full().with_ladder(LadderSpec::parse("none").unwrap());
    let (_, stats) = reduce_with_config(&f, &Arc::new(GlobalBlackboard::new(4)), cfg);
    // Compaction, existence test, adjacency construction and dynamic
    // scan. A fourth full scan from the fallback would add 3 visits.
    assert_eq!(stats.t0_runs, 1);
    assert_eq!(stats.work.clause_visits, 3 + 1 + 3 + 3);
    assert_eq!(stats.work.literal_reads, 6 + 6);
    assert_eq!(stats.work.literal_writes, 6 + 6);
    assert_eq!(stats.work.cache_ticks(), 228);
    assert_eq!(stats.work.scc_vertices, 8);
    assert_eq!(stats.work.scc_edges, 6);
}

#[test]
fn swar_leaf_early_exit_and_partition_checks_bill_fairly() {
    use blackboard_sat::rfs::measured_leaf;
    // 10-var Tier B core where the first variable pair is immediately UNSAT
    // (`1`, `-1` inside pure clauses after unit-free 2-clauses) so it exits early.
    let early = parse(
        "p cnf 10 11\n\
         1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n\
         3 4 5 0\n4 5 6 0\n5 6 7 0\n6 7 8 0\n7 8 9 0\n8 9 10 0\n9 10 3 0\n",
    );
    let (m, s) = measured_leaf(&early);
    assert!(m.is_none());
    assert!(s.partition_checks > 0);
    // `partition_checks` streams 8-byte `(u32, u32)` tuples via `bytes_copied`,
    // NOT 1:1 `word_ops`.
    assert!(s.work.bytes_copied >= s.partition_checks * 8);
    assert!(s.work.word_ops < s.partition_checks);
    assert!(s.work.cache_ticks() < s.legacy.cache_ticks());
    // Cold clause_visits should be billed only once (11 clauses), not 3x (33).
    assert_eq!(s.work.clause_visits, 11);
}

#[test]
fn oneway_bin_and_subsumption_charge_proportional_work() {
    use blackboard_sat::oneway_bin::{oneway_binary_implication_reduce, OnewayBinScratch};
    use blackboard_sat::subsumption::{forward_subsumption_and_ssr, SubsumptionScratch};

    // Binary implication chain: -1->2->3->4->5 plus long clause (-1 v 5 v 6)
    let f_ow = parse("p cnf 6 5\n1 2 0\n-2 3 0\n-3 4 0\n-4 5 0\n1 5 6 0\n");
    let mut ow_scratch = OnewayBinScratch::new(6);
    let ow_res =
        oneway_binary_implication_reduce(&f_ow, &GlobalBlackboard::new(6), &mut ow_scratch)
            .unwrap();
    assert!(ow_res.subsumed + ow_res.strengthened > 0);
    assert!(ow_scratch.work.binary_edges > 0);
    assert!(ow_scratch.work.clause_visits >= f_ow.num_clauses() as u64);
    assert!(ow_scratch.work.cache_ticks() > 0);

    // Subsumption + SSR formula: (1 2) subsumes (1 2 3)
    let f_sub = parse("p cnf 4 3\n1 2 0\n1 2 3 0\n-1 2 4 0\n");
    let mut pos = vec![Vec::new(); 5];
    let mut neg = vec![Vec::new(); 5];
    let mut sub_scratch = SubsumptionScratch::new();
    let sub_res = forward_subsumption_and_ssr(
        &f_sub,
        &GlobalBlackboard::new(4),
        &mut pos,
        &mut neg,
        &mut sub_scratch,
    );
    assert_eq!(sub_res.subsumed, 1);
    assert!(sub_scratch.work.word_ops > 0);
    assert!(sub_scratch.work.clause_visits >= f_sub.num_clauses() as u64);
    assert!(sub_scratch.work.cache_ticks() > 0);
}

#[test]
fn tier1_xor_bills_from_formula_clause_scan() {
    let f = parse(
        "p cnf 4 8\n1 2 -3 0\n1 -2 3 0\n-1 2 3 0\n-1 -2 -3 0\n1 2 -4 0\n1 -2 4 0\n-1 2 4 0\n-1 -2 -4 0\n",
    );
    let cfg = RfsConfig {
        ladder: Some(LadderSpec::parse("xor").unwrap()),
        ..config()
    };
    let (_, st, rs) = solve_rfs(&f, cfg);
    assert_eq!(rs.solved_by, Some("t1_xor_sat"));
    assert!(st.work.word_ops > 0);
    assert!(st.work.clause_visits >= f.num_clauses() as u64);
    assert!(st.work.literal_reads >= f.input_lits() as u64);
}

#[test]
fn subsumption_compaction_bills_literal_writes() {
    use blackboard_sat::subsumption::{forward_subsumption_and_ssr, SubsumptionScratch};

    let f_sub = parse("p cnf 4 3\n1 2 0\n1 2 3 0\n-1 2 4 0\n");
    let mut pos = vec![Vec::new(); 5];
    let mut neg = vec![Vec::new(); 5];
    let mut sub_scratch = SubsumptionScratch::new();
    let res = forward_subsumption_and_ssr(
        &f_sub,
        &GlobalBlackboard::new(4),
        &mut pos,
        &mut neg,
        &mut sub_scratch,
    );
    assert_eq!(res.subsumed, 1);
    let nf = res.next_formula.expect("expected compacted formula");
    assert!(sub_scratch.work.literal_writes >= nf.lit_slab.len() as u64);
}

#[test]
fn dl_early_exit_does_not_trigger_fallback_scan() {
    use blackboard_sat::fl_probe::{fl_probe_double_lookahead, FlProbeScratch};

    // Pure 3-SAT formula: `fl_probe_depth1` exits early with `NoBinsOrDerived` (0 binary clauses).
    let f = parse("p cnf 4 2\n1 2 3 0\n-1 -2 4 0\n");
    let mut scratch = FlProbeScratch::new(f.num_vars);
    let bb = GlobalBlackboard::new(f.num_vars);
    let _ = blackboard_sat::fl_probe::fl_probe_depth1(&f, &bb, &mut scratch);
    let before = scratch.work;
    let _ = fl_probe_double_lookahead(&f, &bb, &mut scratch);
    let delta = scratch.work.delta(&before);
    assert_eq!(delta.word_ops, 1);
    assert_eq!(delta.clause_visits, 0);
    assert_eq!(delta.literal_reads, 0);
}

#[test]
fn fl_local_bills_two_watchlist_build_scans() {
    // 2 binary clauses + 1 ternary clause -> m=3, lit_slab.len()=7.
    let f = parse("p cnf 4 3\n1 2 0\n-2 3 0\n1 3 4 0\n");
    let log = pilot(f, "fl-local cands hops=1 limit=4 1\nstatus\n");
    let status = log
        .lines()
        .filter(|l| l.contains("\"event\":\"status\""))
        .last()
        .unwrap();
    // 2 * m = 6 clause_visits (48 ticks) + 2 * L = 14 literal_reads (14 ticks) + neighborhood + probe.
    assert!(!log.contains("\"event\":\"error\""), "unexpected error: {log}");
    let cum_ticks: u64 = status
        .split_once("\"cum_ticks\":")
        .unwrap()
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap();
    assert!(cum_ticks >= 48 + 14, "expected >= 62 ticks, got {cum_ticks} in {status}");
}

#[test]
fn work_v10_version_and_checkpoint_header() {
    assert_eq!(blackboard_sat::work::ACCOUNTING_VERSION, "work-v10");
    let f = parse("p cnf 3 1\n1 2 3 0\n");
    let log = pilot(f, "solo on\neval-seq noop\n");
    assert!(
        log.contains("\"accounting_version\":\"work-v10\""),
        "expected work-v10 in eval_seq JSON: {log}"
    );
    let path = std::env::temp_dir().join(format!("v40-{}.pilotcp", std::process::id()));
    let log = pilot(parse("p cnf 3 2\n1 2 0\n2 3 0\n"), &format!(
        "solo on\nmacro p = solve-leaf\ncutoff 1\neval-seq split 1 recurse p\ncheckpoint a\nsave-checkpoint a {}\n",path.display()));
    assert!(!log.contains(r#""event":"error""#), "{log}");
    let bytes = std::fs::read(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(bytes.starts_with(b"Pilot-v40-a-work-v10\n"));
}

#[test]
fn work_v5_legacy_scalar_predicates_bill_uniform_work() {
    let f = parse("p cnf 4 3\n1 2 0\n-2 3 0\n1 3 4 0\n");
    let log = pilot(
        f,
        "solo on\neval-seq if m2 > 0 then noop else noop\neval-seq if m2_eff > 0 then noop else noop\n",
    );
    let evals: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"eval_seq\"")).collect();
    assert_eq!(evals.len(), 2, "{log}");
    let parse_sel = |row: &str| -> u64 {
        row.split_once("\"selector_ticks\":")
            .unwrap()
            .1
            .split([',', '}'])
            .next()
            .unwrap()
            .parse()
            .unwrap()
    };
    let m2_ticks = parse_sel(evals[0]);
    let m2_eff_ticks = parse_sel(evals[1]);
    assert!(m2_ticks > 0, "expected legacy `m2 > 0` predicate to bill > 0 ticks: {}", evals[0]);
    assert!(m2_eff_ticks > m2_ticks, "expected `m2_eff > 0` ({m2_eff_ticks}) > `m2 > 0` ({m2_ticks})");
}

#[test]
fn work_v5_legacy_selectors_bill_streaming_cache_hits() {
    let f = parse("p cnf 5 4\n1 2 0\n-2 3 0\n1 3 4 0\n-1 4 5 0\n");
    let log = pilot(
        f,
        "solo on\nmacro leaf = solve-leaf\nmacro one = split @top-var recurse leaf\nmacro two = if has @top-var then split @top-var recurse leaf else leaf\neval-seq one\neval-seq two\n",
    );
    let evals: Vec<&str> = log.lines().filter(|l| l.contains("\"event\":\"eval_seq\"")).collect();
    assert_eq!(evals.len(), 2, "{log}");
    let parse_sel = |row: &str| -> u64 {
        row.split_once("\"selector_ticks\":")
            .unwrap()
            .1
            .split([',', '}'])
            .next()
            .unwrap()
            .parse()
            .unwrap()
    };
    let once = parse_sel(evals[0]);
    let twice = parse_sel(evals[1]);
    assert!(once > 0, "expected discovery selector_ticks > 0: {}", evals[0]);
    assert!(
        twice > once && twice < once * 2,
        "expected unified streaming cache-hit cost (once={once}, twice={twice})"
    );
}

#[test]
fn v6_board_binary_output_is_charged_once() {
    use blackboard_sat::lit::lit_pos;
    let f = parse("p cnf 3 1\n1 2 3 0\n");
    let bb = Arc::new(GlobalBlackboard::new(3));
    bb.publish_bin(lit_pos(1), lit_pos(2));
    let (out, stats) = reduce_with_config(&f, &bb,
        ReduceConfig::full().with_ladder(LadderSpec::parse("none").unwrap()));
    let blackboard_sat::reduce::ReduceOutcome::Reduced(residual, _) = out else {panic!("expected residual")};
    assert_eq!(residual.input_lits(), 5);
    assert_eq!(stats.work.literal_writes, 3 + 2 + 2); // clause, published pair, adjacency
    assert_eq!(stats.work.literal_reads, 3 + 2 + 2 + 3);
}

#[test]
fn v6_conflicting_input_units_bill_the_visited_prefix() {
    use blackboard_sat::lit::{lit_neg,lit_pos};
    let mut f=parse("p cnf 3 0\n");
    f.unit_lits=vec![lit_pos(1),lit_neg(lit_pos(1)),lit_pos(3)];
    let (_,stats)=reduce_with_config(&f,&Arc::new(GlobalBlackboard::new(3)),ReduceConfig::full());
    assert_eq!(stats.solved_by,Some("init_unit_unsat"));
    assert_eq!(stats.work.literal_reads,2);
    assert_eq!(stats.work.cache_ticks(),4);
}

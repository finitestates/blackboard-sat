//! Independent raw counts, projection and execution contracts.
use blackboard_sat::{
    lit::{lit_from_dimacs, Formula, MeteredFormula},
    pilot_ops::{check_clause_rup, RupStatus},
    work::{CostModel, Work},
};

#[test]
fn projected_cost_survives_every_chunk_boundary() {
    let pieces = [1, 7, 33, 23, 40, 40, 63, 64, 65].map(|bytes_copied| Work {
        bytes_copied,
        word_ops: 2,
        ..Work::default()
    });
    for model in [
        CostModel::Uniform,
        CostModel::MemCost,
        CostModel::BusTraffic,
    ] {
        let mut total = Work::default();
        for w in pieces {
            total += w
        }
        for i in 0..=pieces.len() {
            let mut carry = 0;
            let a: u64 = pieces[..i]
                .iter()
                .map(|w| w.stream_cost(model, &mut carry))
                .sum();
            let mut restored = carry;
            let b: u64 = pieces[i..]
                .iter()
                .map(|w| w.stream_cost(model, &mut restored))
                .sum();
            assert_eq!(a + b, total.cost(model));
        }
    }
}

#[test]
fn verification_and_iterator_only_charge_consumed_prefixes() {
    for n in [1, 1000] {
        let f = Formula::parse_dimacs(&format!("p cnf 3 {n}\n{}", "1 2 3 0\n".repeat(n))).unwrap();
        let mut w = Work::default();
        assert!(!MeteredFormula::new(&f, &mut w).verify(&[0; 4]));
        assert_eq!((w.clause_scans, w.literal_reads), (1, 3));
        let mut w = Work::default();
        assert!(MeteredFormula::new(&f, &mut w).verify(&[1; 4]));
        assert_eq!((w.clause_scans, w.literal_reads), (n as u64, n as u64));
        let mut w = Work::default();
        assert_eq!(
            MeteredFormula::new(&f, &mut w)
                .scan_clause(0)
                .iter()
                .take(2)
                .count(),
            2
        );
        assert_eq!((w.clause_scans, w.literal_reads), (1, 2));
    }
}

#[test]
fn rup_charges_watch_visits_and_tautology_validation() {
    let f = Formula::parse_dimacs("p cnf 5 5\n1 0\n-1 2 0\n-2 3 0\n-3 4 0\n-4 5 0\n").unwrap();
    let r = check_clause_rup(&f, &[lit_from_dimacs(5)]);
    assert_eq!(r.status, RupStatus::Rup);
    assert!(r.work.watch_visits > 0);
    let taut = check_clause_rup(&f, &[lit_from_dimacs(1), lit_from_dimacs(-1)]);
    assert_eq!(taut.work.literal_reads, 2);
    assert!(taut.cost > 0);
}

fn run_pilot_solo(dimacs: &str, script: &str) -> String {
    let f = Formula::parse_dimacs(dimacs).unwrap();
    let mut out = Vec::new();
    let mut cfg = blackboard_sat::pilot::PilotConfig::default();
    cfg.json_mode = true;
    cfg.solo = true;
    blackboard_sat::pilot::run_pilot_io(
        f,
        cfg,
        std::io::Cursor::new(format!("{script}\naudit-work\nquit\n").into_bytes()),
        &mut out,
    );
    String::from_utf8(out).unwrap()
}

fn json_u64(line: &str, key: &str) -> u64 {
    let pat = format!("\"{key}\":");
    let pos = line.find(&pat).unwrap_or_else(|| panic!("missing {pat} in {line}"));
    let rest = &line[pos + pat.len()..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..end].parse().unwrap()
}

#[test]
fn every_reduce_pass_meters_real_work_without_linear_fallback() {
    use blackboard_sat::blackboard::GlobalBlackboard;
    use blackboard_sat::reduce::{reduce_with_config, LadderSpec, ReduceConfig};
    use std::sync::Arc;

    // Formula with binaries, 3-clauses, XOR3, AMO, gate-like structure, and pure literals.
    let mixed = Formula::parse_dimacs(
        "p cnf 10 18\n\
         1 2 -3 0\n1 -2 3 0\n-1 2 3 0\n-1 -2 -3 0\n\
         -4 -5 0\n-4 -6 0\n-5 -6 0\n4 5 6 0\n\
         -7 4 0\n-7 5 0\n7 -4 -5 0\n\
         -8 4 0\n-8 5 0\n8 -4 -5 0\n\
         1 9 10 0\n-1 9 10 0\n2 9 -10 0\n-2 -9 10 0\n",
    )
    .unwrap();
    let tiny = Formula::parse_dimacs("p cnf 2 1\n1 2 0\n").unwrap();

    let base_cfg = ReduceConfig::full()
        .with_ladder(LadderSpec::parse("none").unwrap())
        .with_fl_fss_reach(None);
    let base_mixed = reduce_with_config(&mixed, &Arc::new(GlobalBlackboard::new(mixed.num_vars)), base_cfg).1;

    // Every named pass must execute without tripping the loud !work_delta.is_zero() assertion,
    // both on the rich formula and on the minimal 1-clause early-exit formula.
    for name in [
        "oneway_fl",
        "xor",
        "amo",
        "amk",
        "t2",
        "oneway_bin",
        "ssr",
        "gate",
        "fl",
        "fl1",
        "dl",
        "vivify",
        "hbr_sub",
        "probe_hbr",
        "ple",
        "autarky",
        "bve",
        "bce",
        "cpr",
        "horn",
    ] {
        let ladder = if name == "t2" {
            // Tier2 requires XOR or AMO in context to be active.
            LadderSpec::parse("amo,t2").unwrap()
        } else {
            LadderSpec::parse(name).unwrap()
        };
        let cfg = ReduceConfig::full()
            .with_ladder(ladder)
            .with_fl_fss_reach(None);
        let (_, s_tiny) =
            reduce_with_config(&tiny, &Arc::new(GlobalBlackboard::new(tiny.num_vars)), cfg);
        assert!(
            !s_tiny.work.is_zero(),
            "pass {name} reported zero total work on tiny formula"
        );
        let (_, s_mixed) =
            reduce_with_config(&mixed, &Arc::new(GlobalBlackboard::new(mixed.num_vars)), cfg);
        assert!(
            s_mixed.work.mem_cost() > base_mixed.work.mem_cost(),
            "pass {name} failed to bill work beyond T0 ({} <= {})",
            s_mixed.work.mem_cost(),
            base_mixed.work.mem_cost()
        );
    }

    // Renamable-Horn pass must charge Aspvall 2-SAT SCC + fixpoint work (not a 1x scan fallback).
    let ren_horn = Formula::parse_dimacs(
        "p cnf 4 5\n\
         1 2 3 0\n-1 2 4 0\n-2 3 4 0\n-3 -4 1 0\n-1 -2 -3 0\n",
    )
    .unwrap();
    let cfg_horn = ReduceConfig::full().with_ladder(LadderSpec::parse("horn").unwrap());
    let (_, stats_horn) = reduce_with_config(
        &ren_horn,
        &Arc::new(GlobalBlackboard::new(ren_horn.num_vars)),
        cfg_horn,
    );
    assert!(
        stats_horn.work.scc_vertices > 0 && stats_horn.work.clause_scans > ren_horn.num_clauses() as u64,
        "expected Aspvall SCC + fixpoint work in Horn pass, got {:?}",
        stats_horn.work
    );
}

#[test]
fn articulation_scratch_meters_clause_scan_and_tarjan_dfs() {
    use blackboard_sat::lit::ArticulationScratch;

    let small = Formula::parse_dimacs(
        "p cnf 5 4\n1 2 3 0\n2 3 1 0\n1 4 5 0\n4 5 1 0\n",
    )
    .unwrap();
    let larger = Formula::parse_dimacs(
        "p cnf 9 8\n\
         1 2 3 0\n2 3 4 0\n3 4 5 0\n4 5 1 0\n\
         1 6 7 0\n6 7 8 0\n7 8 9 0\n8 9 1 0\n",
    )
    .unwrap();

    let mut art = ArticulationScratch::new(16);
    let mut w_small = Work::default();
    let _ = art.compute_cut_balance(&small, &mut w_small);
    let mut w_large = Work::default();
    let _ = art.compute_cut_balance(&larger, &mut w_large);

    assert_eq!(w_small.clause_scans, small.num_clauses() as u64);
    assert_eq!(w_large.clause_scans, larger.num_clauses() as u64);
    assert!(w_small.scc_vertices >= 5 && w_small.scc_edges > 0 && w_small.bytes_copied > 0);
    assert!(w_large.scc_vertices > w_small.scc_vertices);
    assert!(w_large.scc_edges > w_small.scc_edges);
    assert!(w_large.mem_cost() > w_small.mem_cost());
}

#[test]
fn native_rfs_factoring_and_compaction_bill_and_conserve_observatory() {
    use blackboard_sat::observatory::{ObsLevel, Observatory};
    use blackboard_sat::rfs::{solve_rfs, solve_rfs_obs, solve_rfs_parallel, RfsConfig};
    use blackboard_sat::reduce::LadderSpec;
    use blackboard_sat::scheduler::SolveOutcome;
    use std::sync::Arc;

    // Two disjoint 4-var UNSAT components (each is an all-8-sign 3-SAT block on 3 vars + 1 coupled var)
    // with T0-only ladder and leaf_limit=0 so RFS is forced to split/factor both components.
    let mut dimacs = String::from("p cnf 6 16\n");
    for offset in [0, 3] {
        for mask in 0..8 {
            let l1 = if (mask & 1) != 0 { offset + 1 } else { -(offset + 1) };
            let l2 = if (mask & 2) != 0 { offset + 2 } else { -(offset + 2) };
            let l3 = if (mask & 4) != 0 { offset + 3 } else { -(offset + 3) };
            dimacs.push_str(&format!("{l1} {l2} {l3} 0\n"));
        }
    }
    let f = Formula::parse_dimacs(&dimacs).unwrap();
    let cfg = RfsConfig {
        leaf_limit: 0,
        ladder: Some(LadderSpec::parse("none").unwrap()),
        ..RfsConfig::default()
    };

    let trace_path =
        std::env::temp_dir().join(format!("rfs-factor-v11b-{}.jsonl", std::process::id()));
    let (out_s, stats_s, _) = {
        let obs = Arc::new(
            Observatory::from_file(trace_path.to_str().unwrap(), ObsLevel::Passes).unwrap(),
        );
        solve_rfs_obs(&f, cfg, Some(&obs))
    };
    let (out_s2, stats_s2, _) = solve_rfs(&f, cfg);
    let (out_p2, stats_p2, _) = solve_rfs_parallel(&f, cfg, 2);
    let (out_p4, stats_p4, _) = solve_rfs_parallel(&f, cfg, 4);

    assert!(matches!(out_s, SolveOutcome::Unsat));
    assert!(matches!(out_s2, SolveOutcome::Unsat));
    assert!(matches!(out_p2, SolveOutcome::Unsat));
    assert!(matches!(out_p4, SolveOutcome::Unsat));
    assert!(stats_s.comp_splits >= 1, "expected component factoring");
    // Serial, observed, 2-thread, and 4-thread RFS must agree identically on the full Work vector.
    assert_eq!(stats_s.work, stats_s2.work);
    assert_eq!(stats_s.work, stats_p2.work);
    assert_eq!(stats_s.work, stats_p4.work);

    let trace = std::fs::read_to_string(&trace_path).unwrap();
    let _ = std::fs::remove_file(&trace_path);
    assert!(trace.contains("\"op\":\"factor\""), "{trace}");
    assert!(trace.contains("\"type\":\"factor_split\""), "{trace}");
    let last_line = trace.lines().last().unwrap();
    let cum_work = last_line.split_once("\"cum_work\":").unwrap().1;
    assert_eq!(json_u64(cum_work, "cost"), stats_s.work.mem_cost());
}

#[test]
fn eo_selectors_do_not_double_bill_zero_binary_formulas() {
    // Pure 3-SAT formula with zero binary clauses (40 clauses).
    let mut dimacs = String::from("p cnf 12 40\n");
    for i in 0..40 {
        let a = (i % 12) + 1;
        let b = ((i * 3 + 1) % 12) + 1;
        let c = ((i * 5 + 2) % 12) + 1;
        let (a, b, c) = if a == b || b == c || a == c {
            (1, 2, 3)
        } else {
            (a, b, c)
        };
        dimacs.push_str(&format!("{a} -{b} {c} 0\n"));
    }
    for sel in ["@smallest-eo", "@tightest-eo", "@top-eo-var", "@top-amo-var"] {
        let log = run_pilot_solo(&dimacs, &format!("eval-seq if has {sel} then noop"));
        assert!(log.contains("\"consistent\":true"), "{sel}: {log}");
        let ev = log
            .lines()
            .find(|l| l.contains("\"event\":\"eval_seq\""))
            .unwrap();
        let total_work = ev.split_once("\"total_work\":").unwrap().1;
        // With empty-binary short-circuit and no redundant transform_work wrapper,
        // clause_scans must be 1x (40), not 2x (80).
        let cl_v = json_u64(total_work, "cl_s");
        assert_eq!(
            cl_v, 40,
            "{sel} should visit each clause once on 0-binary formula, got cl_v={cl_v} in {ev}"
        );
    }
}

#[test]
fn selector_cutoff_does_not_cache_partial_discovery_and_er_tiebreaks_deterministically() {
    // Structured formula with bridges, XOR3, BVA shared remainders, sim-eq, and cut vertex.
    let dimacs = "p cnf 10 18\n\
        1 2 -3 0\n1 -2 3 0\n-1 2 3 0\n-1 -2 -3 0\n\
        -1 -4 0\n-2 -4 0\n-3 -4 0\n\
        4 5 6 0\n-4 5 6 0\n4 -5 6 0\n\
        5 7 8 0\n6 7 8 0\n\
        7 9 0\n-7 10 0\n8 9 0\n-8 10 0\n\
        9 10 1 0\n-9 -10 2 0\n";

    for sel in [
        "@top-bridge",
        "@top-xor3",
        "@top-xor3-miss",
        "@top-bva",
        "@top-sim-eq",
        "@top-cut-var",
    ] {
        let full = run_pilot_solo(dimacs, &format!("eval-seq if has {sel} then noop"));
        assert!(full.contains("\"consistent\":true"), "{sel}: {full}");
        let full_ev = full
            .lines()
            .find(|l| l.contains("\"event\":\"eval_seq\""))
            .unwrap();
        let full_cost = json_u64(full_ev, "total_cost");
        assert!(full_cost > 10, "{sel} cost too small: {full_cost}");

        // Interrupting mid-discovery and retrying with full budget must match full discovery cost
        // (proving over-budget partial results were NOT cached).
        let cut = full_cost / 2;
        let retry = run_pilot_solo(
            dimacs,
            &format!(
                "cutoff-cost {cut}\neval-seq if has {sel} then noop\n\
                 cutoff-cost off\neval-seq if has {sel} then noop"
            ),
        );
        assert!(retry.contains("\"consistent\":true"), "{sel} retry: {retry}");
        let evals: Vec<&str> = retry
            .lines()
            .filter(|l| l.contains("\"event\":\"eval_seq\""))
            .collect();
        assert_eq!(evals.len(), 2, "{sel}: {retry}");
        assert!(evals[0].contains("\"verdict\":\"CUTOFF\""), "{sel}: {}", evals[0]);
        assert!(!evals[1].contains("\"verdict\":\"CUTOFF\""), "{sel}: {}", evals[1]);
        assert_eq!(
            json_u64(evals[1], "total_cost"),
            full_cost,
            "{sel} cached partial discovery across cutoff"
        );
    }

    // Verify @top-er tie-breaking order across all 4 polarity quadrants `(-,-), (-,+), (+,-), (+,+)`.
    // Variables 1 and 2 appear once in each of the 4 sign combinations (with distinct 3rd vars);
    // dominant polarity must tie-break to `(-1, -2)`.
    let er_tie = "p cnf 6 4\n1 2 3 0\n1 -2 4 0\n-1 2 5 0\n-1 -2 6 0\n";
    let log = run_pilot_solo(er_tie, "eval-seq if has @top-er then def-or @top-er");
    assert!(log.contains("\"consistent\":true"), "{log}");
    assert!(!log.contains("\"event\":\"error\""), "{log}");
    assert!(log.contains("def-or -1 -2"), "expected (-1, -2) tie-break in {log}");
}

#[test]
fn metadata_scan_and_jump_have_independent_prices() {
    let f = Formula::parse_dimacs("p cnf 3 2\n1 2 3 0\n-1 2 0\n").unwrap();
    let mut w = Work::default();
    let mut view = MeteredFormula::new(&f, &mut w);
    for id in 0..2 {
        if view.clause_len(id) == 2 {
            assert_eq!(view.scan_clause(id).iter().count(), 2);
        }
    }
    assert_eq!(w.mem_cost(), 6);
    let _ = MeteredFormula::new(&f, &mut w).clause_jump(0).read(1);
    assert_eq!((w.clause_scans, w.clause_jumps, w.literal_reads, w.word_ops), (1, 1, 3, 2));
    assert_eq!(w.mem_cost(), 15);
}

#[test]
fn watch_blocker_avoids_the_body_jump() {
    use blackboard_sat::{prop::cnf_2wl::Cnf2WL, trail::Trail};
    let f = Formula::parse_dimacs("p cnf 3 1\n1 2 3 0\n").unwrap();
    for blocked in [true, false] {
        let mut cnf = Cnf2WL::from_formula(&f);
        let mut trail = Trail::new(3);
        if blocked {
            trail.enqueue(lit_from_dimacs(2)).unwrap();
        }
        trail.enqueue(lit_from_dimacs(-1)).unwrap();
        let _ = cnf.propagate(&mut trail);
        assert_eq!(cnf.work.watch_visits, 1);
        assert_eq!(cnf.work.clause_jumps, u64::from(!blocked));
        assert_eq!(cnf.work.clause_scans, 0);
    }
}

//! Regression tests for `fl-local` (candidate-scoped and cone-scoped failed-literal probing),
//! `fuel-v1` cost accounting, soundness (no false SAT from sub-formula cones), witness lifting,
//! selector integration, comma-ladder `pass fl1,dl`, and argument validation.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

fn run_pilot(input: &str, solo: bool, commands: &str) -> String {
    let mut buf = vec![];
    run_pilot_io(
        Formula::parse_dimacs(input).unwrap(),
        PilotConfig {
            solo,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(commands),
        &mut buf,
    );
    let log = String::from_utf8(buf).unwrap();
    assert_eq!(
        log.matches(r#""event":"ready""#).count(),
        commands.lines().count() + 1,
        "{log}"
    );
    log
}

fn events<'a>(log: &'a str, event: &str) -> Vec<&'a str> {
    log.lines()
        .filter(|l| l.contains(&format!(r#""event":"{event}""#)))
        .collect()
}

fn count(row: &str, key: &str) -> u64 {
    row.split_once(&format!(r#""{key}":"#))
        .unwrap_or_else(|| panic!("missing key {key} in {row}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn fl_local_cands_vs_cone_deduction_work_accounting_and_witness_lifting() {
    // Component A (vars 1..=5): +1 => 2 and +1 => 3, with (-2, -3) so +1 fails => forces -1.
    // Plus (1, 4) so -1 forces +4, and (-4, 5) forces +5.
    // Component B (vars 6..=45): 80 satisfiable 3-clauses as padding so m >> |C_local|.
    let mut clauses: Vec<String> = vec![
        "-1 2 0".into(),
        "-1 3 0".into(),
        "-2 -3 0".into(),
        "1 4 0".into(),
        "-4 5 0".into(),
        "2 3 0".into(),
    ];
    for i in 0..40 {
        let a = 6 + (i % 40);
        let b = 6 + ((i + 1) % 40);
        let c = 6 + ((i + 2) % 40);
        clauses.push(format!("{a} {b} {c} 0"));
        clauses.push(format!("{a} -{b} {c} 0"));
    }
    let cnf = format!("p cnf 45 {}\n{}\n", clauses.len(), clauses.join("\n"));

    // 1) Candidate-scoped in REPL: probes local neighborhood, full-formula watchlists.
    let log_cands = run_pilot(&cnf, false, "fl-local cands hops=1 1\n");
    assert!(events(&log_cands, "error").is_empty(), "{log_cands}");
    let ev_cands = events(&log_cands, "fl_local");
    assert_eq!(ev_cands.len(), 1, "{log_cands}");
    assert!(ev_cands[0].contains(r#""mode":"cands""#), "{}", ev_cands[0]);
    assert!(
        ev_cands[0].contains(r#""outcome":"REDUCED""#),
        "{}",
        ev_cands[0]
    );
    assert!(count(ev_cands[0], "units") >= 1, "{}", ev_cands[0]);
    let cands_cost = count(ev_cands[0], "cost");
    assert!(cands_cost > 0, "cands mode must bill positive cost");
    assert_eq!(cands_cost, count(ev_cands[0], "cum_cost"));

    // 2) Cone-scoped in REPL: extracts compact local sub-formula, strictly cheaper than cands mode.
    let log_cone = run_pilot(&cnf, false, "fl-local cone hops=1 1\n");
    assert!(events(&log_cone, "error").is_empty(), "{log_cone}");
    let ev_cone = events(&log_cone, "fl_local");
    assert_eq!(ev_cone.len(), 1, "{log_cone}");
    assert!(ev_cone[0].contains(r#""mode":"cone""#), "{}", ev_cone[0]);
    assert!(
        ev_cone[0].contains(r#""outcome":"REDUCED""#),
        "{}",
        ev_cone[0]
    );
    assert!(count(ev_cone[0], "units") >= 1, "{}", ev_cone[0]);
    assert!(count(ev_cone[0], "cone_clauses") < clauses.len() as u64);
    assert!(count(ev_cone[0], "cone_vars") < 45);
    let cone_cost = count(ev_cone[0], "cost");
    assert!(cone_cost > 0, "cone mode must bill positive cost");
    assert_eq!(cone_cost, count(ev_cone[0], "cum_cost"));
    // On a larger connected formula with binary chains radiating from the local cone,
    // cone mode avoids propagating down distant chains and costs strictly fewer cost than cands mode.
    let mut wide: Vec<String> = vec!["1 2 0".into(), "-1 3 0".into(), "2 3 0".into()];
    for i in 3..120 {
        wide.push(format!("-{} {} 0", i, i + 1));
        wide.push(format!("{} {} {} 0", i, i + 1, ((i + 7) % 120) + 1));
    }
    let wide_cnf = format!(
        "p cnf 121 {}
{}
",
        wide.len(),
        wide.join(
            "
"
        )
    );
    let wc_cands = events(
        &run_pilot(
            &wide_cnf,
            false,
            "fl-local cands hops=1 1
",
        ),
        "fl_local",
    )[0]
    .to_string();
    let wc_cone = events(
        &run_pilot(
            &wide_cnf,
            false,
            "fl-local cone hops=1 1
",
        ),
        "fl_local",
    )[0]
    .to_string();
    let wt_cands = count(&wc_cands, "cost");
    let wt_cone = count(&wc_cone, "cost");
    assert!(
        wt_cone < wt_cands,
        "cone mode ({wt_cone}) should cost strictly fewer cost than cands mode ({wt_cands}) on a wide binary-chain graph"
    );

    // 3) Witness lifting through UndoStack in both modes under Solo + verify-model.
    let mut small_clauses: Vec<String> = vec![
        "-1 2 0".into(),
        "-1 3 0".into(),
        "-2 -3 0".into(),
        "1 4 0".into(),
        "-4 5 0".into(),
        "2 3 0".into(),
        "6 7 8 0".into(),
        "7 8 9 0".into(),
        "8 9 10 0".into(),
    ];
    small_clauses.push("6 9 10 0".into());
    let small_cnf = format!(
        "p cnf 10 {}\n{}\n",
        small_clauses.len(),
        small_clauses.join("\n")
    );
    for mode in ["cands", "cone"] {
        let cmds = format!(
            "macro go = fl-local {mode} hops=1 1 ; solve-leaf\neval-seq go\nverify-model\n"
        );
        let log = run_pilot(&small_cnf, true, &cmds);
        assert!(events(&log, "error").is_empty(), "mode={mode}: {log}");
        let es = events(&log, "eval_seq");
        assert_eq!(es.len(), 1, "mode={mode}: {log}");
        assert!(
            es[0].contains(r#""verdict":"SAT""#),
            "mode={mode}: {}",
            es[0]
        );
        let vm = events(&log, "verify_model");
        assert_eq!(vm.len(), 1, "mode={mode}: {log}");
        assert!(
            vm[0].contains(r#""message":"verified""#),
            "mode={mode}: {}",
            vm[0]
        );
    }
}

#[test]
fn fl_local_cone_never_claims_false_sat_and_soundly_detects_local_unsat() {
    // Component A (vars 1..=3): tiny SAT binary component where probing +1 satisfies all of Component A.
    // Component B (vars 4..=5): UNSAT 2-SAT core, completely disconnected from Component A.
    let cnf_outside_unsat = "\
p cnf 5 6
1 2 0
-1 3 0
4 5 0
4 -5 0
-4 5 0
-4 -5 0
";
    // Cone around var 1 sees only Component A (SAT), MUST NOT report SAT for full formula.
    let log = run_pilot(cnf_outside_unsat, false, "fl-local cone hops=1 1\n");
    assert!(events(&log, "error").is_empty(), "{log}");
    let ev = events(&log, "fl_local");
    assert_eq!(ev.len(), 1, "{log}");
    assert!(
        !ev[0].contains(r#""outcome":"SAT""#),
        "cone mode must never claim SAT from a sub-formula: {}",
        ev[0]
    );

    // Solving after cone probing must still prove UNSAT.
    let log_solve = run_pilot(
        cnf_outside_unsat,
        true,
        "eval-seq fl-local cone hops=1 1 ; solve-leaf\n",
    );
    assert!(events(&log_solve, "error").is_empty(), "{log_solve}");
    let es = events(&log_solve, "eval_seq");
    assert_eq!(es.len(), 1);
    assert!(es[0].contains(r#""verdict":"UNSAT""#), "{}", es[0]);

    // Conversely, when Component A itself is UNSAT and Component B is SAT padding,
    // cone mode around var 1 soundly detects UNSAT immediately.
    let cnf_local_unsat = "\
p cnf 8 7
1 2 0
1 -2 0
-1 2 0
-1 -2 0
3 4 5 0
5 6 7 0
6 7 8 0
";
    let log_unsat = run_pilot(cnf_local_unsat, false, "fl-local cone hops=1 1\n");
    assert!(events(&log_unsat, "error").is_empty(), "{log_unsat}");
    let ev_u = events(&log_unsat, "fl_local");
    assert_eq!(ev_u.len(), 1, "{log_unsat}");
    assert!(ev_u[0].contains(r#""outcome":"UNSAT""#), "{}", ev_u[0]);
    assert!(count(ev_u[0], "cost") > 0, "{}", ev_u[0]);
}

#[test]
fn fl_local_cands_catches_distant_cascade_that_1hop_cone_misses() {
    // Chain: +1 => 2 => 3 => 4 => 5, plus (-2, -5) contradiction 4 hops away from var 1,
    // plus (1, 6) so forcing -1 forces +6.
    let cnf = "\
p cnf 6 7
-1 2 0
-2 3 0
-3 4 0
-4 5 0
-2 -5 0
1 6 0
2 6 0
";
    // 1-hop cone around var 1 only sees clauses touching var 1 (and vars 2, 6): misses -3 4, -4 5, -2 -5.
    let log_cone = run_pilot(cnf, false, "fl-local cone hops=1 1\n");
    let ev_cone = events(&log_cone, "fl_local");
    assert_eq!(ev_cone.len(), 1, "{log_cone}");
    assert_eq!(
        count(ev_cone[0], "units"),
        0,
        "1-hop cone should not see 4-hop cascade: {}",
        ev_cone[0]
    );

    // Candidate-scoped with hops=0 probes ONLY var 1, but propagates over the full formula and catches -1!
    let log_cands = run_pilot(cnf, false, "fl-local cands hops=0 1\n");
    let ev_cands = events(&log_cands, "fl_local");
    assert_eq!(ev_cands.len(), 1, "{log_cands}");
    assert_eq!(count(ev_cands[0], "cands_probed"), 1, "{}", ev_cands[0]);
    assert!(
        count(ev_cands[0], "units") >= 1,
        "cands hops=0 should catch global cascade from var 1: {}",
        ev_cands[0]
    );
}

#[test]
fn fl_local_selector_accounting_while_integration_and_comma_ladder_pass() {
    // 10-var formula with binary implications so @top-bal-var and @top-big-var resolve.
    let cnf = "\
p cnf 10 12
-1 2 0
-1 3 0
-2 -3 0
1 4 0
-4 5 0
5 6 0
-5 7 0
-6 -7 0
6 8 9 0
7 9 10 0
-8 9 10 0
8 -9 10 0
";
    let cmds = "\
eval-seq fl-local cone hops=1 limit=8 @top-big-var ; solve-leaf
eval-seq repeat 3 do if m2 > 0 and has @top-big-var then fl-local cands hops=1 limit=8 @top-big-var ; solve-leaf
eval-seq pass fl1,dl ; solve-leaf
";
    let log = run_pilot(cnf, true, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let es = events(&log, "eval_seq");
    assert_eq!(es.len(), 3, "{log}");

    for (idx, row) in es.iter().enumerate() {
        assert!(row.contains(r#""verdict":"SAT""#), "row {idx}: {row}");
        let move_tk = count(row, "move_cost");
        let sel_tk = count(row, "selector_cost");
        let down_tk = count(row, "downstream_cost");
        let cache_tk = count(row, "solver_cost");
        let total_tk = count(row, "total_cost");
        assert!(move_tk > 0, "row {idx} must bill move_cost > 0: {row}");
        if idx < 2 {
            assert!(
                sel_tk > 0,
                "row {idx} used @top-big-var so selector_cost must be > 0: {row}"
            );
        }
        assert_eq!(
            cache_tk,
            move_tk + down_tk,
            "fuel-v1 solver_cost conservation violated on row {idx}: {row}"
        );
        assert_eq!(
            total_tk,
            cache_tk + sel_tk,
            "fuel-v1 total_cost conservation violated on row {idx}: {row}"
        );
    }
}

#[test]
fn fl_local_argument_validation_and_reserved_name() {
    let cnf = "p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n";
    let cmds = "\
fl-local
fl-local cands cone 1
fl-local hops=5 1
fl-local limit=0 1
fl-local limit=65 1
fl-local 0
fl-local 99
fl-local bogus 1
macro fl-local = pass t0
";
    let log = run_pilot(cnf, true, cmds);
    let errs = events(&log, "error");
    assert_eq!(
        errs.len(),
        9,
        "expected 9 validation errors, got {}: {log}",
        errs.len()
    );
}

fn implication_cycle() -> String {
    let mut cnf = String::from("p cnf 16 16\n");
    for i in 1..=16 {
        cnf.push_str(&format!("-{i} {} 0\n", i % 16 + 1));
    }
    cnf
}

#[test]
fn local_sat_capture_respects_empty_clauses_and_units() {
    let cycle = implication_cycle().replace("16 16\n", "16 17\n");
    let unsat = format!("{cycle}0\n");
    for mode in ["cands", "cone"] {
        let step = format!("fl-local {mode} 1");
        let log = run_pilot(
            &unsat,
            true,
            &format!("{step}\nundo\nseq {step}\nundo\neval-seq {step}\n"),
        );
        assert!(events(&log, "error").is_empty(), "{log}");
        for event in ["fl_local", "seq", "eval_seq"] {
            assert!(events(&log, event)[0].contains("\"UNSAT\""), "{log}");
        }
    }
    // The first positive trail satisfies the whole ordinary clause slab,
    // but the separate unit requires every variable in the cycle to be false.
    let log = run_pilot(
        &format!("{cycle}-2 0\n"),
        true,
        "eval-seq --model fl-local cands 1 ; solve-leaf\nverify-model\n",
    );
    assert!(
        log.contains(r#""model":[-1, -2,"#) && log.contains("verified"),
        "{log}"
    );
}

#[test]
fn selected_candidates_are_distinct_from_probes_and_polarities() {
    for mode in ["cands", "cone"] {
        let log = run_pilot(
            &implication_cycle(),
            true,
            // Two opposite seeds cover the full cycle at radius four.
            &format!(
                "fl-local {mode} hops=4 limit=3 1 9\nundo\nfl-local {mode} hops=4 limit=1 1 9\n"
            ),
        );
        let rows = events(&log, "fl_local");
        assert_eq!(count(rows[0], "cands_selected"), 3);
        assert_eq!(count(rows[1], "cands_selected"), 1);
        assert_eq!(count(rows[0], "cands_probed"), 1);
        assert_eq!(count(rows[0], "polarities_probed"), 1);
        assert_eq!(count(rows[1], "cands_probed"), 1);
        assert_eq!(count(rows[1], "polarities_probed"), 1);
        // Extra candidate selections add coarse fuel ticks while probing stops identically.
        assert!(count(rows[0], "cost") > count(rows[1], "cost"));
    }
    let log = run_pilot(
        "p cnf 3 2\n1 2 0\n-1 3 0\n",
        true,
        "fl-local cands hops=0 1\n",
    );
    let row = events(&log, "fl_local")[0];
    assert_eq!(count(row, "cands_probed"), 1);
    assert_eq!(count(row, "polarities_probed"), 2);
}

#[test]
fn transient_case_split_edges_do_not_claim_materialization() {
    let input = "p cnf 5 4\n1 2 3 0\n-1 4 0\n-2 4 0\n-3 5 0\n";
    for mode in ["cands", "cone"] {
        let log = run_pilot(
            input,
            true,
            &format!("fl-local {mode} limit=2 1 2 3\nstatus\n"),
        );
        let row = events(&log, "fl_local")[0];
        assert_eq!(count(row, "transient_bins"), 1, "{log}");
        for field in ["published_bins", "materialized_bins", "bins", "dm"] {
            assert_eq!(count(row, field), 0, "{row}");
        }
        let states = events(&log, "status");
        let hash = |row: &str| {
            row.split_once(r#""hash":""#)
                .unwrap()
                .1
                .split('"')
                .next()
                .unwrap()
                .to_owned()
        };
        assert_eq!(hash(states[0]), hash(states.last().unwrap()));
    }
}

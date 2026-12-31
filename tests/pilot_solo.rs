//! Tests for `--pilot-solo` partial strategy mode and zero implicit RFS fallbacks.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

fn parse(text: &str) -> Formula {
    Formula::parse_dimacs(text).unwrap()
}

fn run_solo(f: Formula, script: &str) -> String {
    let mut buf = Vec::new();
    run_pilot_io(
        f,
        PilotConfig {
            json_mode: true,
            solo: true,
            ..Default::default()
        },
        Cursor::new(script.as_bytes()),
        &mut buf,
    );
    String::from_utf8(buf).unwrap()
}

#[test]
fn solo_rejects_explicit_solve_and_autopilot() {
    let f = parse("p cnf 3 1\n1 2 3 0\n");
    let log = run_solo(f, "eval-seq solve\nauto\nautopilot\n");
    assert!(
        log.contains("solve (autopilot) is disabled in solo mode"),
        "expected solve rejection: {log}"
    );
    assert!(
        log.contains("autopilot/auto is disabled in solo mode"),
        "expected auto rejection: {log}"
    );
    assert!(!log.contains("\"event\":\"autopilot\""));
}

#[test]
fn solo_partial_root_sequence_reports_incomplete_and_residual() {
    let f = parse("p cnf 4 3\n1 2 3 0\n-1 2 4 0\n-2 -3 -4 0\n");
    let log = run_solo(f, "eval-seq pass t0\n");
    let line = log
        .lines()
        .find(|l| l.contains("\"event\":\"eval_seq\""))
        .expect("missing eval_seq event");
    assert!(line.contains("\"verdict\":\"INCOMPLETE\""), "{line}");
    assert!(line.contains("\"logical_verdict\":\"UNKNOWN\""), "{line}");
    assert!(line.contains("\"complete\":false"), "{line}");
    assert!(line.contains("\"stop_reason\":\"no_finish\""), "{line}");
    assert!(line.contains("\"open_branches\":1"), "{line}");
    assert!(line.contains("\"residual\":{"), "{line}");
}

#[test]
fn solo_recursive_macro_without_leaf_never_calls_rfs() {
    let f = parse("p cnf 5 4\n1 2 3 0\n-1 2 4 0\n-2 -3 5 0\n-4 -5 1 0\n");
    let script = "macro step = pass t0\nmacro root = split 1 recurse step\neval-seq root\n";
    let log = run_solo(f, script);
    let line = log
        .lines()
        .find(|l| l.contains("\"event\":\"eval_seq\""))
        .expect("missing eval_seq event");
    assert!(line.contains("\"verdict\":\"INCOMPLETE\""), "{line}");
    assert!(line.contains("\"logical_verdict\":\"UNKNOWN\""), "{line}");
    assert!(line.contains("\"native_calls\":0"), "{line}");
    assert!(line.contains("\"stop_reason\":\"no_finish\""), "{line}");
    assert!(line.contains("\"residual\":{"), "{line}");
}

#[test]
fn solo_non_recursive_eval_var_stops_at_boundary() {
    let f = parse("p cnf 4 3\n1 2 3 0\n-1 2 4 0\n-2 -3 -4 0\n");
    let log = run_solo(f, "eval-seq eval-var 1\n");
    let line = log
        .lines()
        .find(|l| l.contains("\"event\":\"eval_seq\""))
        .expect("missing eval_seq event");
    assert!(line.contains("\"verdict\":\"INCOMPLETE\""), "{line}");
    assert!(line.contains("\"logical_verdict\":\"UNKNOWN\""), "{line}");
    assert!(
        line.contains("\"stop_reason\":\"eval_var_boundary\""),
        "{line}"
    );
    assert!(line.contains("\"residual\":{"), "{line}");
}

#[test]
fn solo_cutoff_limit_reports_cutoff_unknown_and_residual() {
    let f = parse("p cnf 4 3\n1 2 3 0\n-1 2 4 0\n-2 -3 -4 0\n");
    let log = run_solo(f, "cutoff 0\neval-seq pass t0\n");
    let line = log
        .lines()
        .find(|l| l.contains("\"event\":\"eval_seq\""))
        .expect("missing eval_seq event");
    assert!(line.contains("\"verdict\":\"CUTOFF\""), "{line}");
    assert!(line.contains("\"logical_verdict\":\"UNKNOWN\""), "{line}");
    assert!(line.contains("\"complete\":false"), "{line}");
    assert!(line.contains("\"stop_reason\":\"cutoff\""), "{line}");
    assert!(line.contains("\"residual\":{"), "{line}");
}

#[test]
fn solo_complete_recursive_macro_with_solve_leaf_returns_sat_and_unsat() {
    let sat_f = parse("p cnf 4 3\n1 2 3 0\n-1 2 4 0\n-2 -3 -4 0\n");
    let script =
        "macro leaf = pass t0 ; solve-leaf\nmacro go = split 1 recurse leaf\neval-seq go\n";
    let sat_log = run_solo(sat_f, script);
    let sat_line = sat_log
        .lines()
        .find(|l| l.contains("\"event\":\"eval_seq\""))
        .expect("missing sat eval_seq");
    assert!(sat_line.contains("\"verdict\":\"SAT\""), "{sat_line}");
    assert!(
        sat_line.contains("\"logical_verdict\":\"SAT\""),
        "{sat_line}"
    );
    assert!(sat_line.contains("\"complete\":true"), "{sat_line}");
    assert!(sat_line.contains("\"native_calls\":0"), "{sat_line}");

    let unsat_f = parse("p cnf 3 8\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n-1 2 3 0\n-1 2 -3 0\n-1 -2 3 0\n-1 -2 -3 0\n");
    let unsat_log = run_solo(unsat_f, script);
    let unsat_line = unsat_log
        .lines()
        .find(|l| l.contains("\"event\":\"eval_seq\""))
        .expect("missing unsat eval_seq");
    assert!(unsat_line.contains("\"verdict\":\"UNSAT\""), "{unsat_line}");
    assert!(
        unsat_line.contains("\"logical_verdict\":\"UNSAT\""),
        "{unsat_line}"
    );
    assert!(unsat_line.contains("\"complete\":true"), "{unsat_line}");
    assert!(unsat_line.contains("\"native_calls\":0"), "{unsat_line}");
}

#[test]
fn solo_repl_toggle_switches_mode() {
    let f = parse("p cnf 3 1\n1 2 3 0\n");
    let log = run_solo(f, "solo\nsolo off\nsolo\nsolo on\nauto\n");
    let toggles: Vec<&str> = log
        .lines()
        .filter(|l| l.contains("\"event\":\"solo\""))
        .collect();
    assert_eq!(toggles.len(), 4);
    assert!(toggles[0].contains("\"solo\":true"));
    assert!(toggles[1].contains("\"solo\":false"));
    assert!(toggles[2].contains("\"solo\":false"));
    assert!(toggles[3].contains("\"solo\":true"));
    assert!(log.contains("autopilot/auto is disabled in solo mode"));
}

#[test]
fn solo_blocks_native_scoring_and_restores_it_on_exit() {
    let log = run_solo(
        parse("p cnf 3 1\n1 2 3 0\n"),
        "eval-pass t0\nsweep 1\nsweep-ops 1\nexplain auto\neval-eq 1 2\nsolo off\neval-pass t0\n",
    );
    assert_eq!(
        log.matches("Native scoring is disabled").count(),
        5,
        "{log}"
    );
    assert_eq!(log.matches(r#""event":"eval_pass""#).count(), 1);
    assert_eq!(log.matches(r#""event":"ready""#).count(), 8);
}

#[test]
fn both_solo_var_forms_charge_the_satisfied_child_and_stop() {
    let log = run_solo(
        parse("p cnf 3 1\n1 2 3 0\n"),
        "eval-var 1\neval-seq eval-var 1\neval-all on\neval-var 1\n",
    );
    let rows: Vec<_> = log
        .lines()
        .filter(|l| l.contains(r#""event":"eval_var""#) || l.contains(r#""event":"eval_seq""#))
        .collect();
    assert_eq!(rows.len(), 3, "{log}");
    let cost = |row: &str| {
        row.split_once(r#""solver_cost":"#)
            .unwrap()
            .1
            .split(',')
            .next()
            .unwrap()
            .parse::<u64>()
            .unwrap()
    };
    for row in &rows {
        assert!(row.contains(r#""logical_verdict":"SAT""#), "{row}");
        assert!(row.contains(r#""native_calls":0"#));
        assert!(row.contains(r#""downstream_cost":0"#));
    }
    assert!(cost(rows[0]) > 0);
    assert_eq!(cost(rows[0]), cost(rows[1]));
    assert!(cost(rows[2]) > cost(rows[1]));
    assert!(rows[0].contains(r#""complete":true"#));
    assert!(rows[2].contains(r#""open_branches":1"#));
    assert!(rows[2].contains(r#""residual":{"vars":2"#));
}

#[test]
fn solo_incomplete_child_does_not_contaminate_refuted_sibling() {
    let log = run_solo(
        parse("p cnf 4 2\n1 0\n-1 2 3 4 0\n"),
        "macro p = pass t0\neval-seq split 1 recurse p\neval-seq split -1 recurse p\n",
    );
    for field in [
        r#""label":"[+1]","verdict":"INCOMPLETE""#,
        r#""label":"[-1]","verdict":"UNSAT""#,
        r#""logical_verdict":"UNKNOWN""#,
        r#""open_branches":1"#,
    ] {
        assert_eq!(log.matches(field).count(), 2, "{log}");
    }
}

#[test]
fn solo_limits_stop_before_the_next_restriction() {
    let log = run_solo(
        parse("p cnf 4 2\n1 2 3 0\n-1 2 4 0\n"),
        "cutoff 1\neval-seq eval-var 1\n",
    );
    assert!(log.contains(r#""verdict":"CUTOFF""#), "{log}");
    assert!(log.contains(r#""stop_reason":"cutoff""#));
    assert!(log.contains(r#""open_branches":1"#));
    assert!(log.contains(r#""accounting_version":"fuel-v1""#));
}

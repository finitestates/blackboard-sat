//! Full policy search through the same JSON protocol used by the collection runner.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

// x1=true satisfies all clauses. The negative child forbids all four pairs.
const FORCED: &str = "p cnf 3 4\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n";
const POLICY: &str = "macro p = if depth >= 2 then solve-leaf else split @top-var recurse p\n";

fn run(cnf: &str, commands: &str) -> String {
    let mut log = Vec::new();
    run_pilot_io(
        Formula::parse_dimacs(cnf).unwrap(),
        PilotConfig {
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(commands),
        &mut log,
    );
    let out = String::from_utf8(log).unwrap();
    assert_eq!(
        out.matches("\"event\":\"ready\"").count(),
        commands.lines().count() + 1
    );
    out
}

fn scores(out: &str) -> Vec<&str> {
    out.lines()
        .filter(|l| l.contains("\"event\":\"eval_seq\""))
        .collect()
}

fn count(row: &str, field: &str) -> u64 {
    row.split_once(&format!("\"{field}\":"))
        .unwrap()
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn policy_restarts_at_children_and_keeps_sibling_verdicts_separate() {
    let log = run(FORCED, &format!("{POLICY}expand-seq p\neval-seq p\neval-all on\neval-seq p\neval-seq split -1 recurse p\nstatus\n"));
    let rows = scores(&log);
    assert_eq!(rows.len(), 3, "{log}");
    assert_eq!(count(rows[0], "policy_nodes"), 1);
    assert_eq!(rows[0].matches("\"label\"").count(), 1);
    for row in &rows[1..] {
        assert!(row.contains(r#""label":"[+1]","verdict":"SAT""#));
        assert!(row.contains(r#""label":"[-1]","verdict":"UNSAT""#));
        assert_eq!(count(row, "max_policy_depth"), 2);
        assert_eq!(count(row, "policy_splits"), 2);
        assert_eq!(count(row, "leaf_calls"), 2);
        assert_eq!(count(row, "native_calls"), 0);
        assert_eq!(
            count(row, "solver_cost"),
            count(row, "move_cost") + count(row, "downstream_cost")
        );
    }
    assert_eq!(count(rows[1], "solver_cost"), count(rows[2], "solver_cost"));
    let states: Vec<_> = log.lines().filter(|l| l.contains("\"hash\"")).collect();
    assert_eq!(states.len(), 2);
    assert_eq!(states[0], states[1]);
    assert!(log.contains(r#""event":"expand_seq","expanded":["split 1 recurse p"]"#));
}

#[test]
fn one_budget_preserves_earlier_sat_during_exhaustive_search() {
    let initial = run(FORCED, &format!("{POLICY}eval-seq p\n"));
    let limit = count(scores(&initial)[0], "total_cost");
    let log = run(
        FORCED,
        &format!("{POLICY}eval-all on\ncutoff {limit}\neval-seq p\ncutoff 0\neval-seq p\n"),
    );
    let rows = scores(&log);
    assert!(rows[0].contains(r#""verdict":"CUTOFF""#));
    assert!(rows[0].contains(r#""complete":false,"logical_verdict":"SAT""#));
    assert!(count(rows[0], "total_cost") >= limit);
    assert_eq!(count(rows[1], "solver_cost"), 0);
    assert_eq!(count(rows[1], "selector_ns"), 0);
}

#[test]
fn exhaustive_unsat_by_decisions_alone() {
    let cnf = format!(
        "p cnf 3 8\n{}",
        (0..8)
            .map(|mask| {
                let v = |i: i32| if mask & (1 << (i - 1)) == 0 { i } else { -i };
                format!("{} {} {} 0\n", v(1), v(2), v(3))
            })
            .collect::<String>()
    );
    let log = run(
        &cnf,
        "macro all = split @top-var recurse all\neval-seq all\n",
    );
    let row = scores(&log)[0];
    assert!(row.contains(r#""complete":true,"logical_verdict":"UNSAT""#));
    assert_eq!(count(row, "policy_splits"), 7);
    assert_eq!(count(row, "max_policy_depth"), 3);
    assert_eq!(count(row, "native_calls"), 0);
    assert_eq!(count(row, "leaf_calls"), 0);
}

#[test]
fn native_exit_uses_current_child_and_unknown_or_unsafe_policies_fail() {
    let log = run(FORCED, "macro fallback = solve\neval-seq split -1 recurse fallback\neval-seq split 1 recurse missing\nmacro unsafe = assume @top-var\neval-seq split -1 recurse unsafe\nseq split 1 recurse fallback\neval-seq solve-leaf ; pass t0\n");
    assert_eq!(scores(&log).len(), 2, "{log}");
    assert_eq!(count(scores(&log)[0], "native_calls"), 1);
    assert!(log.contains("Unknown recursive policy"));
    assert!(log.contains("non-preserving move"));
    assert_eq!(log.matches("\"event\":\"error\"").count(), 3);
}

#[test]
fn leaf_cap_and_search_depth_guard_are_errors() {
    let wide = |n| {
        format!(
            "p cnf {n} 1\n{} 0\n",
            (1..=n).map(|i| i.to_string()).collect::<Vec<_>>().join(" ")
        )
    };
    let log = run(&wide(23), "eval-seq solve-leaf\n");
    assert!(log.contains("at most 22 active variables"));
    let log = run(
        &wide(257),
        "macro p = split @top-var recurse p\neval-all on\neval-seq p\n",
    );
    assert!(log.contains("256 decision levels"), "{log}");
    assert!(scores(&log).is_empty());
}

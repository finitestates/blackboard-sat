//! Interactive Pilot rewrite errors, verdicts, cutoffs and profile changes.
use blackboard_sat::{
    lit::{lit_from_dimacs as lit, Formula},
    pilot::{run_pilot_io, PilotConfig},
    pilot_ops::{add_lemma_clause, check_clause_rup, delete_clause, RupStatus},
    reduce::{effective_binary_count, fl_passes_fss_gate_with_metric, FlFssMetric},
    rfs::{define_and, define_or},
};
use std::io::Cursor;

const TINY: &str = "p cnf 3 1\n1 2 3 0\n";
const T0_ONLY: &str = "p cnf 3 4\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n";

fn formula(s: &str) -> Formula {
    Formula::parse_dimacs(s).unwrap()
}

fn run(f: &str, commands: &str, json: bool) -> String {
    let mut log = Vec::new();
    run_pilot_io(
        formula(f),
        PilotConfig {
            json_mode: json,
            ..Default::default()
        },
        Cursor::new(commands.as_bytes()),
        &mut log,
    );
    String::from_utf8(log).unwrap()
}

#[test]
fn missing_or_invalid_rewrites_are_errors_without_a_verdict() {
    let log = run(TINY, "explain bva 1 2\nexplain def-ite 1 1 2\nexplain def-or 1 -1\nexplain def-or1 2 2\nexplain def-and 3 -3\nauto\n", true);
    assert_eq!(log.matches("\"event\":\"error\"").count(), 5, "{log}");
    assert!(!log.contains("UNSAT") && !log.contains("saved_percent"));
    assert!(log.contains("\"verdict\":\"SAT\""));
}

#[test]
fn real_immediate_contradiction_is_still_unsat() {
    let f = "p cnf 3 4\n-1 2 0\n1 3 0\n-1 -2 0\n1 -3 0\n";
    let log = run(f, "explain def-ite 1 2 3\n", true);
    assert!(
        log.contains("\"move_verdict\":\"UNSAT\"") && log.contains("imm:unsat"),
        "{log}"
    );
}

#[test]
fn cutoff_cannot_win_an_explanation() {
    for limit in ["0.01x", "0", "1"] {
        let cmd = format!("auto\ncutoff {limit}\nexplain var 1\n");
        let log = run(TINY, &cmd, true);
        for field in [
            "CUTOFF",
            "\"comparable\":false",
            "\"saved_percent\":null",
            "\"delta_cost\":null",
        ] {
            assert!(log.contains(field), "{log}");
        }
        assert!(!run(TINY, &cmd, false).contains("% saved"));
    }
    let log = run(TINY, "explain var 1\n", true);
    assert!(log.contains("\"comparable\":true") && !log.contains("\"saved_percent\":null"));
}

#[test]
fn switching_profiles_invalidates_the_budget_and_sweep() {
    let log = run(
        TINY,
        "sweep 1\ncutoff 1.2x\nprofile in-tree\ncutoff\nexplain 1\nauto\ncutoff\n",
        true,
    );
    let rows: Vec<_> = log
        .lines()
        .filter(|l| l.contains("\"event\":\"cutoff\""))
        .collect();
    assert_eq!(rows.len(), 3);
    assert!(!rows[0].contains("\"effective_cost\":null"));
    assert!(
        rows[1].contains("\"baseline_cost\":null") && rows[1].contains("\"effective_cost\":null")
    );
    assert!(!rows[2].contains("\"effective_cost\":null"));
    assert_ne!(rows[0], rows[2]);
    assert!(log.contains("No sweep results"));
}

#[test]
fn opposite_unused_or_definitions_do_not_open_the_gate() {
    let mut f = formula(&format!(
        "p cnf 100 2\n1 3 4 0\n2 {} 0\n",
        (5..=100)
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(" ")
    ));
    for (a, b) in [(1, 2), (-1, -2)] {
        let (nf, _, rewritten) = define_or(&f, lit(a), lit(b)).unwrap();
        assert_eq!(rewritten, 0);
        f = nf;
    }
    assert_eq!(effective_binary_count(&f), 0.0);
    assert!(!fl_passes_fss_gate_with_metric(
        &f,
        Some(75.0),
        FlFssMetric::Effective
    ));
}

#[test]
fn unused_definitions_preserve_real_binary_paths_and_normalization() {
    let path = formula("p cnf 5 4\n-1 2 0\n-2 3 0\n-3 4 0\n2 4 5 0\n");
    let before = effective_binary_count(&path);
    assert!(before > 0.0);
    let (a, _, count) = define_and(&path, lit(1), lit(3)).unwrap();
    assert_eq!(count, 0);
    let (b, _, count) = define_and(&a, lit(-1), lit(-3)).unwrap();
    assert_eq!(count, 0);
    assert_eq!(effective_binary_count(&b), before);
}

#[test]
fn t0_evidence_is_not_rup_for_addition_or_deletion() {
    // Negating 1 leaves all four sign combinations on 2 and 3, with no units.
    let f = formula(T0_ONLY);
    assert_eq!(
        check_clause_rup(&f, &[lit(1)]).status,
        RupStatus::T0Verified
    );
    assert!(add_lemma_clause(&f, &[lit(1)], true).is_err());
    let f = formula("p cnf 4 5\n1 4 0\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n");
    assert_eq!(
        delete_clause(&f, 0, false).unwrap().2.status,
        RupStatus::T0Verified
    );
    assert!(delete_clause(&f, 0, true).is_err());
    let log = run(T0_ONLY, "eval-add-clause 1\nadd-clause --rup 1\nexplain add-clause --rup 1\neval-seq add-clause --rup 1\n", true);
    assert!(log.contains("\"proof\":\"T0_VERIFIED\""));
    assert_eq!(log.matches("\"event\":\"error\"").count(), 3, "{log}");
}

#[test]
fn strict_rup_follows_chained_units_and_prices_the_check() {
    let text = "p cnf 4 4\n1 0\n-1 2 0\n-2 3 0\n-3 4 0\n";
    let f = formula(text);
    let (_, proof) = add_lemma_clause(&f, &[lit(4)], true).unwrap();
    assert_eq!(proof.status, RupStatus::Rup);
    assert!(proof.cost > 0);
    let log = run(
        text,
        "eval-add-clause --rup 4\neval-seq add-clause --rup 4\nexplain add-clause --rup 4\n",
        true,
    );
    let cost: Vec<u64> = log
        .lines()
        .filter_map(|l| l.split_once("\"move_cost\":"))
        .map(|(_, rest)| rest.split(',').next().unwrap().parse().unwrap())
        .collect();
    assert_eq!(cost.len(), 3, "{log}");
    assert_eq!(cost[0], cost[1]);
    assert!(cost[0] > proof.cost);
    assert!(log.contains(&format!("\"opening_cost\":{}", cost[0])));
}

#[test]
fn zero_budget_skips_selector_discovery_and_preserves_the_event_shape() {
    let log = run(TINY, "cutoff 0\neval-seq def-or1 @top-er\n", true);
    let row = log
        .lines()
        .find(|l| l.contains("\"event\":\"eval_seq\""))
        .unwrap();
    for field in [
        "\"selector_ns\":0",
        "\"steps\":[]",
        "\"profile\":\"full\"",
        "\"complete\":false",
    ] {
        assert!(row.contains(field), "{row}");
    }
}

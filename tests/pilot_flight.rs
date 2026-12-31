//! v37-c Solo flight regression tests against the public Pilot protocol.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;
const FORCED: &str = "p cnf 3 4\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n";
const POLICY: &str = "macro p = if depth >= 2 then solve-leaf else split @top-var recurse p\n";
fn run(input: &str, commands: &str) -> String {
    let mut buf = vec![];
    run_pilot_io(
        Formula::parse_dimacs(input).unwrap(),
        PilotConfig {
            solo: true,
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
        .unwrap()
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}
#[test]
fn witness_survives_unsat_sibling_and_round_trips() {
    let file = std::env::temp_dir().join(format!("pilot-{}-model.txt", std::process::id()));
    let log=run(FORCED,&format!("{POLICY}eval-all on\neval-seq --model p\nmodel\nverify-model\nsave-model {}\nassume 1\nmodel\n",file.display()));
    assert!(
        events(&log, "eval_seq")[0].contains(r#""model":[1, -2, -3]"#),
        "{log}"
    );
    assert_eq!(events(&log, "model").len(), 1);
    assert_eq!(events(&log, "verify_model").len(), 1);
    assert!(log.contains("No verified model"));
    assert_eq!(std::fs::read_to_string(&file).unwrap(), "v 1 -2 -3 0\n");
    std::fs::remove_file(file).unwrap();
}
#[test]
fn undo_reduction_resolution_and_auxiliary_variables() {
    let log = run(
        FORCED,
        "eval-seq --model resolve 1 ; solve-leaf\neval-seq --model def-or 1 2 ; solve-leaf\n",
    );
    for row in events(&log, "eval_seq") {
        assert!(row.contains(r#""model":[1,"#), "{row}");
        assert_eq!(
            row.split_once(r#""model":["#).unwrap().1.split(',').count(),
            3
        );
    }
    assert_eq!(events(&log, "eval_seq").len(), 2, "{log}");
    let log = run(
        "p cnf 3 2\n1 0\n2 3 0\n",
        "eval-seq --model pass t0 ; solve-leaf\nverify-model\neval-seq assume -1\nmodel\n",
    );
    assert!(
        log.contains(r#""model":[1,"#)
            && log.contains("verified")
            && log.contains("No verified model"),
        "{log}"
    );
}
#[test]
fn resume_matches_uninterrupted_across_cutoffs_and_macro_changes() {
    let baseline = run(FORCED, &format!("{POLICY}eval-all on\neval-seq p\n"));
    let full = events(&baseline, "eval_seq")[0];
    for limit in (0..count(full, "solver_cost")).step_by(7) {
        let log=run(FORCED,&format!("{POLICY}eval-all on\ncutoff {limit}\neval-seq p\ncheckpoint a\nmacro p = solve\neval-all off\nresume a 10000\nmodel\n"));
        let first = events(&log, "eval_seq")[0];
        if !first.contains("CUTOFF") {
            assert_eq!(count(first, "solver_cost"), count(full, "solver_cost"));
            continue;
        }
        let resumed = events(&log, "resume")[0];
        for k in [
            "solver_cost",
            "policy_nodes",
            "policy_splits",
            "selector_cost",
            "leaf_calls",
            "native_calls",
        ] {
            assert_eq!(count(full, k), count(resumed, k), "limit {limit} {k} {log}");
        }
        assert_eq!(
            full.split_once(r#""branches":"#).unwrap().1,
            resumed.split_once(r#""branches":"#).unwrap().1,
            "{log}"
        );
        assert_eq!(events(&log, "model").len(), 1);
    }
}
#[test]
fn checkpoint_requires_matching_frame_and_can_be_continued_again() {
    let log=run(FORCED,&format!("{POLICY}cutoff 1\neval-all on\neval-seq p\ncheckpoint a\nassume 1\nresume a 200\nundo\nresume a 1\ncheckpoint b\nresume b 1000\n"));
    assert!(log.contains("Return to the checkpoint frame"), "{log}");
    let rows = events(&log, "resume");
    assert_eq!(rows.len(), 2, "{log}");
    assert!(
        rows[0].contains("CUTOFF") && rows[1].contains(r#""verdict":"SAT""#),
        "{log}"
    );
}
#[test]
fn selector_cost_includes_validation_and_is_deterministic() {
    let log=run(FORCED,"eval-all on\neval-seq eval-var 1\neval-seq eval-var @top-var\neval-seq eval-var @top-wave-var\neval-seq eval-var @top-wave-var\n");
    let rows = events(&log, "eval_seq");
    let values: Vec<_> = rows.iter().map(|r| count(r, "selector_cost")).collect();
    assert!(values[0] > 0 && values[1] > values[0]);
    assert!(values[1] > 0 && values[2] > values[1] && values[2] == values[3]);
    assert_eq!(count(rows[0], "solver_cost"), count(rows[1], "solver_cost"));
}
#[test]
fn signed_rank_flips_one_literal_and_rejects_pairs() {
    let log=run(FORCED,&format!("{POLICY}expand-seq split -@top-var#2 recurse p\neval-seq split -@top-var recurse p\nexpand-seq eval-var @top-wave\nexpand-seq eval-var -@top-wave\nexpand-seq def-or -@top-er\n"));
    assert!(
        log.contains("split -2 recurse p") && log.contains("Only single-literal"),
        "{log}"
    );
    let row = events(&log, "eval_seq")[0];
    assert!(row.find("[-1]").unwrap() < row.find("[+1]").unwrap());
    let waves: Vec<i32> = events(&log, "expand_seq")
        .iter()
        .skip(1)
        .map(|r| {
            r.split_once("eval-var ")
                .unwrap()
                .1
                .split('"')
                .next()
                .unwrap()
                .parse()
                .unwrap()
        })
        .collect();
    assert_eq!(waves[0], -waves[1]);
}
#[test]
fn depth_profile_tracks_leaf_sizes_conflicts_yield_and_imbalance() {
    let log = run(FORCED, &format!("{POLICY}eval-all on\neval-seq p\n"));
    assert!(
        log.contains(r#""leaf_sizes":{"1":2}"#) && log.contains(r#""sibling_lit_gap_sum":8"#),
        "{log}"
    );
    let log = run(
        "p cnf 2 2\n1 0\n-1 2 0\n",
        "macro p = pass t0\neval-all on\neval-seq split 1 recurse p\n",
    );
    for key in ["immediate_conflicts", "t0_sat", "pass_lits_removed"] {
        assert!(log.contains(&format!(r#""{key}":1"#)), "{log}");
    }
    let log = run("p cnf 2 3\n1 0\n-1 2 0\n-2 0\n", "eval-seq pass t0\n");
    assert!(log.contains(r#""t0_unsat":1"#), "{log}");
}

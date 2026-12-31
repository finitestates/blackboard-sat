//! End-to-end Pilot programs, using the public line protocol.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

const SAMPLE: &str = "p cnf 5 4\n1 2 3 0\n1 2 4 0\n-1 -3 5 0\n-2 -4 -5 0\n";

fn run(commands: &str) -> String {
    let mut output = vec![];
    run_pilot_io(
        Formula::parse_dimacs(SAMPLE).unwrap(),
        PilotConfig {
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(commands),
        &mut output,
    );
    let log = String::from_utf8(output).unwrap();
    assert_eq!(
        log.matches("\"event\":\"ready\"").count(),
        commands.lines().count() + 1
    );
    log
}

fn field<'a>(line: &'a str, key: &str) -> &'a str {
    line.split_once(&format!("\"{key}\":"))
        .unwrap()
        .1
        .split([',', '}'])
        .next()
        .unwrap()
}

#[test]
fn expansion_resolves_again_and_leaves_the_frame_untouched() {
    let log = run("expand-seq assume @top-var ; assume @top-var\nstatus\n");
    let statuses: Vec<_> = log.lines().filter(|s| s.contains("\"hash\"")).collect();
    assert_eq!(statuses.len(), 2);
    assert_eq!(statuses[0], statuses[1]);
    let expansion = log.lines().find(|s| s.contains("expand_seq")).unwrap();
    assert!(
        expansion.contains("\"expanded\":[\"assume 1\",\"assume 5\"]"),
        "{log}"
    );
    assert!(!expansion.contains("nodes"));
}

#[test]
fn repeat_obeys_bound_convergence_and_atomic_undo() {
    let log = run("repeat 2 do def-or1 @top-er\nundo\nexpand-seq repeat 8 do pass t0\nseq repeat -1 do pass t0\nstatus\n");
    assert!(
        log.contains("def-or1:z6") && log.contains("def-or1:z7"),
        "{log}"
    );
    assert!(
        log.contains("\"expanded\":[\"pass t0\",\"pass t0\""),
        "{log}"
    );
    assert!(log.contains("nonnegative"));
    assert!(log.lines().last().unwrap().contains("\"step\":0"));
}

#[test]
fn conditions_use_intermediate_state_and_skip_unselected_errors() {
    let log = run("expand-seq if n == 5 then assume 1 else assume 99 ; if n < 5 then assume 2 else assume 99\nexpand-seq if n > 20 then assume 99 else assume 3\nexpand-seq if bogus > 1 then pass t0\n");
    assert!(
        log.contains("\"expanded\":[\"assume 1\",\"assume 2\"]"),
        "{log}"
    );
    assert!(log.contains("\"expanded\":[\"assume 3\"]"));
    assert_eq!(log.matches("\"event\":\"error\"").count(), 1);
}

#[test]
fn named_composition_is_session_local_and_bounded() {
    let log = run("macro a = pass t0\nmacro b = repeat 3 do a ; eval-var @top-var\nmacros\nexpand-seq b\nmacro recursive = recursive\nseq recursive\n");
    assert!(
        log.contains("\"definitions\":[\"a = pass t0\",\"b = repeat 3 do a ; eval-var @top-var\"]")
    );
    assert!(
        log.contains("\"expanded\":[\"pass t0\",\"pass t0\",\"pass t0\",\"eval-var 1\"]"),
        "{log}"
    );
    assert!(log.contains("recursion"));
    assert!(run("expand-seq a\n").contains("\"event\":\"error\""));
}

#[test]
fn relative_split_matches_direct_scoring_and_respects_budget() {
    let log = run("eval-all on\neval-var @top-var\neval-seq eval-var @top-var\neval-seq eval-var -1 ; pass t0\ncutoff 1\neval-seq pass t0 ; eval-var @top-wave-var\n");
    let rows: Vec<_> = log.lines().filter(|s| s.contains("\"solver_cost\"")).collect();
    assert_eq!(rows.len(), 4, "{log}");
    for key in [
        "verdict",
        "solver_cost",
        "move_cost",
        "downstream_cost",
        "child_profile",
    ] {
        assert_eq!(field(rows[0], key), field(rows[1], key));
    }
    assert_eq!(rows[1].matches("\"label\"").count(), 2);
    assert!(rows[3].contains("CUTOFF") && rows[3].contains("\"selector_ns\":0"));
}

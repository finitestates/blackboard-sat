//! Pilot v37-g Solo regression tests.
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
const EO: &str = "p cnf 5 6\n1 2 3 0\n-1 -2 0\n-2 -3 0\n-1 -3 0\n-1 4 0\n-4 5 0\n";
const POLICY: &str =
    "macro p = if has @smallest-eo then choicesplit @smallest-eo recurse p else solve-leaf\n";
fn solo(cnf: &str, commands: &str) -> String {
    let log = run_pilot(cnf, true, commands);
    assert!(events(&log, "error").is_empty(), "{log}");
    log
}
#[test]
fn portfolio_restarts_accounts_and_stops() {
    let log=solo(EO,&format!("{POLICY}macro f(R) = split @top-var#R recurse p\nportfolio f(1):1 p:50000 f(2):500\nverify-model\n"));
    let r = events(&log, "portfolio")[0];
    assert_eq!(r.matches("\"call\":").count(), 2);
    assert!(r.contains("\"verdict\":\"CUTOFF\""));
    assert!(!r.contains("f(2)"));
    assert_eq!(count(r, "native_calls"), 0);
    let attempts: Vec<_> = r.split("\"call\":").skip(1).collect();
    for k in ["cache_ticks", "selector_ticks", "total_ticks"] {
        assert_eq!(
            count(r, k),
            attempts.iter().map(|s| count(s, k)).sum::<u64>()
        );
    }
    let base = solo(EO, &format!("{POLICY}eval-seq p\n"));
    assert_eq!(
        count(attempts[1], "total_ticks"),
        count(events(&base, "eval_seq")[0], "total_ticks")
    );
}
#[test]
fn portfolio_respects_session_limits_and_rejects_assumptions() {
    let log = solo(
        EO,
        &format!("{POLICY}cutoff-total 1\nportfolio p:5000 p:5000\n"),
    );
    let row = events(&log, "portfolio")[0];
    assert_eq!(row.matches("\"call\":").count(), 1);
    assert_eq!(count(row, "budget"), 1);
    let bad = run_pilot(
        EO,
        true,
        "macro x = assume 1 ; solve-leaf\nportfolio x:5000\nportfolio x:0\n",
    );
    assert_eq!(events(&bad, "error").len(), 2);
}
#[test]
fn portfolio_stops_on_unsat() {
    let log = solo(
        "p cnf 1 2\n1 0\n-1 0\n",
        "macro a = pass t0\nportfolio a:50000 a:50000\n",
    );
    let r = events(&log, "portfolio")[0];
    assert!(r.contains("\"verdict\":\"UNSAT\""));
    assert_eq!(r.matches("\"call\":").count(), 1);
}
#[test]
fn probe_metrics_drive_policy_and_accumulate() {
    let log=solo(EO,"eval-seq fl-local cands hops=0 limit=1 1 ; fl-local cands hops=0 limit=1 1 ; if probe_candidates == 1 and probe_polarities == 2 and probe_ticks > 0 and probe_lits_removed == 0 then solve-leaf\n");
    let r = events(&log, "eval_seq")[0];
    assert_eq!(count(r, "leaf_calls"), 1);
    for part in [
        r.split_once("\"by_depth\":").unwrap().1,
        r.split_once("\"policy_profile\":").unwrap().1,
    ] {
        assert_eq!(count(part, "probe_candidates"), 2);
        assert_eq!(count(part, "probe_polarities"), 4);
    }
}
#[test]
fn failed_literal_yield_is_observable() {
    let cnf = "p cnf 8 6\n-1 2 0\n-1 3 0\n-2 -3 0\n1 4 0\n-4 5 0\n6 7 8 0\n";
    let log = solo(cnf, "expand-seq fl-local cone hops=1 limit=1 1\n");
    let r = events(&log, "expand_seq")[0];
    assert!(
        count(r, "probe_conflicts") > 0 && count(r, "probe_forced") > 0,
        "{r}"
    );
    assert!(count(r, "probe_lits_removed") > 0);
}
#[test]
fn measurements_match_live_cone_and_cut() {
    let log=solo(EO,"fl-local cone hops=0 limit=1 1\nundo\nexpand-seq measure-cone hops=0 1 ; measure-cut 4 ; if cone_fraction < 0.7 and cut_components == 2 and cut_largest_component == 3 then solve-leaf\n");
    let r = events(&log, "expand_seq")[0];
    for k in ["cone_vars", "cone_clauses"] {
        assert_eq!(count(r, k), count(events(&log, "fl_local")[0], k));
    }
    assert!(r.contains("solve-leaf"), "{r}");
    assert!(count(r, "selector_ticks") > 0);
    assert_eq!(count(r, "move_ticks"), 0);
}
#[test]
fn signed_choice_visits_every_alternative_and_lifts_model() {
    let signed = EO
        .replace("1 2 3 0", "1 -2 3 0")
        .replace("-1 -2 0", "-1 2 0")
        .replace("-2 -3 0", "2 -3 0");
    let log = solo(
        &signed,
        &format!("{POLICY}eval-all on\neval-seq --model p\nverify-model\n"),
    );
    let row = events(&log, "eval_seq")[0];
    assert!(row.contains("choicesplit 1 -2 3 recurse p"), "{row}");
    assert_eq!(count(row, "policy_nodes"), 4);
    assert_eq!(count(row, "native_calls"), 0);
}
#[test]
fn no_choice_without_clique_or_cover() {
    let partial = EO.replace("-1 -3 0\n", "").replace("5 6", "5 5");
    let log=run_pilot(&partial,true,&format!("{POLICY}expand-seq if not has @smallest-eo and not has @top-amo-var then solve-leaf\neval-seq choicesplit 1 2 3 recurse p\neval-seq choicesplit @top-var recurse p\n"));
    assert!(events(&log, "expand_seq")[0].contains("solve-leaf"));
    assert_eq!(events(&log, "error").len(), 2);
}
#[test]
fn ranked_groups_and_pressure_tiebreak() {
    let f="p cnf 7 9\n1 2 3 0\n-1 -2 0\n-2 -3 0\n-1 -3 0\n4 5 6 0\n-4 -5 0\n-4 -6 0\n-5 -6 0\n4 7 0\n";
    let log=solo(f,&format!("{POLICY}expand-seq if has @top-eo-var#6 and has @top-amo-var#6 then choicesplit @tightest-eo recurse p\nexpand-seq choicesplit @smallest-eo#2 recurse p\n"));
    for r in events(&log, "expand_seq") {
        assert!(r.contains("choicesplit 4 5 6 recurse p"), "{r}");
    }
}
#[test]
fn profile_tracks_misses_cache_hits_and_overshoot() {
    let log = solo(
        EO,
        &format!("{POLICY}eval-seq p\ncutoff-total 1\neval-seq p\n"),
    );
    let rows = events(&log, "eval_seq");
    let p = rows[0].split_once("\"policy_profile\":").unwrap().1;
    assert_eq!(count(p, "cache_hits"), 1);
    assert_eq!(count(p, "no_candidate"), 1);
    assert!(p.contains("\"macro_calls\":{\"p\":2}"));
    assert_eq!(
        count(p.split_once("\"macro:p\":").unwrap().1, "ticks"),
        count(rows[0], "total_ticks")
    );
    assert_eq!(
        count(rows[1], "overshoot_ticks"),
        count(rows[1], "total_ticks") - 1
    );
    assert!(rows[1].contains("\"last_operation\":\"@smallest-eo#1\""));
}
#[test]
fn restore_choice_frontier_preserves_profile() {
    let path = std::env::temp_dir().join(format!("choices-{}.pilotcp", std::process::id()));
    let file = path.display();
    let log=solo(EO,&format!("{POLICY}eval-all on\neval-seq p\ncutoff 1\neval-seq p\ncheckpoint a\nsave-checkpoint a {file}\n"));
    let resumed = solo(
        EO,
        &format!("load-checkpoint x {file}\nresume x 1000000\nverify-model\n"),
    );
    std::fs::remove_file(path).unwrap();
    let a = events(&log, "eval_seq")[0];
    let b = events(&resumed, "resume")[0];
    for key in [
        "total_ticks",
        "policy_nodes",
        "selector_ticks",
        "leaf_calls",
    ] {
        assert_eq!(count(a, key), count(b, key));
    }
    assert_eq!(
        a.split_once("\"policy_profile\":").unwrap().1,
        b.split_once("\"policy_profile\":").unwrap().1
    );
}

#[test]
fn choice_covers_exactly_the_allowed_signed_assignments() {
    // Exhaust all eight sign patterns and every possible subset of excluded options.
    for signs in 0..8 {
        let [a, b, c] = [0, 1, 2].map(|i| {
            if signs & (1 << i) == 0 {
                i + 1
            } else {
                -(i + 1)
            }
        });
        for excluded in 0i32..8 {
            let mut cnf = format!(
                "p cnf 3 {}\n{a} {b} {c} 0\n{} {} 0\n{} {} 0\n{} {} 0\n",
                4 + excluded.count_ones(),
                -a,
                -b,
                -a,
                -c,
                -b,
                -c
            );
            for (i, l) in [a, b, c].into_iter().enumerate() {
                if excluded & (1 << i) != 0 {
                    cnf.push_str(&format!("{} 0\n", -l));
                }
            }
            let log = solo(&cnf, &format!("{POLICY}eval-all on\neval-seq --model p\n"));
            let row = events(&log, "eval_seq")[0];
            let verdict = if excluded == 7 { "UNSAT" } else { "SAT" };
            assert!(
                row.contains(&format!(r#""verdict":"{verdict}""#)),
                "{cnf}\n{row}"
            );
            assert_eq!(
                row.matches(r#""verdict":"SAT""#).count(),
                (3 - excluded.count_ones()) as usize + usize::from(excluded != 7),
                "{cnf}\n{row}"
            );
        }
    }
}

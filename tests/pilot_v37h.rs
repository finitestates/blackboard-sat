//! Pilot v37-h Solo regression tests.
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
fn profile(row: &str) -> &str {
    row.split_once("\"policy_profile\":").unwrap().1
}
fn section<'a>(row: &'a str, key: &str) -> &'a str {
    row.split_once(&format!("\"{key}\":{{"))
        .unwrap_or_else(|| panic!("missing {key} in {row}"))
        .1
}
fn reconcile(row: &str) {
    assert_eq!(
        count(row, "total_cost"),
        count(row, "mem_cost") + count(row, "selector_cost")
    );
    let w = section(profile(row), "policy_work");
    let cost = count(w, "lit_r")
        + 2 * count(w, "lit_w")
        + 2 * count(w, "cl_s") + 8 * count(w, "cl_j") + 4 * count(w, "map_p")
        + count(w, "bin_e")
        + 2 * (count(w, "scc_v") + count(w, "scc_e"))
        + count(w, "wops")
        + count(w, "bytes") / 64;
    assert_eq!(cost, count(w, "cost"));
    // These fixtures use only metered v37-h selectors.
    let carry=if row.contains("\"stream-carry\":"){count(section(profile(row),"stream-carry"),"cost")}else{0};
    assert_eq!(cost+carry, count(row, "selector_cost"), "{row}");
}
#[test]
fn cone_reuse_bills_lookup_without_second_scan() {
    let log=solo(EO,"eval-seq measure-cone hops=0 1 ; fl-local cone hops=0 1 ; solve-leaf\neval-seq fl-local cone hops=0 1 ; solve-leaf\neval-seq measure-cone hops=0 1 ; fl-local cone hops=1 1 ; solve-leaf\n");
    let r = events(&log, "eval_seq");
    for row in &r {
        reconcile(row);
    }
    assert_eq!(
        count(section(profile(r[0]), "cone-lookup"), "cache_hits"),
        1
    );
    assert!(count(section(profile(r[0]), "cone-lookup"), "cost") > 0);
    assert!(count(r[0], "mem_cost") < count(r[1], "mem_cost"));
    assert_eq!(
        count(section(profile(r[2]), "cone-lookup"), "cache_hits"),
        0
    );
}
#[test]
fn cut_and_cone_keys_are_scoped_to_formula() {
    let log=solo(EO,"eval-seq measure-cut 4 ; measure-cut 4 ; measure-cut 1 ; measure-cone 1 ; measure-cone 1 ; assume 5 ; measure-cone 1 ; measure-cut 1 ; solve-leaf\n");
    let row = events(&log, "eval_seq")[0];
    for key in ["measure-cut", "measure-cone"] {
        assert_eq!(count(section(profile(row), key), "cache_hits"), 1);
    }
    reconcile(row);
}
#[test]
fn eo_discovery_is_shared_across_ranked_lookups() {
    let log=solo(EO,"eval-seq if has @tightest-eo and not has @smallest-eo#2 and has @top-eo-var then solve-leaf\n");
    let row = events(&log, "eval_seq")[0];
    for k in ["@smallest-eo#2", "@top-eo-var#1"] {
        assert_eq!(count(section(profile(row), k), "cache_hits"), 1);
    }
    assert_eq!(count(section(profile(row), "policy_work"), "cl_s"), 18);
    assert_eq!(count(row, "leaf_calls"), 1);
    reconcile(row);
}
#[test]
fn portfolio_cartesian_ranges_charge_planning_once() {
    let log=solo(EO,"macro q(A,B) = if A + B > 0 then solve-leaf\nportfolio q B=1,3 A=1..3:2 budget=1,50000\nverify-model\n");
    let row = events(&log, "portfolio")[0];
    let pieces = row.split("\"call\":\"").skip(1).collect::<Vec<_>>();
    assert_eq!(
        pieces
            .iter()
            .map(|s| s.split('"').next().unwrap())
            .collect::<Vec<_>>(),
        ["q(1,1)", "q(1,3)", "q(3,1)", "q(3,3)", "q(1,1)"]
    );
    let w = section(row, "planning_work");
    assert!(count(w, "bytes") > 64 && count(w, "wops") > 0);
    assert_eq!(count(w, "cost"), count(w, "bytes") / 64 + count(w, "wops"));
    for key in ["total_cost", "selector_cost"] {
        assert_eq!(
            count(row, key),
            count(w, "cost") + pieces.iter().map(|p| count(p, key)).sum::<u64>()
        );
    }
}
#[test]
fn portfolio_validates_limits_before_launch() {
    let log=run_pilot(EO,true,"macro q(R) = solve-leaf\nportfolio q R=1..3 budget=0\nportfolio q R=1..513 budget=1,2\nportfolio q R=1..2:0 budget=1\nportfolio q X=1 budget=1\ncutoff-selector 1\nportfolio q R=1..4 budget=50000\n");
    assert_eq!(events(&log, "error").len(), 4);
    let r = events(&log, "portfolio")[0];
    assert!(r.contains("\"attempts\":[]") && r.contains("CUTOFF"));
    assert_eq!(
        count(r, "selector_cost"),
        count(section(r, "planning_work"), "cost")
    );
}
#[test]
fn arithmetic_precedence_comparison_and_fractional_division() {
    let log=solo(EO,"eval-seq if (n + 1) * 2 == m * 2 and (n < m or depth != 0) and 7 / 2 == 3.5 and 13 % 4 + 1 * 2 == 3 then solve-leaf\n");
    let row = events(&log, "eval_seq")[0];
    assert_eq!(count(row, "leaf_calls"), 1);
    assert_eq!(count(section(profile(row), "arithmetic"), "calls"), 4);
    reconcile(row);
}
#[test]
fn arithmetic_cost_is_exact_and_short_circuits() {
    let log=solo(EO,"eval-seq if depth + 1 == 1 or 1 / 0 == 1 then solve-leaf\ncutoff-selector 2\neval-seq if depth + 1 == 1 then solve-leaf\n");
    let rows = events(&log, "eval_seq");
    for row in &rows {
        assert_eq!(count(section(profile(row),"arithmetic"), "cost"), 2);
        reconcile(row);
    }
    assert_eq!(count(rows[0], "leaf_calls"), 1);
    assert!(rows[1].contains("CUTOFF"));
    assert_eq!(count(rows[1], "leaf_calls"), 0);
}
#[test]
fn malformed_or_nonfinite_math_never_dispatches() {
    let log=run_pilot(EO,true,"eval-seq if 1 / 0 == 0 then solve-leaf\neval-seq if 1e308 * 10 > 0 then solve-leaf\neval-seq if n > 0 or bogus + 1 == 0 then solve-leaf\neval-seq if (m + ) == n then solve-leaf\n");
    assert_eq!(events(&log, "error").len(), 4);
    assert!(events(&log, "eval_seq").is_empty());
}
#[test]
fn history_evicts_old_samples_and_resets_between_runs() {
    let probe = "fl-local cands hops=0 limit=1 1 ; ";
    // The byte carry can give identical probes different marginal costs.
    let prefix = |n| {
        let log = solo(EO, &format!("eval-seq {}solve-leaf\n", probe.repeat(n)));
        count(profile(events(&log, "eval_seq")[0]), "probe_cost")
    };
    let expected = prefix(34) - prefix(2);
    let log=solo(EO,&format!("eval-seq {}if recent_probe_calls == 32 and recent_probe_cost == {expected} and recent_probe_conflicts + recent_probe_forced + recent_probe_lits_removed == 0 then solve-leaf\neval-seq if recent_probe_calls == 0 then solve-leaf\n",probe.repeat(34)));
    let rows = events(&log, "eval_seq");
    for r in &rows {
        assert_eq!(count(r, "leaf_calls"), 1, "{r}");
        reconcile(r);
    }
    let history = section(profile(rows[0]), "probe-history");
    assert_eq!(count(history, "calls"), 34);
    assert!(count(history, "cost") > 68);
}
#[test]
fn history_and_order_round_trip_across_recursive_checkpoint() {
    let file = std::env::temp_dir().join(format!("v37h-{}.pilotcp", std::process::id()));
    let path = file.display();
    let policy="macro child = if recent_probe_calls == 1 then solve-leaf else invalid\nmacro go = fl-local cands hops=0 limit=1 1 ; choicesplit @smallest-eo order=reverse recurse child\n";
    let base = solo(EO, &format!("{policy}eval-all on\neval-seq go\n"));
    let row = events(&base, "eval_seq")[0];
    reconcile(row);
    let limit = count(row, "move_cost") - count(row, "move_cost") / 4;
    let cut=solo(EO,&format!("{policy}eval-all on\ncutoff {limit}\neval-seq go\ncheckpoint a\nsave-checkpoint a {path}\n"));
    assert!(events(&cut, "eval_seq")[0].contains("CUTOFF"));
    let result = solo(
        EO,
        &format!("load-checkpoint b {path}\nresume b 1000000\nverify-model\n"),
    );
    std::fs::remove_file(file).unwrap();
    let resumed = events(&result, "resume")[0];
    assert_eq!(count(row, "total_cost"), count(resumed, "total_cost"));
    assert_eq!(profile(row), profile(resumed));
    assert_eq!(count(resumed, "leaf_calls"), 3);
}
#[test]
fn signed_value_orders_keep_every_branch_and_charge_memory() {
    let cnf = "p cnf 6 7\n1 -2 3 0\n-1 2 0\n-1 -3 0\n2 -3 0\n2 4 0\n2 5 0\n-1 6 0\n";
    for (order, expected) in [
        ("natural", "1 -2 3"),
        ("reverse", "3 -2 1"),
        ("degree", "-2 1 3"),
        ("least-constraining", "3 1 -2"),
    ] {
        let log=solo(cnf,&format!("macro ender = solve-leaf\neval-all on\neval-seq choicesplit @smallest-eo order={order} recurse ender\nverify-model\n"));
        let row = events(&log, "eval_seq")[0];
        assert!(
            row.contains(&format!("choicesplit {expected} recurse ender")),
            "{row}"
        );
        assert_eq!(count(row, "leaf_calls"), 3);
        if order != "natural" {
            assert!(count(section(profile(row), &format!("order:{order}")), "cost") > 0);
        }
        reconcile(row);
    }
}
#[test]
fn order_validation_cannot_bypass_group_guard() {
    let log=run_pilot(EO,true,&format!("{POLICY}eval-seq choicesplit @top-var order=degree recurse p\neval-seq choicesplit @smallest-eo order=unknown recurse p\neval-seq choicesplit @smallest-eo order=reverse order=degree recurse p\n"));
    assert_eq!(events(&log, "error").len(), 3);
}

#[test]
fn schedule_restarts_clear_history_and_scratch() {
    let log=solo(EO,"macro a(R) = if recent_probe_calls != 0 then invalid ; measure-cone 1 ; fl-local cands hops=0 limit=1 1 ; if R > 1 then solve-leaf\nportfolio a R=1..2 budget=5000\nverify-model\n");
    let row = events(&log, "portfolio")[0];
    let parts = row.split("\"call\":").skip(1).collect::<Vec<_>>();
    assert_eq!(parts.len(), 2);
    assert!(parts[0].contains("INCOMPLETE"));
    for p in parts {
        assert_eq!(count(section(p, "measure-cone"), "cache_hits"), 0);
    }
}

#[test]
fn recent_history_retains_failed_literals_and_measured_work() {
    let cnf = "p cnf 8 6\n-1 2 0\n-1 3 0\n-2 -3 0\n1 4 0\n-4 5 0\n6 7 8 0\n";
    let log=solo(cnf,"eval-seq fl-local cone hops=1 limit=1 1 ; if recent_probe_conflicts > 0 and recent_probe_forced == probe_forced and recent_probe_lits_removed == probe_lits_removed and recent_probe_cost == probe_cost then solve-leaf\n");
    let r = events(&log, "eval_seq")[0];
    assert_eq!(count(r, "leaf_calls"), 1);
    reconcile(r);
}

#[test]
fn child_order_is_charged_before_any_restriction() {
    let log = solo(
        EO,
        &format!("{POLICY}expand-seq choicesplit @smallest-eo order=degree recurse p\n"),
    );
    let r = events(&log, "expand_seq")[0];
    let cost = count(r, "selector_cost");
    let limit=cost-1;
    let log=solo(EO,&format!("{POLICY}cutoff-selector {limit}\neval-seq choicesplit @smallest-eo order=degree recurse p\n"));
    let r = events(&log, "eval_seq")[0];
    assert!(r.contains("CUTOFF"));
    assert_eq!(count(r, "policy_splits"), 0);
    assert_eq!(count(r, "selector_cost"), cost);
    reconcile(r);
}

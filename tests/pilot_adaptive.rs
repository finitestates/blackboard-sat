//! Solo policy, timing and persistence regressions for v37-d.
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
const MIX:&str="macro mix(D,L) = if n <= L then solve-leaf else flip(D,L)\nmacro flip(D,L) = if depth < D then split -@top-var recurse mix(D,L) else split @top-var recurse mix(D,L)\n";

#[test]
fn numeric_bindings_recursive_forwarding_and_cartesian_sweep() {
    let log = run(
        FORCED,
        &format!("{MIX}sweep-param mix L=1,2 D=0..2:2\neval-seq mix(2,1)\n"),
    );
    let rows = events(&log, "sweep_param");
    assert_eq!(rows.len(), 4, "{log}");
    for (r, call) in rows
        .iter()
        .zip(["mix(0,1)", "mix(0,2)", "mix(2,1)", "mix(2,2)"])
    {
        assert!(r.contains(call) && r.contains(r#""verdict":"SAT""#));
        assert_eq!(count(r, "native_calls"), 0);
        assert_eq!(
            count(r, "total_cost"),
            count(r, "mem_cost") + count(r, "selector_cost")
        );
    }
    let r = events(&log, "eval_seq")[0];
    assert!(r.contains("split -1 recurse mix(2,1)"));
    assert_eq!(count(r, "mem_cost"), count(rows[2], "mem_cost"));
    assert_ne!(count(rows[0], "mem_cost"), count(rows[2], "mem_cost"));
}
#[test]
fn malformed_sweeps_do_not_run() {
    let log=run(FORCED,&format!("{MIX}macro bad(X,X) = solve-leaf\nsweep-param mix D=1..3:0 L=2\nsweep-param mix L=1..2000 D=1\nsweep-param mix D=1\neval-seq mix(1)\neval-seq mix(NaN,1)\n"));
    assert_eq!(events(&log, "error").len(), 6, "{log}");
    assert!(events(&log, "sweep_param").is_empty());
}
#[test]
fn independent_selector_and_combined_caps_are_resumable() {
    for (setting, reason) in [("selector", "selector_cutoff"), ("total", "total_cutoff")] {
        let log=run(FORCED,&format!("{POLICY}cutoff-{setting} 1\nexpand-seq p\neval-seq p\nresume-latest 10000\ncutoff-{setting} off\neval-seq p\n"));
        assert!(events(&log, "expand_seq")[0].contains("split 1"));
        let evals = events(&log, "eval_seq");
        assert!(evals[0].contains(reason), "{log}");
        assert_eq!(count(evals[0], "mem_cost"), 0);
        assert!(count(evals[0], "selector_cost") > 0);
        let resumed = events(&log, "resume")[0];
        assert!(resumed.contains(r#""verdict":"SAT""#));
        assert_eq!(
            count(resumed, "total_cost"),
            count(evals[1], "total_cost")
        );
    }
}
#[test]
fn combined_cap_includes_prior_node_work() {
    let base_log = run(FORCED, &format!("{POLICY}eval-all on\neval-seq p\n"));
    let full = events(&base_log, "eval_seq")[0];
    let full_total = count(full, "total_cost");
    let full_sel = count(full, "selector_cost");
    assert!(full_total > full_sel + 1, "{base_log}");
    let cap = (full_sel + full_total) / 2;
    let log = run(
        FORCED,
        &format!("{POLICY}eval-all on\ncutoff-cost {cap}\neval-seq p\nresume-latest 1000\n"),
    );
    let r = events(&log, "eval_seq")[0];
    assert!(
        r.contains("total_cutoff")
            && count(r, "total_cost") >= cap
            && count(r, "selector_cost") < cap,
        "{log}"
    );
    assert!(events(&log, "resume")[0].contains(r#""logical_verdict":"SAT""#));
}
#[test]
fn max_depth_can_exceed_old_guard() {
    let input = format!(
        "p cnf 260 1\n{} 0\n",
        (1..=260)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(" ")
    );
    let log=run(&input,"macro p = if n <= 1 then solve-leaf else split -@top-var recurse p\neval-seq p\nset-max-depth 0\nset-max-depth 1024\neval-seq p\nverify-model\n");
    let rows = events(&log, "eval_seq");
    assert!(rows[0].contains("max_depth"));
    assert_eq!(count(rows[0], "max_policy_depth"), 256);
    assert_eq!(count(rows[1], "max_policy_depth"), 259);
    assert!(rows[1].contains(r#""verdict":"SAT""#));
    assert_eq!(events(&log, "error").len(), 1);
}
#[test]
fn history_uses_previous_outcomes_and_selector_cost() {
    let input = "p cnf 3 2\n-1 0\n2 3 0\n";
    let log=run(input,"macro c = if recent_conflict_rate > 0.9 then solve-leaf else solve\neval-seq split 1 recurse c\nmacro q = if selector_fraction > 0 then solve-leaf else solve\neval-seq split -@top-var recurse q\neval-seq if recent_samples == 0 then solve-leaf else solve\n");
    assert_eq!(events(&log, "eval_seq").len(), 3, "{log}");
    for row in events(&log, "eval_seq") {
        assert_eq!(count(row, "leaf_calls"), 1);
        assert_eq!(count(row, "native_calls"), 0);
    }
}
#[test]
fn cumulative_and_command_timers_use_matching_scopes() {
    let log = run(
        FORCED,
        &format!(
            "{POLICY}eval-all on\ncutoff 1\neval-seq p\nresume-latest 1\nresume-latest 1000\n"
        ),
    );
    let mut wall = 0;
    let mut selector = 0;
    let mut rows = events(&log, "eval_seq");
    rows.extend(events(&log, "resume"));
    assert_eq!(rows.len(), 3, "{log}");
    for row in rows {
        wall += count(row, "command_wall_ns");
        selector += count(row, "command_selector_ns");
        assert_eq!(count(row, "wall_ns"), wall);
        assert_eq!(count(row, "selector_ns"), selector);
        assert!(count(row, "command_selector_ns") <= count(row, "command_wall_ns"));
    }
}
#[test]
fn disk_frontier_preserves_history_branch_and_witness_across_sessions() {
    let path = std::env::temp_dir().join(format!("pilot-v37d-{}.cp", std::process::id()));
    let file = path.display();
    let initial = run(FORCED, &format!("{MIX}eval-all on\neval-seq mix(0,1)\n"));
    let expected = events(&initial, "eval_seq")[0];
    for cost in [0, 1, 50, 110, 140] {
        let first=run(FORCED,&format!("{MIX}eval-all on\ncutoff {cost}\neval-seq mix(0,1)\ncheckpoint a\ncheckpoints\ncheckpoint-info a\nsave-checkpoint a {file}\ndrop-checkpoint a\ncheckpoints\n"));
        assert!(
            first.contains(r#""names":["a"]"#)
                && first.contains(r#""names":[]"#)
                && first.contains("checkpoint_info"),
            "{first}"
        );
        let second = run(
            FORCED,
            &format!("load-checkpoint b {file}\nresume b 10000\nverify-model\n"),
        );
        assert!(second.contains("verified"), "{second}");
        let r = events(&second, "resume")[0];
        assert_eq!(
            expected.split_once(r#""branches":"#).unwrap().1,
            r.split_once(r#""branches":"#).unwrap().1
        );
        assert_eq!(count(r, "total_cost"), count(expected, "total_cost"));
        assert_eq!(
            count(r, "wall_ns"),
            count(events(&first, "eval_seq")[0], "wall_ns") + count(r, "command_wall_ns")
        );
    }
    let cmd = format!("load-checkpoint z {file}\n");
    assert!(run("p cnf 1 1\n1 0\n", &cmd).contains("frame mismatch"));
    let mut bytes = std::fs::read(&path).unwrap();
    bytes[0] ^= 1;
    std::fs::write(&path, bytes).unwrap();
    assert!(run(FORCED, &cmd).contains("checksum mismatch"));
    std::fs::remove_file(path).unwrap();
}

//! Shared Pilot control flow, computation and return capture.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

const CNF: &str = "p cnf 4 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";

fn run(script: &str) -> String {
    let mut output = Vec::new();
    run_pilot_io(
        Formula::parse_dimacs(CNF).unwrap(),
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(script),
        &mut output,
    );
    String::from_utf8(output).unwrap()
}

// Register names and values are simple JSON strings and signed integers.
fn search_bank(log: &str) -> std::collections::BTreeMap<String, i64> {
    let line = log
        .lines()
        .filter(|l| l.contains(r#""event":"registers""#))
        .last()
        .expect("registers event");
    let (_, tail) = line.split_once(r#""search":{"#).expect("search bank");
    let (entries, _) = tail.split_once('}').expect("search bank end");
    if entries.is_empty() {
        return Default::default();
    }
    entries
        .split(',')
        .map(|entry| {
            let (key, value) = entry.split_once(':').expect("register entry");
            (
                key.trim_matches('"').to_owned(),
                value.parse::<i64>().expect("integer register"),
            )
        })
        .collect()
}

fn assert_shared(source: &str, expected: (i64, i64)) {
    let publish = "set search.out = scratch[0] ; set search.visits = scratch[1] ; set search.done = get(search.done) + 1";
    let init = "set search.out = -999 ; set search.visits = -999 ; set search.done = 0 ; set search.bad = 0";
    for probe in [false, true] {
        let body = if probe {
            format!("probe {{ set scratch[0] = -999 ; set scratch[1] = 0 ; {source} }}")
        } else {
            format!("set scratch[0] = -999 ; set scratch[1] = 0 ; {source}")
        };
        let log = run(&format!(
            "eval-seq {init} ; {body} ; {publish}\nregisters\nquit\n"
        ));
        assert!(!log.contains(r#""event":"error""#), "{source}: {log}");
        let bank = search_bank(&log);
        assert_eq!(
            bank.get("out").copied(),
            Some(expected.0),
            "{source}: {log}"
        );
        assert_eq!(
            bank.get("visits").copied(),
            Some(expected.1),
            "{source}: {log}"
        );
        assert_eq!(bank.get("done"), Some(&1), "{source}: {log}");
    }
    let log = run(&format!("macro h = {{ set scratch[0] = -999 ; set scratch[1] = 0 ; {source} ; if scratch[0] != {} or scratch[1] != {} then set search.bad = get(search.bad) + 1 ; {publish} }}\nmacro child = solve-leaf\neval-seq {init} ; split 1 recurse child after h\nregisters\nquit\n", expected.0, expected.1));
    assert!(!log.contains(r#""event":"error""#), "{source}: {log}");
    let bank = search_bank(&log);
    assert_eq!(
        bank.get("out").copied(),
        Some(expected.0),
        "{source}: {log}"
    );
    assert_eq!(
        bank.get("visits").copied(),
        Some(expected.1),
        "{source}: {log}"
    );
    assert_eq!(bank.get("done"), Some(&2), "{source}: {log}");
    assert_eq!(bank.get("bad"), Some(&0), "{source}: {log}");
}

#[test]
fn shared_control_fixtures() {
    let fixtures = [
        ("int i = 0 ; while i < 300 do set i = i + 1 ; set scratch[0] = i", (300, 0)),
        ("int k = 3 ; int visits = 0 ; repeat k do { set k = k - 1 ; set visits = visits + 1 } ; set scratch[0] = k ; set scratch[1] = visits", (0, 3)),
        ("int x = 1 ; { int x = x + 1 ; set scratch[0] = x } ; set scratch[0] = scratch[0] + x", (3, 0)),
        ("int s = 0 ; for i = 1..5 do { if i == 2 then continue ; if i == 4 then break ; set s = s + i } ; set scratch[0] = s", (4, 0)),
        ("int i = 0 ; loop { set i = i + 1 ; if i == 3 then break } ; set scratch[0] = i", (3, 0)),
        ("if 0 == 1 then noop else if 1 == 1 then set scratch[0] = 7 else set scratch[0] = 9", (7, 0)),
    ];
    for (source, expected) in fixtures {
        assert_shared(source, expected);
    }
}

#[test]
fn shared_fixture_mutations_are_detected() {
    for source in [
        "set scratch[0] = 10 ; set scratch[1] = 3",
        "set scratch[1] = 3",
    ] {
        assert!(std::panic::catch_unwind(|| assert_shared(source, (0, 3))).is_err());
    }
    let log = run("macro child = solve-leaf\neval-seq set search.done = 0 ; split 1 recurse child\nregisters\nquit\n");
    assert_ne!(search_bank(&log).get("done"), Some(&2));
}

#[test]
fn isolated_calls_and_captures() {
    let log = run("macro record(saved) = { set search.total = get(search.total) + saved ; set search.calls = get(search.calls) + 1 }\nmacro child = solve-leaf\nmacro parent = { int x = 6 ; split 1 recurse child after record(max(x,2)+1) }\neval-seq parent\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(
        log.contains(r#""calls":2"#) && log.contains(r#""total":14"#),
        "{log}"
    );
    let log =
        run("macro bad = set x = 3\nmacro caller = { int x = 1 ; bad }\neval-seq caller\nquit\n");
    assert!(log.contains("Unknown local integer"), "{log}");
}

#[test]
fn contexts_and_early_exits() {
    let log = run("macro ctx = { if is_node == 1 then set scratch[0] = 1 else if is_probe == 1 then set scratch[0] = 2 else set scratch[0] = 3 }\nmacro early = { return ; set search.bad = 1 }\neval-seq ctx ; set search.node = scratch[0] ; probe { ctx ; early } ; set search.probe = scratch[0]\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(
        log.contains(r#""node":1"#) && log.contains(r#""probe":2"#),
        "{log}"
    );
}

#[test]
fn bounded_loops_and_capability_checks() {
    for source in [
        "repeat -1 do noop",
        "int x = 1 ; int x = 2",
        "for i = 1..2 do set i = 3",
        "for i = 1..2 do for i = 1..2 do noop",
        "probe { return }",
        "probe { set search.x = 1 }",
        "macro_unused",
    ] {
        let log = run(&format!("eval-seq {source}\nquit\n"));
        assert!(log.contains(r#""event":"error""#), "{source}: {log}");
    }
    let log = run("eval-seq while 1 == 1 do continue\nquit\n");
    assert!(log.contains("fuel") || log.contains("exceeded"), "{log}");
}

#[test]
fn recoverable_failure_keeps_prior_writes_and_skips_fallback_on_transfer() {
    let log = run("macro go = try { int local = 1 ; set search.before = local ; solve-horn } else set search.fallback = 1\neval-seq go\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(
        log.contains(r#""before":1"#) && log.contains(r#""fallback":1"#),
        "{log}"
    );

    let log = run("macro child = solve-leaf\nmacro send = { loop { split 1 recurse child ; set search.unreachable = 1 } ; set search.unreachable = 2 }\neval-seq try send else set search.unreachable = 3\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(!log.contains(r#""unreachable":"#), "{log}");
}

#[test]
fn hook_budget_covers_helpers_and_array_growth() {
    let log = run("macro work = repeat 65536 do noop\nmacro h = work\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n");
    assert!(log.contains("Hook exceeded 65536 operations"), "{log}");
    let log = run("macro h = set table.big[65536] = 1\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n");
    assert!(log.contains("Hook exceeded 65536 operations"), "{log}");
}

#[test]
fn captured_returns_replay_without_duplicate_writes() {
    let clauses = (0..32)
        .map(|mask| {
            let lits = (1..=5)
                .map(|v| if mask & (1 << (v - 1)) == 0 { v } else { -v })
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(" ");
            format!("{lits} 0\n")
        })
        .collect::<String>();
    let cnf = format!("p cnf 5 32\n{clauses}");
    let invoke = |commands: &str| {
        let mut out = Vec::new();
        run_pilot_io(
            Formula::parse_dimacs(&cnf).unwrap(),
            PilotConfig {
                solo: true,
                json_mode: true,
                ..Default::default()
            },
            Cursor::new(commands),
            &mut out,
        );
        String::from_utf8(out).unwrap()
    };
    let policy = "macro report(d) = { set table.log[get(search.calls)] = d ; set search.calls = get(search.calls) + 1 ; set search.total = get(search.total) + d }\nmacro go = if active-at-most 1 then solve-leaf else split @top-var recurse go after report(depth)\n";
    let full = invoke(&format!("{policy}eval-seq go\nregisters\ntable log\n"));
    assert!(!full.contains(r#""event":"error""#), "{full}");
    assert!(full.contains(r#""verdict":"UNSAT""#) && full.contains(r#""complete":true"#));
    assert_eq!(search_bank(&full).get("calls"), Some(&30));
    let logical_cost = |s: &str, event: &str| -> u64 {
        s.lines()
            .find(|l| l.contains(&format!(r#""event":"{event}""#)))
            .unwrap()
            .split_once(r#""logical_cost":"#)
            .unwrap()
            .1
            .split(',')
            .next()
            .unwrap()
            .parse()
            .unwrap()
    };
    for (cutoff, expected_calls) in [(1200, 0), (1460, 1)] {
        let cp = std::env::temp_dir().join(format!("pilot-v45-{}-{cutoff}.cp", std::process::id()));
        let partial = invoke(&format!(
            "{policy}cutoff-cost {cutoff}\neval-seq go\nregisters\ncheckpoint c\nsave-checkpoint c {}\n", cp.display()
        ));
        assert!(partial.contains("CUTOFF"), "{partial}");
        assert_eq!(
            search_bank(&partial).get("calls").copied().unwrap_or(0),
            expected_calls,
            "{partial}"
        );
        let resumed = invoke(&format!(
            "load-checkpoint c {}\nresume c 1000000\nregisters\ntable log\n",
            cp.display()
        ));
        let _ = std::fs::remove_file(cp);
        assert!(!resumed.contains(r#""event":"error""#), "{resumed}");
        assert!(
            resumed.contains(r#""verdict":"UNSAT""#) && resumed.contains(r#""complete":true"#),
            "{resumed}"
        );
        assert_eq!(search_bank(&full), search_bank(&resumed));
        let table = |log: &str| {
            log.lines()
                .find(|line| line.contains(r#""event":"table""#))
                .unwrap()
                .to_owned()
        };
        assert_eq!(table(&full), table(&resumed));
        assert_eq!(
            logical_cost(&full, "eval_seq"),
            logical_cost(&resumed, "resume")
        );
    }
}

#[test]
fn hook_capture_permissions_and_cycles() {
    let log = run("macro h(x) = { if is_hook == 1 or clause_len(0) > 0 then set search.total = get(search.total) + x }\nmacro child = solve-leaf\neval-seq split 1 recurse child after h(-3)\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""total":-6"#), "{log}");

    for (definition, expected) in [
        ("macro h(x) = set x = 0", "read-only integer"),
        ("macro h(x) = h(1)", "Hook exceeded 65536 operations"),
    ] {
        let log = run(&format!("{definition}\nmacro child = solve-leaf\neval-seq split 1 recurse child after h(2)\nquit\n"));
        assert!(log.contains(expected), "{log}");
    }
}

#[test]
fn transformation_misses_are_recoverable_and_atomic() {
    for op in ["def-or 3 4", "def-or1 3 4", "bva 1 3"] {
        let log = run(&format!("eval-seq try {{ {op} }} else set search.fallback = 1 ; solve-leaf\nfallbacks\naudit-work\nregisters\nquit\n"));
        assert!(!log.contains(r#""event":"error""#), "{op}: {log}");
        assert!(
            log.contains(r#""reason:no_match":{"calls":1"#)
                && log.contains(r#""try:fallback":{"calls":1"#)
                && log.contains(r#""no_match":1"#),
            "{op}: {log}"
        );
        assert!(
            log.contains(r#""total":1"#) && log.contains(r#""fallback":1"#),
            "{op}: {log}"
        );
        assert!(
            log.contains(r#""consistent":true"#) && log.contains(r#""verdict":"UNSAT""#),
            "{op}: {log}"
        );
    }
    for op in ["def-or 1 1", "def-or1 0 2", "bva 1 -1"] {
        let log = run(&format!(
            "eval-seq try {{ {op} }} else set search.fallback = 1\nfallbacks\nquit\n"
        ));
        assert!(log.contains(r#""event":"error""#), "{op}: {log}");
        assert!(!log.contains(r#""fallback":1"#), "{op}: {log}");
    }
    let log = run("eval-seq try { def-or 1 2 } else set search.fallback = 1 ; solve-leaf\nfallbacks\naudit-work\nquit\n");
    assert!(
        log.contains(r#""total":0"#) && log.contains(r#""verdict":"UNSAT""#),
        "{log}"
    );
}

#[test]
fn nested_loops_and_break_guard_match_in_all_contexts() {
    assert_shared("int hits = 0 ; int outer = 0 ; for i = 1..3 do { int j = 0 ; repeat 4 do { set j = j + 1 ; if j == 1 then continue ; if j == 3 then break ; set hits = hits + 1 } ; set outer = outer + 1 } ; set scratch[0] = hits ; set scratch[1] = outer", (3, 3));
    assert_shared(
        "int x = 1 ; while 1 / x > 0 do { set x = 0 ; break } ; set scratch[0] = x",
        (0, 0),
    );
    let log = run("eval-seq int x = 0 ; while 1 / x > 0 do break\nquit\n");
    assert!(log.contains(r#""event":"error""#), "{log}");
}

#[test]
fn hook_errors_identify_reached_instruction_and_stack_once() {
    let log = run("macro inner = solve-horn\nmacro h = inner\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n");
    assert!(log.contains("solve-horn is unavailable in Hook"), "{log}");
    assert_eq!(log.matches("in Hook [").count(), 1, "{log}");
    assert!(log.contains("h -> inner"), "{log}");
    let log = run("macro h = if is_hook == 1 then noop else solve-horn\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
}

#[test]
fn helper_boundaries_and_permission_order() {
    for exit in ["break", "continue"] {
        let log = run(&format!(
            "macro helper = {exit}\neval-seq repeat 2 do helper\nquit\n"
        ));
        assert!(log.contains(r#""event":"error""#), "{log}");
    }
    let log = run("macro helper = loop { return }\neval-seq repeat 1 do { helper ; set search.sentinel = get(search.sentinel) + 1 }\nregisters\nquit\n");
    assert_eq!(search_bank(&log).get("sentinel"), Some(&1), "{log}");
    let log = run("macro h = set path.x = 1 / 0\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n");
    assert!(
        log.contains("path") && !log.contains("division by zero"),
        "{log}"
    );
    let log = run("eval-seq try { probe { set search.x = 1 / 0 } } else set search.fallback = 1\nregisters\nquit\n");
    assert!(
        log.contains(r#""event":"error""#) && !log.contains(r#""fallback":1"#),
        "{log}"
    );
}

#[test]
fn captured_values_are_frozen_and_scratch_is_fresh() {
    let log = run("macro report(saved) = { if scratch[0] != 0 then set search.bad = 1 ; set scratch[0] = 99 ; if get(search.seed) == 7 then { set search.saved0 = saved ; set search.live0 = get(search.seed) } else { set search.saved1 = saved ; set search.live1 = get(search.seed) } ; set search.seed = get(search.seed) + 1 }\nmacro child = solve-leaf\neval-seq set search.seed = 7 ; split 1 recurse child after report(get(search.seed))\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    let bank = search_bank(&log);
    for (key, value) in [
        ("saved0", 7),
        ("saved1", 7),
        ("live0", 7),
        ("live1", 8),
        ("seed", 9),
    ] {
        assert_eq!(bank.get(key), Some(&value), "{log}");
    }
    assert_eq!(bank.get("bad").copied().unwrap_or(0), 0);
}

#[test]
fn probe_exits_and_hook_predicates() {
    for exit in ["break", "continue", "return"] {
        let log = run(&format!(
            "eval-seq loop {{ probe {{ {exit} }} ; break }}\nquit\n"
        ));
        assert!(log.contains(r#""event":"error""#), "{exit}: {log}");
    }
    let log = run("macro pred = { if is_node == 1 then set scratch[0] = 1 else if is_probe == 1 then set scratch[0] = 2 else set scratch[0] = 3 }\nmacro h = { pred ; set search.h = scratch[0] ; if is_hook == 1 or clause_len(0) > 0 then set search.short = 1 }\nmacro child = solve-leaf\neval-seq pred ; set search.n = scratch[0] ; probe { pred } ; set search.p = scratch[0] ; split 1 recurse child after h\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    let bank = search_bank(&log);
    for (key, value) in [("n", 1), ("p", 2), ("h", 3), ("short", 1)] {
        assert_eq!(bank.get(key), Some(&value), "{log}");
    }
    let log = run("macro h = if is_node == 1 or clause_len(0) > 0 then noop\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n");
    assert!(log.contains(r#""event":"error""#), "{log}");
}

#[test]
fn capture_limits_and_failures() {
    let names = (0..16).map(|i| format!("v{i}")).collect::<Vec<_>>();
    let values = (0..16).map(|i| i.to_string()).collect::<Vec<_>>();
    let log = run(&format!("macro h({}) = set search.last = v15\nmacro child = solve-leaf\neval-seq split 1 recurse child after h({})\nregisters\nquit\n", names.join(","), values.join(",")));
    assert_eq!(search_bank(&log).get("last"), Some(&15), "{log}");
    for call in [
        format!("h({},{})", values.join(","), "16"),
        "h(1)".into(),
        "two(7,1 / 0)".into(),
    ] {
        let log = run(&format!("macro h({}) = set search.bad = 1\nmacro two(a,b) = set search.bad = 1\nmacro child = solve-leaf\neval-seq split 1 recurse child after {call}\nregisters\nquit\n", names.join(",")));
        assert!(log.contains(r#""event":"error""#), "{call}: {log}");
        assert!(
            log.contains("Run eval-seq or resume first"),
            "{call}: {log}"
        );
    }
    let log = run("macro h(a,b) = { set search.a = a ; set search.b = b }\nmacro child = solve-leaf\neval-seq int lo = -9223372036854775807 - 1 ; int hi = 9223372036854775807 ; split 1 recurse child after h(lo,hi)\nregisters\nquit\n");
    let bank = search_bank(&log);
    assert_eq!(bank.get("a"), Some(&i64::MIN), "{log}");
    assert_eq!(bank.get("b"), Some(&i64::MAX), "{log}");
}

#[test]
fn try_preserves_completed_transform_and_outer_updates() {
    let prefix = "int outer = 0 ; try { int hidden = 1 ; set outer = 5 ; set search.saved = outer ; def-or 1 2 ; ";
    let suffix = " ; set search.n = n ; set search.m = m } ; solve-leaf";
    let failed = run(&format!(
        "eval-seq {prefix}def-or 3 4 }} else {{ set search.seen = outer{suffix}\nregisters\nquit\n"
    ));
    let control = run(&format!("eval-seq {prefix}set search.seen = outer }} else noop ; set search.n = n ; set search.m = m ; solve-leaf\nregisters\nquit\n"));
    assert!(!failed.contains(r#""event":"error""#), "{failed}");
    assert!(failed.contains(r#""verdict":"UNSAT""#), "{failed}");
    assert_eq!(search_bank(&failed), search_bank(&control));
    assert_eq!(search_bank(&failed).get("seen"), Some(&5));
    let scope = run(&format!(
        "eval-seq {prefix}def-or 3 4 }} else set search.leak = hidden\nquit\n"
    ));
    assert!(scope.contains("Unknown Pilot metric"), "{scope}");
}

#[test]
fn helper_transfers_leave_try_and_loop_without_running_fallback() {
    let cnf = "p cnf 6 8\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n3 4 0\n-3 -4 0\n5 6 0\n-5 -6 0\n";
    for (op, splits) in [
        ("solve", 0),
        ("solve-leaf", 0),
        ("split 1 recurse child", 1),
        ("eqsplit 1 2 recurse child", 1),
        ("xorsplit 1 2 3 recurse child", 1),
        ("clausesplit 1 2 recurse child", 1),
        ("cubesplit 1 | -1 recurse child", 1),
        ("choicesplit @smallest-eo recurse child", 1),
        ("factor recurse child", 1),
        ("restart", 0),
    ] {
        let script = format!("macro child = solve-leaf\nmacro send = {{ loop {{ {op} ; set search.bad = 1 }} ; set search.bad = 2 }}\nmacro go = if get(search.once) == 0 then {{ set search.once = 1 ; try send else set search.bad = 3 }} else solve-leaf\neval-seq go\nregisters\nquit\n");
        let mut out = Vec::new();
        run_pilot_io(
            Formula::parse_dimacs(cnf).unwrap(),
            PilotConfig {
                solo: op != "solve",
                json_mode: true,
                ..Default::default()
            },
            Cursor::new(script),
            &mut out,
        );
        let log = String::from_utf8(out).unwrap();
        assert!(!log.contains(r#""event":"error""#), "{op}: {log}");
        assert!(log.contains(r#""verdict":"UNSAT""#), "{op}: {log}");
        assert!(
            log.contains(&format!(r#""splits":{splits}"#)),
            "{op}: {log}"
        );
        let bank = search_bank(&log);
        assert_eq!(bank.get("once"), Some(&1));
        assert_eq!(bank.get("bad").copied().unwrap_or(0), 0, "{op}: {log}");
    }
}

#[test]
fn restart_discards_unreturned_hooks() {
    let log = run("macro h = set search.hooks = get(search.hooks) + 1\nmacro child = { set search.once = 1 ; restart }\nmacro go = if get(search.once) == 0 then split 1 recurse child after h else solve-leaf\neval-seq go\nregisters\nquit\n");
    assert!(
        !log.contains(r#""event":"error""#) && log.contains(r#""verdict":"UNSAT""#),
        "{log}"
    );
    let bank = search_bank(&log);
    assert_eq!(bank.get("once"), Some(&1));
    assert_eq!(bank.get("hooks").copied().unwrap_or(0), 0);
}

#[test]
fn hook_budget_is_shared_across_helpers() {
    let prefix = "macro work = repeat 20000 do noop\nmacro child = solve-leaf\n";
    let single = run(&format!(
        "{prefix}macro h = work\neval-seq split 1 recurse child after h\nquit\n"
    ));
    assert!(!single.contains(r#""event":"error""#), "{single}");
    let double = run(&format!(
        "{prefix}macro h = {{ work ; work }}\neval-seq split 1 recurse child after h\nquit\n"
    ));
    assert!(
        double.contains("Hook exceeded 65536 operations"),
        "{double}"
    );
}

#[test]
fn forbidden_writes_check_permissions_before_interpolation() {
    for hook in ["set path.x = {1 / 0}", "bad"] {
        let log = run(&format!("macro bad = set path.x = {{1 / 0}}\nmacro h = {hook}\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n"));
        assert!(
            log.contains("set path is unavailable in Hook"),
            "{hook}: {log}"
        );
        assert!(!log.contains("division by zero"), "{hook}: {log}");
    }
    for body in ["set search.x = {1 / 0}", "bad"] {
        let log = run(&format!("macro bad = set search.x = {{1 / 0}}\neval-seq try {{ probe {{ {body} }} }} else set search.fallback = 1\nquit\n"));
        assert!(
            log.contains("unavailable in Probe") || log.contains("read-only"),
            "{body}: {log}"
        );
        assert!(
            !log.contains("division by zero") && !log.contains(r#""fallback":1"#),
            "{body}: {log}"
        );
    }
}

#[test]
fn slot_headroom_and_engine_boundaries() {
    let log=run("eval-seq set search.cap = used_live_slots + remaining_live_slots ; set search.used = used_live_slots ; probe { int left = remaining_live_slots } ; solve-leaf\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    let bank = search_bank(&log);
    assert_eq!(bank["cap"], 262144);
    assert!(bank["used"] > 0);
    for reg in [
        "free_der_slots",
        "free_der_lits",
        "free_ext",
        "used_der_slots",
        "probe.peak_slots",
        "probe.dslots",
    ] {
        let log = run(&format!(
            "eval-seq if n < 0 then set search.bad = {reg} ; solve-leaf\nquit\n"
        ));
        assert!(log.contains(r#""event":"error""#), "{reg}: {log}");
    }
    for name in ["remaining_live_slots", "used_live_slots"] {
        for op in ["int", "let", "set"] {
            let log = run(&format!("eval-seq {op} {name} = 1 ; solve-leaf\nquit\n"));
            assert!(log.contains(r#""event":"error""#), "{log}");
        }
    }
}

#[test]
fn hook_errors_distinguish_live_slots_from_fuel() {
    for (name, message) in [
        ("remaining_live_slots", "Live slots are node-only"),
        ("used_live_slots", "Live slots are node-only"),
        ("remaining_control_fuel", "Fuel is node-only"),
        ("remaining_compute_fuel", "Fuel is node-only"),
    ] {
        let log = run(&format!(
            "macro h = set search.bad = {name}\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nquit\n"
        ));
        assert!(log.contains(message), "{name}: {log}");
    }
}

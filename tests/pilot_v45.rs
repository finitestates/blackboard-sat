//! Shared Pilot computation and return-capture regressions.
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

#[test]
fn shared_control_fixtures() {
    let fixtures = [
        ("int i = 0 ; while i < 300 do set i = i + 1 ; set scratch[0] = i", 300),
        ("int k = 3 ; repeat k do set k = k - 1 ; set scratch[0] = k", 0),
        ("int x = 1 ; { int x = x + 1 ; set scratch[0] = x } ; set scratch[0] = scratch[0] + x", 3),
        ("int s = 0 ; for i = 1..5 do { if i == 2 then continue ; if i == 4 then break ; set s = s + i } ; set scratch[0] = s", 4),
        ("int i = 0 ; loop { set i = i + 1 ; if i == 3 then break } ; set scratch[0] = i", 3),
        ("if 0 == 1 then noop else if 1 == 1 then set scratch[0] = 7 else set scratch[0] = 9", 7),
    ];
    for (source, expected) in fixtures {
        for probe in [false, true] {
            let body = if probe {
                format!("probe {{ {source} }}")
            } else {
                source.to_owned()
            };
            let log = run(&format!(
                "eval-seq {body} ; set search.out = scratch[0]\nregisters\nquit\n"
            ));
            assert!(!log.contains(r#""event":"error""#), "{source}: {log}");
            assert!(
                log.contains(&format!(r#""out":{expected}"#)) || expected == 0,
                "{source}: {log}"
            );
        }
        let log = run(&format!("macro h = {{ {source} ; set search.out = scratch[0] }}\nmacro child = solve-leaf\neval-seq split 1 recurse child after h\nregisters\nquit\n"));
        assert!(!log.contains(r#""event":"error""#), "{source}: {log}");
        assert!(
            log.contains(&format!(r#""out":{expected}"#)) || expected == 0,
            "{source}: {log}"
        );
    }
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
    let policy = "macro report(d) = { set search.calls = get(search.calls) + 1 ; set search.total = get(search.total) + d }\nmacro go = if active-at-most 1 then solve-leaf else split @top-var recurse go after report(depth)\n";
    let full = invoke(&format!("{policy}eval-seq go\nregisters\n"));
    assert!(!full.contains(r#""event":"error""#), "{full}");
    let cost = full
        .lines()
        .find(|s| s.contains(r#""event":"eval_seq""#))
        .unwrap()
        .split_once(r#""total_cost":"#)
        .unwrap()
        .1
        .split(',')
        .next()
        .unwrap()
        .parse::<u64>()
        .unwrap();
    let cp = std::env::temp_dir().join(format!("pilot-v45-{}.cp", std::process::id()));
    let partial = invoke(&format!(
        "{policy}cutoff-cost {}\neval-seq go\ncheckpoint c\nsave-checkpoint c {}\n",
        cost / 2,
        cp.display()
    ));
    assert!(partial.contains("CUTOFF"), "{partial}");
    let resumed = invoke(&format!(
        "load-checkpoint c {}\nresume c 1000000\nregisters\n",
        cp.display()
    ));
    let _ = std::fs::remove_file(cp);
    assert!(!resumed.contains(r#""event":"error""#), "{resumed}");
    let bank = |s: &str| {
        s.lines()
            .find(|l| l.contains(r#""event":"registers""#))
            .unwrap()
            .to_owned()
    };
    assert_eq!(bank(&full), bank(&resumed));
    let logical_cost = |s: &str, event: &str| {
        s.lines()
            .find(|l| l.contains(&format!(r#""event":"{event}""#)))
            .unwrap()
            .split_once(r#""logical_cost":"#)
            .unwrap()
            .1
            .split(',')
            .next()
            .unwrap()
            .to_owned()
    };
    assert_eq!(
        logical_cost(&full, "eval_seq"),
        logical_cost(&resumed, "resume")
    );
}

#[test]
fn hook_capture_permissions_and_cycles() {
    let log = run("macro h(x) = { if is_hook == 1 or clause_len(0) > 0 then set search.total = get(search.total) + x }\nmacro child = solve-leaf\neval-seq split 1 recurse child after h(-3)\nregisters\nquit\n");
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""total":-6"#), "{log}");

    for (definition, expected) in [
        ("macro h(x) = set x = 0", "read-only integer"),
        ("macro h(x) = h(1)", "Recursive hook helper"),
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
            log.contains(r#""reason:no_match""#) || log.contains(r#""no_match":1"#),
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

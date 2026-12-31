//! Interpreter limits, effects and compatibility. Use a real REPL for all cases.
use blackboard_sat::{
    alloc,
    lit::Formula,
    pilot::{reset_slot_peak, run_pilot_io, slot_peak, PilotConfig},
};
use std::{io::Cursor, process::Command};
#[global_allocator]
static TRACK: alloc::TrackingAlloc = alloc::TrackingAlloc;
const CNF: &str = include_str!("v46/u.cnf");
const DEFS:&str="fn down(x) = x == 0 ? 0 : 1 + down(x-1)\nfn tally_steps(x,a) = x == 0 ? a : tally_steps(x-1,a+1)\nfn squares(n) = +/[1..n](_*_)\n";
fn run_on(cnf: &str, source: &str) -> String {
    let mut out = vec![];
    run_pilot_io(
        Formula::parse_dimacs(cnf).unwrap(),
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(source),
        &mut out,
    );
    String::from_utf8(out).unwrap()
}
fn run(s: &str) -> String {
    run_on(CNF, s)
}
fn ok(s: &str) -> String {
    let log = run(s);
    assert!(!log.contains(r#""event":"error""#), "{log}");
    log
}
fn value(expr: &str, expected: i64) {
    let log = ok(&format!(
        "{DEFS}set-fuel 1000000 3000000\neval-seq set search.answer = {expr}\nregisters\n"
    ));
    assert!(
        log.contains(&format!(r#""answer":{expected}}}"#)),
        "{expr}: {log}"
    )
}
#[test]
fn opening_examples_in_each_mode() {
    let log = ok(include_str!("../scripts/pilot-recursion.pilot"));
    assert_eq!(
        log.lines()
            .filter(|line| line.contains(r#""event":"registers""#))
            .filter(|line| line.contains(r#""search":{"a":10000,"b":100000,"c":333338333350000}"#))
            .count(),
        3,
        "{log}"
    );
    let log = ok("eval-seq set search.lits = +/[clauses](clause_len(_)) ; t0\nregisters\n");
    assert!(
        log.contains(r#""lits":8"#) && log.contains(r#""verdict":"UNSAT""#),
        "{log}"
    );
}
#[test]
fn recursion_across_reductions_arguments_and_mutual_calls() {
    let log=ok("fn evenq(x) = x == 0 ? 1 : oddq(x-1)\nfn oddq(x) = x == 0 ? 0 : evenq(x-1)\nfn nested(x) = x == 0 ? 0 : +/[1..1](max(0,nested(x-1))+_)\neval-seq set search.a = evenq(9999) ; set search.b = nested(2500)\nregisters\n");
    assert!(log.contains(r#""a":0,"b":2500"#), "{log}");
    for n in [23, 24, 25, 31, 32, 33, 39, 40, 41] {
        value(
            &format!("{}down({n}){}", "(".repeat(n), ")".repeat(n)),
            n as i64,
        );
    }
}
#[test]
fn wide_calls_captures_and_stable_ties() {
    let formals = (1..=17)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let args = (1..=17)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let log=ok(&format!("fn ninth(a,b,c,d,e,f,g,h,i) = i\nmacro h({formals}) = set search.total = get(search.total)+x17\nmacro child = solve-leaf\neval-seq set search.a = ninth(1,2,3,4,5,6,7,8,9) ; split 1 recurse child after h({args})\nregisters\n"));
    assert!(log.contains(r#""a":9,"total":34"#), "{log}");
    value(">/#17[1..100]([0,0,0,0,0,0,0,0,0])", 17);
    value("</#17[1..100](-_)", 84);
    value(">/#999999999[1..3](_)", 0);
    value(">/[1..3]([_,1/0])", 3);
}
#[test]
fn streaming_bounds_and_recovery() {
    for n in [65535, 65536, 65537, 1_000_000] {
        value(&format!("+/[1..{n}](1)"), n)
    }
    value("|/[-9223372036854775808..9223372036854775807](1)", 1);
    value("+/[9223372036854775807..9223372036854775807](_)", i64::MAX);
    value("+/[4..3](1/0)", 0);
    let log=ok("set-fuel 64 8\neval-seq int x = +/[-9223372036854775807-1..9223372036854775807](0 => 1/0)\nset-fuel default\neval-seq int k = 0 ; for i = 1..65537 do set k = i ; set search.ok = k\nregisters\n");
    assert!(
        log.contains("compute_fuel") && log.contains(r#""ok":65537"#),
        "{log}"
    )
}
#[test]
fn live_boundary_and_infinite_tail() {
    reset_slot_peak();
    let program = format!("{DEFS}eval-seq int x = down(200)\n");
    ok(&program);
    let peak = slot_peak();
    for limit in [peak - 1, peak, peak + 1] {
        let log = run(&format!(
            "set-live-slots {limit}\n{program}eval-seq set search.ok = 1\nregisters\n"
        ));
        assert_eq!(log.contains("storage requested"), limit < peak, "{log}");
        assert!(log.contains(r#""ok":1"#), "{log}");
    }
    reset_slot_peak();
    let log=ok("set-live-slots 32\nset-fuel 128 100000\nfn spin(x) = spin(x+1)\neval-seq try int x = spin(0) else set search.bad = 1\nregisters\n");
    assert!(
        log.contains("compute_fuel") && !log.contains(r#""bad":1"#) && slot_peak() <= 32,
        "{log}"
    );
}
#[test]
fn helper_recursion_is_metered_and_failed_writes_are_discarded() {
    let defs="macro child = solve-leaf\nmacro again = { set scratch[0] = scratch[0]+1 ; if scratch[0] < 500 then again }\nmacro h = { again ; set search.done = get(search.done)+scratch[0] }\n";
    let good = ok(&format!(
        "{defs}eval-seq split 1 recurse child after h\nregisters\n"
    ));
    assert!(good.contains(r#""done":1000"#), "{good}");
    let failed=run(&format!("{defs}set-hook-fuel 19\nmacro h = {{ set search.bad = 1 ; again }}\neval-seq split 1 recurse child after h\nregisters\nset-hook-fuel default\nset-hook-fuel\n"));
    assert!(
        failed.contains("Hook exceeded 19 operations")
            && failed.contains("65536")
            && !failed.contains(r#""bad":1"#),
        "{failed}"
    );
    for arg in ["0", "-1", "18446744073709551616"] {
        assert!(run(&format!("set-hook-fuel {arg}\n")).contains("Expected positive"))
    }
}
#[test]
fn effects_are_checked_at_use() {
    let defs = "fn hidden(x) = x ? clause_len(0) : 7\nmacro child = solve-leaf\n";
    let log=run(&format!("{defs}macro h = set search.a = hidden(0)\neval-seq set search.b = hidden(1) ; split 1 recurse child after h\nregisters\nmacro h = set search.a = hidden(1)\neval-seq split 1 recurse child after h\n"));
    assert!(
        log.contains(r#""a":7,"b":2"#) && log.contains("unavailable in Hook"),
        "{log}"
    );
    for s in [
        "probe { set search.a = 1/0 }",
        "probe { set table.x[0] = 1/0 }",
    ] {
        let log = run(&format!("eval-seq {s}\n"));
        assert!(
            log.contains("Probe") && !log.contains("division by zero"),
            "{log}"
        )
    }
}
#[test]
fn historical_golden_with_v2_deltas() {
    assert!(Command::new("python3")
        .args(["tests/v46/compare.py", env!("CARGO_BIN_EXE_blackboard_sat")])
        .status()
        .unwrap()
        .success())
}
#[test]
fn nondefault_limits_survive_disk_resume() {
    let file = std::env::temp_dir().join(format!("pilot-limits-{}.cp", std::process::id()));
    let path = file.display();
    ok(&format!("set-hook-fuel 120000\nset-live-slots 30000\nmacro child = solve-leaf\nmacro h = set search.result = +/[1..70000](1)\ncutoff-cost 1\neval-seq split 1 recurse child after h\ncheckpoint c\nsave-checkpoint c {path}\n"));
    assert!(std::fs::read(&file)
        .unwrap()
        .starts_with(b"Pilot-v48-fuel-v2\n120000\n30000\n"));
    let log = ok(&format!(
        "set-hook-fuel 1\nmacro h = noop\nload-checkpoint c {path}\nresume c 1000000\nregisters\n"
    ));
    std::fs::remove_file(file).unwrap();
    assert!(log.contains(r#""result":70000"#), "{log}");
}
#[test]
fn small_stack_subprocess() {
    if std::env::var_os("PILOT_SMALL_STACK").is_none() {
        assert!(Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "small_stack_subprocess"])
            .env("PILOT_SMALL_STACK", "1")
            .status()
            .unwrap()
            .success());
        return;
    }
    std::thread::Builder::new().stack_size(1024*1024).spawn(||{
        let n=10000;
        let par="(".repeat(n);let close=")".repeat(n);
        let braces="{ ".repeat(1024);let ends=" }".repeat(1024);
        let log=run(&format!("{DEFS}fn deep(x) = {}x{close}\neval-seq {braces}if {} {par}1{close} == 1 then set search.a = deep(down(10000)){ends}\nregisters\nfn malformed(x) = {par}x\neval-seq set search.ok = 1\nregisters\n","abs(".repeat(n),"not ".repeat(2000)));
        assert!(log.contains(r#""a":10000"#)&&log.contains("Expected ')'")&&log.contains(r#""ok":1"#),"{}",log.chars().take(1400).collect::<String>());
    }).unwrap().join().unwrap()
}
#[test]
fn measure_space() {
    let mut peaks = vec![];
    for expr in [
        "tally_steps(100,0)",
        "tally_steps(100000,0)",
        "squares(100)",
        "squares(100000)",
        "down(100)",
        "down(1000)",
        "down(10000)",
        ">/#17[1..1000](_)",
        ">/#500[1..1000](_)",
    ] {
        let script = format!("{DEFS}eval-seq int result = {expr}\n");
        reset_slot_peak();
        let base = alloc::live_bytes();
        alloc::reset_peak();
        let log = ok(&script);
        assert!(!log.contains("STOPPED"));
        let slots = slot_peak();
        peaks.push(slots);
        println!(
            "{expr} slots={slots} bytes={}",
            alloc::peak_bytes().saturating_sub(base)
        )
    }
    assert_eq!(peaks[0], peaks[1]);
    assert_eq!(peaks[2], peaks[3]);
    assert!(peaks[4] < peaks[5] && peaks[5] < peaks[6] && peaks[7] < peaks[8]);
}

#[test]
fn default_hook_boundary_and_custom_reset() {
    let script = "macro child = solve-leaf
macro h = set search.answer = +/[1..65535](1)
eval-seq split 1 recurse child after h
registers
macro h = set search.answer = +/[1..65536](1)
eval-seq split 1 recurse child after h
set-hook-fuel 65537
eval-seq split 1 recurse child after h
registers
set-hook-fuel default
eval-seq split 1 recurse child after h
";
    let log = run(script);
    assert_eq!(
        log.matches("Hook exceeded 65536 operations").count(),
        2,
        "{log}"
    );
    assert!(log.contains(r#""answer":65535"#) && log.contains(r#""answer":65536"#));
}

#[test]
fn static_cycles_and_dynamic_calls_have_different_outcomes() {
    let log=run("macro a = b\nmacro b = a\neval-seq normalize a\nset-fuel 33 128\neval-seq a\neval-seq set search.ok = 1\nregisters\n");
    assert!(
        log.contains("Cyclic normalization macro")
            && log.contains("control_fuel")
            && log.contains(r#""ok":1"#),
        "{log}"
    );
    let script = format!(
        "set-fuel 20000 262144\neval-seq normalize {}compact\n",
        "fixpoint ".repeat(5000)
    );
    let log = ok(&script);
    assert!(log.contains(r#""verdict":"UNSAT""#), "{log}");
}

#[test]
fn shared_arithmetic_errors_and_laziness() {
    let defs = "fn bad(x) = x ? 7 : 1/0\nmacro child = solve-leaf\n";
    for expr in ["bad(0)", "bad(1)"] {
        for call in [
            format!("eval-seq set scratch[0] = {expr}"),
            format!("eval-seq probe {{ set scratch[0] = {expr} }}"),
            format!("macro h = set scratch[0] = {expr}\neval-seq split 1 recurse child after h"),
        ] {
            let log = run(&format!("{defs}{call}\n"));
            assert_eq!(log.contains("division by zero"), expr == "bad(0)", "{log}");
            assert_eq!(
                log.contains(r#""event":"error""#),
                expr == "bad(0)",
                "{log}"
            );
        }
    }
}

#[test]
fn scale_formula_and_policy_independently() {
    for n in [4, 1000, 10000] {
        let cnf = format!("p cnf {n} 1\n1 {n} 0\n");
        for depth in [100, 1000] {
            let script = format!("{DEFS}eval-seq int x = down({depth})\n");
            reset_slot_peak();
            let base = alloc::live_bytes();
            alloc::reset_peak();
            let log = run_on(&cnf, &script);
            assert!(!log.contains(r#""event":"error""#));
            println!(
                "n={n} depth={depth} slots={} bytes={}",
                slot_peak(),
                alloc::peak_bytes().saturating_sub(base)
            );
            assert_eq!(slot_peak(), 4 * (depth as usize).next_power_of_two() + 8);
        }
    }
    for n in [100, 1000, 10000] {
        let script = format!(
            "fn wide(x) = {}x\neval-seq int y = wide(1)\n",
            "1+".repeat(n)
        );
        reset_slot_peak();
        let base = alloc::live_bytes();
        alloc::reset_peak();
        ok(&script);
        println!(
            "terms={n} slots={} bytes={}",
            slot_peak(),
            alloc::peak_bytes().saturating_sub(base)
        );
    }
}

#[test]
fn hostile_rank_and_nested_keys_obey_one_limit() {
    let log=run("set-live-slots 64\neval-seq try int x = >/#1000000000[1..100]([_,>/#30[1..30]([_,_])]) else set search.bad = 1\neval-seq set search.ok = 1\nregisters\n");
    assert!(
        log.contains("storage requested")
            && !log.contains(r#""bad":1"#)
            && log.contains(r#""ok":1"#),
        "{log}"
    );
}

#[test]
fn pure_ticks_match_after_wrapper_costs() {
    let log = ok("fn pure(x) = x == 0 ? +/[1..3](_*_) : 1 + pure(x-1)
macro child = solve-leaf
macro h = set scratch[0] = pure(20)
macro empty = set scratch[0] = 0
eval-seq h
eval-seq empty
eval-seq probe { h }
eval-seq probe { empty }
eval-seq split 1 recurse child after h
eval-seq split 1 recurse child after empty
");
    let costs: Vec<u64> = log
        .lines()
        .filter(|s| s.starts_with(r#"{"event":"eval_seq""#))
        .map(|s| {
            s.split_once(r#""total_cost":"#)
                .unwrap()
                .1
                .split(',')
                .next()
                .unwrap()
                .parse()
                .unwrap()
        })
        .collect();
    assert_eq!(costs.len(), 6);
    let intrinsic = costs[0] - costs[1];
    assert_eq!(intrinsic, 109);
    assert_eq!(costs[2] - costs[3], intrinsic);
    assert_eq!(costs[4] - costs[5], 2 * intrinsic);
}

#[test]
fn storage_refusals_are_atomic_and_recoverable() {
    for command in [
        "set scratch[1024] = 1".to_owned(),
        "set table.large[1024] = 1".to_owned(),
        format!("normalize {}compact", "fixpoint ".repeat(80)),
        format!("if {}is_horn == 1 then noop", "not ".repeat(600)),
        "probe { int x = down(10) }".to_owned(),
    ] {
        let log=run(&format!("{DEFS}set-live-slots 64\neval-seq try {{ {command} }} else set search.bad = 1\neval-seq set search.ok = 1\nregisters\n"));
        assert!(
            log.contains("storage requested")
                && log.contains(r#""ok":1"#)
                && !log.contains(r#""bad":1"#),
            "{command}: {log}"
        );
    }
}

#[test]
fn frozen_tables_and_hook_writes_share_the_return_budget() {
    let script = "macro child = solve-leaf
macro h = { set search.bad = 1 ; set table.x[0] = 9 }
set-live-slots 60
eval-seq set table.x[1023] = 7 ; split 1 recurse child after h
registers
set-live-slots default
eval-seq set search.ok = 1
registers
";
    let log = run(script);
    assert!(
        log.contains("storage requested")
            && !log.contains(r#""bad":1"#)
            && log.contains(r#""ok":1"#),
        "{log}"
    );
}

#[test]
fn session_definitions_share_one_source_pool() {
    let mut script = "macro keep = set search.kept = 7\n".to_owned();
    let body = "x".repeat(950_000);
    for i in 0..8 {
        script.push_str(&format!("macro fill{i} = {body}\n"));
    }
    script.push_str(&format!("macro keep = {body}\neval-seq keep\nregisters\n"));
    let log = run(&script);
    assert!(
        log.contains("Policy storage requested") && log.contains(r#""kept":7"#),
        "{}",
        &log[log.len().saturating_sub(500)..]
    );
}

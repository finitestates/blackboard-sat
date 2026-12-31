//! Pilot one-liners, recursive dispatch, active reductions and batch outcomes.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::{fs, process::Command};

const SAT: &str = "p cnf 4 3\n1 2 3 0\n-1 -2 4 0\n-4 2 -3 0\n";
const EO: &str = "p cnf 3 4\n1 2 3 0\n-1 -2 0\n-1 -3 0\n-2 -3 0\n";
const TARGET: &str = "t0 ; n<=14 ? leaf : solve-2sat || @tightest-eo |> choicesplit _ -> rec || split {max_active(v, pos(v)*neg(v))} -> rec";

fn unsat() -> String {
    let mut s = String::from("p cnf 5 32\n");
    for mask in 0..32 {
        for v in 1..=5 {
            let lit = if mask & (1 << (v - 1)) == 0 { v } else { -v };
            s.push_str(&format!("{lit} "));
        }
        s.push_str("0\n");
    }
    s
}

fn run(cnf: &str, script: &str) -> String {
    let mut out = vec![];
    run_pilot_io(
        Formula::parse_dimacs(cnf).unwrap(),
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        script.as_bytes(),
        &mut out,
    );
    String::from_utf8(out).unwrap()
}

fn ok(cnf: &str, script: &str) -> String {
    let log = run(cnf, script);
    assert!(!log.contains(r#""event":"error""#), "{script}\n{log}");
    log
}

fn cost(log: &str) -> u64 {
    log.split_once(r#""total_cost":"#)
        .unwrap()
        .1
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn recursion_and_precedence() {
    for policy in [
        TARGET,
        "t0 ; n<=2 ? leaf : split @top-var -> rec",
        "t0 ; n<=2 ? leaf : solve-2sat || split @top-var",
        "n<=2 ? leaf : m2>0 ? solve-2sat || split @top-var -> rec : split @top-var -> rec",
        "n<=2 ? leaf : solve-2sat || @tightest-eo |> choicesplit _ || split {argmax(v,pos(v)*neg(v))}",
        "n<=2 ? n==2 ? leaf : leaf : split {max_active(v, pos(v)*neg(v))} -> rec",
        "n<=2 ? leaf : cubesplit @split:sp-tau4 -> rec",
        "f", "g(2)",
    ] {
        let script = format!("macro f = n<=2 ? leaf : split @top-var -> rec\nmacro g(K) = n<=K ? leaf : split @top-var\neval-seq --model {policy}\n");
        let sat=ok(SAT,&format!("{script}verify-model\n"));
        assert!(sat.contains(r#""message":"verified""#),"{sat}");
        if policy == "g(2)" {assert!(sat.contains("recurse g(2)"));}
        let log = ok(&unsat(),&script);
        assert!(log.contains(r#""verdict":"UNSAT""#),"{policy}\n{log}");
    }
}

#[test]
fn aliases_and_macro_priority() {
    let short = ok(SAT, "eval-seq t0 ; leaf");
    assert_eq!(
        cost(&short),
        cost(&ok(SAT, "eval-seq pass t0 ; solve-leaf"))
    );
    let log = ok(SAT,"macro t0 = noop\nmacro leaf = noop\nmacro rec = solve-leaf\neval-seq t0 ; leaf ; split 1 -> rec");
    assert!(
        log.contains("split 1 recurse rec") && !log.contains("pass:t0"),
        "{log}"
    );
    let log = ok(SAT,"macro child = leaf\neval-seq solve-2sat || { int x = 1 | 2 ; if x == 3 then cubesplit 1 | -1 recurse child }");
    assert!(log.contains("cubesplit 1 | -1 recurse child"), "{log}");
    let log = ok(SAT, "eval-seq if n != 1 then solve-2sat || split 0 || leaf");
    assert!(log.contains(r#""verdict":"SAT""#));
}

#[test]
fn errors_do_not_fall_through() {
    for policy in [
        "n>0 ? leaf",
        "n>0 ? : leaf",
        "leaf ||",
        "|| leaf",
        "1 |>",
        "noop ||| leaf",
        "bad || leaf",
        "int _ = 1",
        "for _ = active do noop",
        "split @top-var ->",
        "n>0 ? leaf : split {argmax(v,)}",
        "n>0 ? leaf : int x = argmin(v, v+)",
        "n>0 ? leaf : split {argmax(v, pos(v])}",
        "split 1 -> __root__",
    ] {
        let log = run(SAT, &format!("eval-seq {policy}"));
        assert!(log.contains(r#""event":"error""#), "{policy}\n{log}");
    }
}

#[test]
fn scoped_topics_and_recovery() {
    let policy = "eval-seq @tightest-eo |> choicesplit _ -> rec || split @top-var -> rec";
    assert!(ok(EO, policy).contains("choicesplit 1 2 3 recurse"));
    assert!(ok(SAT, policy).contains("split 2 recurse"));
    assert!(
        ok(EO, "eval-seq choicesplit @tightest-eo || split @top-var")
            .contains("choicesplit 1 2 3 recurse")
    );
    ok(SAT, "eval-seq let _ = 1 ; @tightest-eo |> { if active _ then bad } ; if active _ then leaf else bad");
    let log = ok(SAT,"macro f = leaf\neval-seq let _ = 3 ; 1 |> { 2 |> noop ; set search.x = var(_) } ; @tightest-eo |> choicesplit _ || split _ -> f\nregisters");
    assert!(
        log.contains("split 3 recurse f") && log.contains(r#""x":1"#),
        "{log}"
    );
    assert!(run(SAT, "eval-seq 1 |> noop ; split _").contains("Invalid literal: _"));
}

#[test]
fn reductions_share_table_order_and_preserve_locals() {
    for (max, min) in [
        ("argmax", "argmin"),
        ("argmax_active", "argmin_active"),
        ("max_active", "min_active"),
    ] {
        let script = format!("eval-seq for v = active do set table.s[v] = var_pos_deg(v)*var_neg_deg(v) ; int v = 99 ; int pos = 5 ; int x = {max}(v,pos(v)*neg(v)) ; int y = {min}(v,pos(v)*neg(v)) ; if x!=argmax_active(s) or y!=argmin_active(s) or x!=2 or y!=1 or v!=99 or pos!=5 then bad ; if {min}(v,-v)!=4 or {max}(v,-v)!=1 or {max}(i,{min}(j,j-i))!=1 or bdeg(1)!=var_bin_deg(1) then bad ; leaf");
        assert!(ok(SAT, &script).contains(r#""verdict":"SAT""#));
    }
    ok(
        "p cnf 4 0\n",
        "eval-seq int x = argmax(v,v) ; if x!=0 then bad ; leaf",
    );
}

#[test]
fn reductions_stop_and_audit() {
    for limit in ["set-fuel 100 2", "cutoff-cost 20"] {
        let log = ok(
            SAT,
            &format!("{limit}\neval-seq split {{max_active(v,pos(v)*neg(v))}} || leaf\naudit-work"),
        );
        assert!(log.contains("STOPPED") || log.contains("CUTOFF"), "{log}");
        assert!(log.contains(r#""consistent":true"#));
    }
}

#[test]
fn anonymous_checkpoint_replay() {
    let f = unsat();
    let policy = "eval-seq n<=1 ? leaf : split @top-var";
    let full = cost(&ok(&f, policy));
    let path = std::env::temp_dir().join(format!("v46-{}.cp", std::process::id()));
    let prefix = ok(
        &f,
        &format!(
            "cutoff-cost {}\n{policy}\ncheckpoint c\nsave-checkpoint c {}",
            full / 2,
            path.display()
        ),
    );
    assert!(prefix.contains("CUTOFF"));
    let log = ok(
        &f,
        &format!(
            "load-checkpoint c {}\nresume c 100000\naudit-work",
            path.display()
        ),
    );
    fs::remove_file(path).unwrap();
    assert!(
        log.contains(r#""verdict":"UNSAT""#) && log.contains(r#""consistent":true"#),
        "{log}"
    );
    assert_eq!(cost(&log), full);
}

#[test]
fn batch_exit_codes() {
    let dir = std::env::temp_dir().join(format!("pilot-v46-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("sat.cnf"), SAT).unwrap();
    fs::write(dir.join("unsat.cnf"), unsat()).unwrap();
    fs::write(dir.join("go.pilot"), "macro f = leaf\neval-seq f").unwrap();
    fs::write(dir.join("bad.pilot"), "bad\neval-seq leaf\nquit\n").unwrap();
    fs::write(dir.join("none.pilot"), "status").unwrap();
    for json in [false, true] {
        for (args, expected) in [
            (vec!["sat.cnf", "-e", TARGET], 10),
            (vec!["unsat.cnf", "--pilot-eval", TARGET], 20),
            (vec!["sat.cnf", "--cutoff", "1", "-e", "leaf"], 0),
            (vec!["sat.cnf", "-e", "???"], 2),
            (vec!["sat.cnf", "--pilot-file", "go.pilot"], 10),
            (vec!["sat.cnf", "--pilot-file", "bad.pilot"], 2),
            (vec!["sat.cnf", "--pilot-file", "none.pilot"], 0),
            (vec!["sat.cnf", "--pilot-file", "missing"], 2),
            (vec!["sat.cnf", "--pilot-file", "go.pilot", "-e", "leaf"], 2),
        ] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_blackboard_sat"));
            cmd.current_dir(&dir).args(&args);
            if json {
                cmd.arg("--json");
            }
            let output = cmd.output().unwrap();
            assert_eq!(output.status.code(), Some(expected), "{args:?}: {output:?}");
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

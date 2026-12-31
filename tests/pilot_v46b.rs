//! Pilot one-liners, recursive dispatch, active reductions and batch outcomes.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::{fs, process::Command};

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
const SAT: &str = "p cnf 4 4\n1 2 3 0\n-1 -2 4 0\n-4 2 -3 0\n1 -4 0\n";
const POLICY:&str="t0 ; n<=14 ? leaf : solve-2sat || choicesplit @tightest-eo || split >/(bdeg(_)>0 ? pos(_)*neg(_) : -1)";
#[test]
fn active_and_table_agree() {
    let log = ok(
        SAT,
        "eval-seq int total = 0 ; \
            int positives = 0 ; \
            int hits = 0 ; \
            int binary = 0 ; \
            for v = active do { set table.s[v] = pos(v)*neg(v) ; \
            set total = total+pos(v)+neg(v) ; \
            set positives = positives+pos(v) ; \
            set hits = hits+(pos(v)>=2) ; \
            set binary = binary+(bdeg(v)>0) } ; \
            set search.check = (>/(pos(_)*neg(_))==argmax(v,pos(v)*neg(v))) & \
            (>/(pos(_)*neg(_))==argmax_active(s)) & \
            (</(pos(_)*neg(_))==argmin(v,pos(v)*neg(v))) & \
            (</(pos(_)*neg(_))==argmin_active(s)) & \
            (+/(pos(_))==positives) & \
            (+/(v,pos(v)+neg(v))==total) & \
            (#/(bdeg(_)>0)==binary) & \
            (count(v,pos(v)>=2)==hits) & \
            (#/(0)==0) & \
            (sum(s,1,num_vars)==sum(v,pos(v)*neg(v))) & \
            (>/(i, </(j,j-i))==1) & \
            (>/(bdeg(_)>0 ? pos(_)*neg(_) : -1)==1) & \
            (sum_active(i,i)==10) & \
            (cnt(i,i>1)==3) & \
            (+/(_ + +/(_))==50) ; \
            leaf\n\
            registers\n\
            audit-work",
    );
    assert!(
        log.contains(r#""check":1"#) && log.contains(r#""consistent":true"#),
        "{log}"
    );
}

#[test]
fn iverson_and_ternaries() {
    let log = ok(
        SAT,
        "eval-seq int a = 1 ? 42 : 1 / 0 ; \
            int b = 0 ? 1 / 0 : 7 ; \
            set search.check = (a==42) & \
            (b==7) & \
            ((2<3)==1) & \
            ((3<2)==0) & \
            (!0==1) & \
            (!5==0) & \
            (!(2==3)==1) & \
            (2<<1==4) & \
            (8>>2==2) & \
            (0?0:1?1:0) & \
            (2!=3) & \
            (2<=2) ; \
            leaf\n\
            registers",
    );
    assert!(log.contains(r#""check":1"#), "{log}");
    for bad in [
        "_",
        "+/(_) + _",
        ">/(1,2)",
        "1/0",
        "+/ (9223372036854775807)",
    ] {
        assert!(
            run(SAT, &format!("eval-seq int x = {bad}")).contains(r#""event":"error""#),
            "{bad}"
        );
    }
}
// Both polarities occur in every variable's neighborhood. The root survives
// t0, exceeds the leaf threshold, and offers neither 2-SAT nor an EO split.
fn large(contradiction: bool) -> String {
    let mut cnf = format!("p cnf 16 {}\n", if contradiction { 64 } else { 32 });
    for i in 0..16 {
        for sign in [1, -1] {
            for offset in [0, 1, 3] {
                cnf.push_str(&format!("{} ", sign * ((i + offset) % 16 + 1)));
            }
            cnf.push_str("0\n");
        }
    }
    if contradiction {
        cnf.push_str(unsat().split_once('\n').unwrap().1)
    }
    cnf
}

#[test]
fn splits_and_batch() {
    for (cnf, code) in [(SAT, 10), (unsat().as_str(), 20)] {
        let path = std::env::temp_dir().join(format!("v46b-{}.cnf", std::process::id()));
        let large = large(code == 20);
        fs::write(&path, &large).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_blackboard_sat"))
            .arg(&path)
            .args(["-e", POLICY])
            .output()
            .unwrap();
        let script = path.with_extension("pilot");
        fs::write(
            &script,
            "fn jw(v) = pos(v)*neg(v) + 4*bdeg(v)\neval-seq t0 ; n<=14 ? leaf : split >/(jw(_))",
        )
        .unwrap();
        let batch = Command::new(env!("CARGO_BIN_EXE_blackboard_sat"))
            .arg(&path)
            .arg("--pilot-file")
            .arg(&script)
            .output()
            .unwrap();
        fs::remove_file(script).unwrap();
        assert_eq!(batch.status.code(), Some(code), "{batch:?}");
        fs::remove_file(path).unwrap();
        assert_eq!(output.status.code(), Some(code), "{output:?}");
        for policy in [
            POLICY,
            "n<=2 ? leaf : split argmax(v, pos(v) * neg(v))",
            "split (0) || leaf",
            "t0 ; n<=2 ? leaf : split >/(jw(_))",
            "n<=2 ? leaf : split >/(bdeg(_)>0 ? pos(_)*neg(_) : -1)",
        ] {
            let verify = if code == 10 { "verify-model" } else { "" };
            let log = ok(
                if policy == POLICY { &large } else { cnf },
                &format!(
                    "fn jw(v) = pos(v)*neg(v) + 4*bdeg(v)\neval-seq --model {policy}\n{verify}"
                ),
            );
            if policy == POLICY {
                assert!(log.contains("split 1 recurse"), "{log}");
            }
            assert!(
                log.contains(if code == 10 {
                    r#""message":"verified""#
                } else {
                    r#""verdict":"UNSAT""#
                }),
                "{log}"
            );
        }
    }
    for policy in [
        "let p = 2 ; split -p",
        "2 |> split -_",
        "split -argmax(v, pos(v))",
        "split (1 + 1)",
        "split 1 ? 2 : 0",
    ] {
        ok(
            SAT,
            &format!("macro finish = leaf\neval-seq {policy} -> finish"),
        );
    }
}

#[test]
fn functions_and_errors() {
    let log = ok(
        SAT,
        "fn twice(x) = x+x\n\
            fn answer() = twice(21)\n\
            fns\n\
            eval-seq int x = 9 ; \
            repeat twice(1) do set x = x+1 ; \
            for i = 1..twice(1) do set x = x+i ; \
            if twice(2)!=4 then bad ; set search.result = answer()+x ; \
            leaf\n\
            registers",
    );
    assert!(
        log.contains(r#""result":56"#) && log.contains(r#""definitions":["answer()"#),
        "{log}"
    );
    for (script, why) in [
        ("fn pos(v) = v", "reserved"),
        ("fn f(a,a) = a", "distinct"),
        ("fn f(x) = x+", "integer"),
        ("fn f(x) = f(x)\neval-seq int y = f(1)", "depth exceeds 24"),
        ("fn f(x) = x\neval-seq int y = f()", "expects 1"),
        ("fn f(x) = x+caller", "Unknown integer"),
    ] {
        let log = run(SAT, script);
        assert!(
            log.contains(r#""event":"error""#) && log.contains(why),
            "{log}"
        );
    }
}

#[test]
fn fuel_interrupts_reductions_and_calls() {
    for expr in ["+/(pos(_))", "bump(bump(bump(1)))"] {
        let log = ok(
            SAT,
            &format!(
                "fn bump(x) = x+1\nset-fuel 100 2\neval-seq int x = {expr} ; leaf\naudit-work"
            ),
        );
        assert!(
            log.contains("STOPPED") && log.contains(r#""consistent":true"#),
            "{log}"
        );
    }
}

#[test]
fn hooks_redefine_and_audit() {
    let f = unsat();
    let log = ok(
        &f,
        "fn bump(x) = x+1\n\
            macro markit = set search.calls = bump(get(search.calls))\n\
            macro go = n<=2 ? leaf : split @top-var after markit\n\
            eval-seq go\n\
            registers\n\
            audit-work\n\
            macro markit = set search.calls = 99\n\
            eval-seq go\n\
            registers\n\
            audit-work",
    );
    assert!(
        log.contains(r#""calls":14"#)
            && log.contains(r#""calls":99"#)
            && log.matches(r#""consistent":true"#).count() == 2,
        "{log}"
    );
}

#[test]
fn resume_uses_saved_function() {
    let f = unsat();
    let script = "fn score(v) = v+1\neval-seq n<=1 ? leaf : split >/(score(_))";
    let full = cost(&ok(&f, script));
    let path = std::env::temp_dir().join(format!("v46b-{}.cp", std::process::id()));
    let log = ok(
        &f,
        &format!(
            "cutoff-cost {}\n\
            {script}\n\
            checkpoint c\n\
            save-checkpoint c {}\n\
            fn score(v) = 1/0\n\
            resume c 100000",
            full / 2,
            path.display()
        ),
    );
    assert!(log.contains("UNSAT"), "{log}");
    let log = ok(
        &f,
        &format!(
            "load-checkpoint c {}\nresume c 100000\naudit-work",
            path.display()
        ),
    );
    fs::remove_file(path).unwrap();
    assert!(
        log.contains("UNSAT") && log.contains(r#""consistent":true"#),
        "{log}"
    );
    assert_eq!(cost(&log), full);
}

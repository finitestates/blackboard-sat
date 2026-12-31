//! Virtual reduction domains, filters, folds and ranked selection.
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

const SAT: &str = "p cnf 4 4\n1 2 3 0\n-1 -2 4 0\n-4 2 -3 0\n1 -4 0\n";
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

const DEFS: &str = "fn p(l) = +/[occ(l)](1024 >> min(10, clause_len(_)))\nfn jw(v) = p(v) + p(-v)";
const POLICY: &str = "t0 ; n<=14 ? leaf : solve-2sat || choicesplit @tightest-eo || split >/(bdeg(_)>0 => [jw(_), bdeg(_)]) || split >/(jw(_))";

fn check(cnf: &str, expr: &str, expected: i64) {
    let script =
        format!("eval-seq set search.matched = (({expr}) == ({expected})) ; leaf\nregisters");
    let log = ok(cnf, &script);
    assert!(log.contains(r#""matched":1"#), "{script}\n{log}");
}

#[test]
fn jw_and_batch() {
    for (cnf, exit) in [(large(false), 10), (large(true), 20)] {
        let verify = if exit == 10 { "\nverify-model" } else { "" };
        let script = format!("{DEFS}\neval-seq --model {POLICY}{verify}");
        let log = ok(&cnf, &script);
        assert!(log.contains("split 1 recurse"), "{log}");
        assert!(
            log.contains(if exit == 10 {
                r#""message":"verified""#
            } else {
                r#""verdict":"UNSAT""#
            }),
            "{log}"
        );
        let dir = std::env::temp_dir().join(format!("v46c-{}-{exit}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("f.cnf"), cnf).unwrap();
        fs::write(dir.join("jw.pilot"), script).unwrap();
        // -e accepts a single policy. Domain arguments see the outer topic.
        let inline=POLICY.replace("jw(_)","(+/[occ(_)](1024 >> min(10,clause_len(_))) + +/[occ(-_)](1024 >> min(10,clause_len(_))))");
        for args in [["--pilot-file", "jw.pilot"], ["-e", inline.as_str()]] {
            let out = Command::new(env!("CARGO_BIN_EXE_blackboard_sat"))
                .current_dir(&dir)
                .arg("f.cnf")
                .args(args)
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(exit), "{out:?}");
        }
        fs::remove_dir_all(dir).unwrap();
    }
    // +1 occurs in a binary and a ternary, -1 in a ternary.
    let log = ok(
        SAT,
        &format!(
            "{DEFS}\n\
            macro done = leaf\n\
            eval-seq set search.score = jw(1) ; \
            split >/(bdeg(_)>0 => [jw(_), bdeg(_)]) -> done || leaf\n\
            registers"
        ),
    );
    assert!(log.contains(r#""score":512"#), "{log}");
}

#[test]
fn domains_and_shadowing() {
    for (expr, value) in [
        ("+/[active](_)", 10),
        ("+/[clauses](clause_len(_))", 11),
        ("+/[clauses](#/[clause(_)](1))", 11),
        ("#/[clause(0)](lit_sign(_) > 0)", 3),
        ("+/[clause(1)](_)", 1),
        ("#/[occ(1)](clause_len(_)==2)", 1),
        ("#/[occ(-1)](clause_len(_)==2)", 0),
        ("+/[occ(1)](+/[occ(-1)](1))", 2),
        ("+/[1..10](_*_)", 385),
        ("+/[5..2](1/0)", 0),
        ("+/[1..3](+/[1.._](_) + _)", 16),
        ("sum[1..3](i, sum[1..i](i,i) + i)", 16),
        ("+/[1..+/[1..3](_)](_)", 21),
        (">/[clauses](1)", 0),
        ("</[clause(1)](_)", -2),
        (">>/[-5..-2](_)", -2),
        ("<</[3..6](_)", 3),
    ] {
        check(SAT, expr, value)
    }
    check(
        "p cnf 4 3\n1 0\n-1 2 0\n-2 3 4 0\n",
        "+/[clauses](clause_len(_))",
        5,
    );
}

#[test]
fn hooks_and_probes() {
    let log = ok(
        SAT,
        "macro done = leaf\n\
            macro h = set search.total = +/[1..10](_*_)\n\
            eval-seq probe { set scratch[0] = +/[1..3](_) } ; \
            set search.probed = scratch[0] ; \
            split 1 -> done after h\n\
            registers\n\
            audit-work",
    );
    assert!(
        log.contains(r#""total":385"#)
            && log.contains(r#""probed":6"#)
            && log.contains(r#""consistent":true"#),
        "{log}"
    );
    for domain in ["active", "clauses", "occ(1)", "clause(0)"] {
        let log = run(
            SAT,
            &format!(
                "macro done = leaf\n\
            macro h = set search.x = +/[{domain}](1)\n\
            eval-seq split 1 -> done after h"
            ),
        );
        assert!(log.contains("unavailable in Hook"), "{log}");
    }
}

#[test]
fn filters_empty_and_boolean() {
    let no_binary = large(false);
    check(&no_binary, ">/(bdeg(_)>0 => pos(_)*neg(_))", 0);
    let log = ok(
        &no_binary,
        "macro done = leaf\n\
            eval-seq split >/(bdeg(_)>0 => pos(_)*neg(_)) -> done || split @top-var -> done",
    );
    assert!(log.contains("split 1 recurse done"), "{log}");
    for op in [
        ">/", "</", "+/", "#/", ">>/", "<</", "&/", "|/", "all", "any",
    ] {
        check(
            SAT,
            &format!("{op}(0 => 1/0)"),
            i64::from(matches!(op, "&/" | "all")),
        );
    }
    for (expr, val) in [
        (">>/(bdeg(_))==bdeg(>/(bdeg(_)))", 1),
        ("<</(pos(_))==pos(</(pos(_)))", 1),
        ("&/[1..10](_ < 3 ? 1 : (_ == 3 ? 0 : 1 / 0))", 0),
        ("|/[1..10](_ == 2 ? 1 : (_ > 2 ? 1 / 0 : 0))", 1),
        ("all[1..5](_ > 0)", 1),
        (
            "any[clauses](clause_len(_) == 2)==|/[clauses](clause_len(_) == 2)",
            1,
        ),
        ("cnt[1..8](i, i>3 => i%2)", 2),
        ("+/[0..4](_!=0 => 12/_)", 25),
        ("all(0 => 0)", 1),
        ("any(0 => 1)", 0),
        (">>/(0 => 99)", 0),
    ] {
        check(SAT, expr, val)
    }
    for guard in [
        "|/(bdeg(_)>0) == 1",
        "all[1..5](_ > 0)==1",
        ">>/[1..5](_)==5",
        ">/#2[1..5](_>1 => [_, -_])==4",
    ] {
        let log = ok(SAT, &format!("eval-seq if {guard} then leaf || noop"));
        assert!(log.contains(r#""verdict":"SAT""#), "{log}");
    }
}

#[test]
fn tuples_and_ranks() {
    for (expr, val) in [
        (">/([bdeg(_),pos(_)*neg(_),-_])", 1),
        (">/([_,1/0])", 4),
        ("</([-_,1/0])", 4),
        (">/([_%2,_,1/0])", 3),
        ("</([0,0,-_])", 4),
        (">/[1..6]([_/3, _%2, -_])", 6),
        (">/#1(v,v)", 4),
        (">/#2(v,v)", 3),
        (">/#9(v,v)", 0),
        ("</#2[1..5](_)", 2),
        (">/#16[1..16](0)", 16),
        ("argmax#2[1..5](v, v>1 => [v%2,-v])", 5),
        ("argmin#2[1..4]([0,0])", 2),
        (">/#2[clauses](clause_len(_))", 1),
        ("</#2[clause(1)](1)", -2),
        (">/#3[1..5](_%2==0 => _)", 0),
        (">/([0,0,0,0,0,0,0,_])", 4),
    ] {
        check(SAT, expr, val)
    }
    for (cnf, verdict) in [(SAT, "SAT"), (&*unsat(), "UNSAT")] {
        let log = ok(
            cnf,
            "eval-seq n<=2 ? leaf : split >/#2(pos(_)*neg(_)) || split @top-var",
        );
        assert!(log.contains(&format!(r#""verdict":"{verdict}""#)), "{log}");
    }
    let log = ok(
        SAT,
        "macro done = leaf\neval-seq split >/#2[clauses](clause_len(_)) -> done",
    );
    assert!(log.contains("split 1 recurse done"), "{log}");
}

#[test]
fn diagnostics() {
    for (expr, msg) in [
        ("+/[occ(0)](1)", "Occurrence literal out of range"),
        ("+/[occ(-5)](1)", "Occurrence literal out of range"),
        ("+/[clause(9999)](1)", "Clause ID out of range"),
        ("+/[clause(-1)](1)", "Clause ID out of range"),
        ("+/[1..70000](1)", "Reduction range exceeds 65536 elements"),
        ("+/[-1..9223372036854775807](1)", "Reduction range exceeds"),
        ("+/[foo](1)", "Unknown reduction domain"),
        (">/#0(_)", "Reduction rank must be in 1..=16"),
        ("</#17(_)", "Reduction rank must be in 1..=16"),
        ("+/#2(_)", "Ranked selection"),
        (">/([])", "1..=8"),
        (">/([1,2,3,4,5,6,7,8,9])", "1..=8"),
        (">/#2([_,1/0])", "division by zero"),
        ("+/[1..2](9223372036854775807)", "overflow"),
    ] {
        let log = run(SAT, &format!("eval-seq int x = {expr}"));
        assert!(
            log.contains(r#""event":"error""#) && log.contains(msg),
            "{expr}\n{log}"
        );
    }
    for op in ["+/", "#/", ">>/", "<</", "&/", "|/", "all", "any"] {
        let log = run(SAT, &format!("eval-seq int x = {op}([_,0])"));
        assert!(log.contains("Lexicographic tuples are only valid"), "{log}");
    }
    for name in ["all", "any"] {
        assert!(run(SAT, &format!("fn {name}(x) = x")).contains("reserved"));
    }
}

#[test]
fn nested_fuel_and_cutoff() {
    for limit in ["set-fuel 100 3", "cutoff-cost 3"] {
        let log = ok(
            SAT,
            &format!("{limit}\neval-seq int x = +/[clauses](#/[clause(_)](1)) ; leaf\naudit-work"),
        );
        assert!(log.contains("STOPPED") || log.contains("CUTOFF"), "{log}");
        assert!(log.contains(r#""consistent":true"#), "{log}");
    }
}

#[test]
fn metering_counts_visits_and_only_reached_keys() {
    fn cost(expr: &str) -> u64 {
        let log = ok(
            SAT,
            &format!(
                "eval-seq int x = {expr} ; \
            leaf\n\
            audit-work"
            ),
        );
        assert!(log.contains(r#""consistent":true"#), "{log}");
        log.split_once(r#""total_cost":"#)
            .unwrap()
            .1
            .split(',')
            .next()
            .unwrap()
            .parse()
            .unwrap()
    }
    let base = cost("0");
    for (expr, ticks) in [
        ("+/[1..10](0 => 1/0)", 10),
        ("+/[10..5](1/0)", 0),
        ("|/[1..10](1)", 1),
        ("&/[1..10](0)", 1),
        (">/[1..10]([_,1/0])", 10),
        // All primary keys tie. The first element's secondary key is
        // computed once on the first tie and reused for every later tie.
        (">/[1..10]([1,-_])", 20),
        (">/#2[1..10]([_,-_])", 20),
        ("+/[1+0..10+0](1)", 12),
    ] {
        assert_eq!(cost(expr), base + ticks, "{expr}");
    }
}

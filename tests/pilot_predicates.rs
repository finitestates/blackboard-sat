//! Regression tests for compound boolean predicates (`and`, `or`, `not`, `!`, parentheses),
//! short-circuit selector billing, per-atom cutoffs, inline `else if`, and syntax validation.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

fn run_solo(input: &str, commands: &str) -> String {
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
        .unwrap_or_else(|| panic!("missing key {key} in {row}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn compound_boolean_precedence_negation_and_parentheses() {
    // 5-var chain: n=5, m=4, m2=4, has @top-cut-var = true (var 3), has @top-xor3 = false.
    let cnf = "p cnf 5 4\n1 2 0\n2 3 0\n3 4 0\n4 5 0\n";
    let cmds = "\
macro fin = solve-leaf
expand-seq if n == 5 or m == 99 and m2 == 99 then split 1 recurse fin else split 2 recurse fin
expand-seq if (n == 5 or m == 99) and m2 == 99 then split 1 recurse fin else split 2 recurse fin
expand-seq if n > 3 and m2 > 0 and not has @top-xor3 then split 1 recurse fin else split 2 recurse fin
expand-seq if !(n < 3 or has @top-xor3) and has @top-cut-var then split @top-cut-var recurse fin else split 2 recurse fin
expand-seq if not (n == 5 and !has @top-xor3) then split 1 recurse fin else split 2 recurse fin
";
    let log = run_solo(cnf, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let exps = events(&log, "expand_seq");
    assert_eq!(exps.len(), 5, "{log}");
    // Precedence: `and` binds tighter than `or`, so `T or (F and F)` == T.
    assert!(
        exps[0].contains("split 1 recurse fin"),
        "precedence: {}",
        exps[0]
    );
    // Parentheses override precedence: `(T or F) and F` == F.
    assert!(
        exps[1].contains("split 2 recurse fin"),
        "parens: {}",
        exps[1]
    );
    // `and` + `not has`
    assert!(
        exps[2].contains("split 1 recurse fin"),
        "and+not has: {}",
        exps[2]
    );
    // `!(...) and has @top-cut-var` -> picks cut var 3
    assert!(
        exps[3].contains("split 3 recurse fin"),
        "neg parens + has: {}",
        exps[3]
    );
    // `not (T and !F)` == F
    assert!(
        exps[4].contains("split 2 recurse fin"),
        "not(and !has): {}",
        exps[4]
    );
}

#[test]
fn short_circuit_billing_and_cache_reuse_in_compound_predicates() {
    let cnf = "p cnf 5 4\n1 2 0\n2 3 0\n3 4 0\n4 5 0\n";
    let cmds = "\
macro fin = solve-leaf
expand-seq split @top-cut-var recurse fin
expand-seq if n < 0 and has @top-cut-var then split @top-cut-var recurse fin else pass t0
expand-seq if n > 0 or has @top-cut-var then pass t0 else split @top-cut-var recurse fin
expand-seq if n > 0 and has @top-cut-var then split @top-cut-var recurse fin else pass t0
";
    let log = run_solo(cnf, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let exps = events(&log, "expand_seq");
    let cut_cost = count(exps[0], "selector_cost");
    assert!(cut_cost > 0);
    // work-v5: `n < 0` / `n > 0` pay uniform scan+compare cost, while short-circuited RHS (`@top-cut-var`) is skipped!
    let and_sc = count(exps[1], "selector_cost");
    let or_sc = count(exps[2], "selector_cost");
    assert!(
        and_sc > 0 && and_sc < cut_cost,
        "and short-circuit should bill only LHS (got {and_sc} vs cut={cut_cost}): {}",
        exps[1]
    );
    assert!(
        or_sc > 0 && or_sc < cut_cost,
        "or short-circuit should bill only LHS (got {or_sc} vs cut={cut_cost}): {}",
        exps[2]
    );
    // Non-short-circuited `n > 0 and has @top-cut-var then split @top-cut-var` pays LHS + discovery + 1 cache hit (no double discovery).
    let both = count(exps[3], "selector_cost");
    assert!(
        both > cut_cost && both < cut_cost * 2,
        "compound has + split expected LHS + discovery + cache hit (both={both}, cut={cut_cost}): {}",
        exps[3]
    );
}

#[test]
fn per_atom_selector_cutoff_aborts_before_expensive_rhs_probe() {
    let cnf = "\
p cnf 6 10
1 2 3 0
-1 2 4 0
1 -2 5 0
-1 -2 6 0
2 3 4 0
-2 -3 5 0
3 4 6 0
-3 -4 -5 0
1 5 0
-4 6 0
";
    let cmds = "\
macro fin = solve-leaf
expand-seq split @top-var recurse fin
expand-seq split @split:sp-tau4 recurse fin
cutoff-selector 1
eval-seq if has @top-var and has @split:sp-tau4 then split @split:sp-tau4 recurse fin else pass t0
";
    let log = run_solo(cnf, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let exps = events(&log, "expand_seq");
    let var_cost = count(exps[0].split_once("\"@top-var#1\":").unwrap().1, "cost");
    let tau_cost = count(exps[1], "selector_cost");
    assert!(tau_cost > var_cost);

    let ev = events(&log, "eval_seq")[0];
    assert!(ev.contains(r#""verdict":"CUTOFF""#), "{ev}");
    assert!(ev.contains(r#""stop_reason":"selector_cutoff""#), "{ev}");
    // Must stop right after @top-var without ever probing @split:sp-tau4!
    assert_eq!(
        count(ev, "selector_cost"),
        var_cost,
        "cutoff did not short-circuit before rhs selector: {ev}"
    );
    assert_eq!(
        count(ev, "mem_cost"),
        0,
        "arm should not have run after cutoff: {ev}"
    );
}

#[test]
fn inline_else_if_chains_dispatch_cleanly_across_families() {
    // One-line multi-way dispatch using `else if` and compound predicates!
    let policy = "\
macro go = pass t0 ; if n <= 2 then solve-leaf else if has @top-cut-var and n >= 4 then split @top-cut-var recurse go else if has @top-xor3-miss then clausesplit @top-xor3-miss recurse go else if has @top-eq then eqsplit @top-eq recurse go else split @top-jw recurse go
eval-seq --model go
verify-model
";
    let cut_cnf = "\
p cnf 5 8
1 2 3 0
-1 2 3 0
1 -2 -3 0
-1 -2 0
4 5 -3 0
-4 5 -3 0
4 -5 3 0
-4 -5 0
";
    let xor_cnf = "p cnf 4 4\n1 2 3 0\n1 -2 -3 0\n-1 2 -3 0\n-1 -2 4 0\n";
    let bridge_cnf =
        "p cnf 5 8\n1 3 0\n-1 4 0\n2 3 0\n-2 4 0\n1 -3 5 0\n-2 4 -5 0\n-3 -4 5 0\n3 4 -5 0\n";
    for (name, cnf, expected) in [
        ("cut", cut_cnf, "split 3 recurse go"),
        ("xor", xor_cnf, "clausesplit -1 -2 3 recurse go"),
        ("bridge", bridge_cnf, "eqsplit 1 2 recurse go"),
    ] {
        let log = run_solo(cnf, policy);
        assert!(events(&log, "error").is_empty(), "{name}: {log}");
        let ev = events(&log, "eval_seq")[0];
        assert!(ev.contains(r#""verdict":"SAT""#), "{name}: {ev}");
        assert!(ev.contains(expected), "{name}: expected {expected} in {ev}");
        assert_eq!(count(ev, "native_calls"), 0, "{name}: {ev}");
        assert!(
            events(&log, "verify_model")[0].contains("verified"),
            "{name}: {log}"
        );
    }
}

#[test]
fn malformed_compound_predicates_fail_upfront_even_when_short_circuited() {
    let cnf = "p cnf 4 2\n1 2 3 0\n-1 -2 4 0\n";
    let cmds = "\
eval-seq if n < 0 and bogus_metric == 1 then pass t0
eval-seq if n > 0 or has @split:not-a-rule then pass t0
eval-seq if has -@top-var then pass t0
eval-seq if (n > 0 and m > 0 then pass t0
eval-seq if n > 0) then pass t0
eval-seq if n > 0 and then pass t0
eval-seq if n > 0 then if m > 0 then pass t0
eval-seq if n > 0 then pass t0 else pass t0 else pass t0
macro and = pass t0
macro or = pass t0
macro not = pass t0
";
    let log = run_solo(cnf, cmds);
    assert_eq!(events(&log, "error").len(), 11, "{log}");
    assert!(events(&log, "eval_seq").is_empty(), "{log}");
}

#[test]
fn bve_unit_fix_bve_shrink_and_size_metrics() {
    // Var 1 is already a unit literal (`1 0`) AND appears in clauses; var 2 has pos=1, neg=1 (shrink: 1<=2);
    // var 3 has pos=2, neg=2 (shrink: 4<=4); var 4 has pos=1, neg=0 (pure: 0<=1).
    let with_unit = "\
p cnf 5 6
1 0
1 2 3 0
-1 -2 5 0
2 3 4 0
-3 5 0
-3 -5 0
";
    let log = run_solo(
        with_unit,
        "\
expand-seq resolve @top-bve-var
expand-seq resolve @top-bve-shrink
expand-seq if lits > 0 and max_len == 3 and m4 == 0 and avg_len > 2.0 then pass t0 else noop
",
    );
    assert!(events(&log, "error").is_empty(), "{log}");
    let exps = events(&log, "expand_seq");
    // Must NEVER pick unit variable 1!
    assert!(
        !exps[0].contains("resolve 1"),
        "picked unit var 1: {}",
        exps[0]
    );
    assert!(
        !exps[1].contains("resolve 1"),
        "shrink picked unit var 1: {}",
        exps[1]
    );
    assert!(
        exps[2].contains("pass:t0"),
        "size metrics failed: {}",
        exps[2]
    );

    // Formula where every variable has pos=3, neg=3 (prod=9 > deg=6): @top-bve-shrink must be empty,
    // while @top-bve-var still returns a variable and m4 > 0 is detected.
    let dense = "\
p cnf 4 6
1 2 3 4 0
1 -2 3 -4 0
1 2 -3 -4 0
-1 -2 -3 4 0
-1 2 -3 4 0
-1 -2 3 -4 0
";
    let dlog = run_solo(
        dense,
        "\
expand-seq if m4 == 6 and max_len == 4 and !has @top-bve-shrink and has @top-bve-var then pass t0 else noop
",
    );
    assert!(events(&dlog, "error").is_empty(), "{dlog}");
    assert!(events(&dlog, "expand_seq")[0].contains("pass:t0"), "{dlog}");
}

#[test]
fn while_do_loops_fixpoint_bounds_and_errors() {
    // 4-var chain: peeling with `while m2 > 0 and has @top-bve-shrink do peel` shrinks cleanly and stops.
    let cnf = "p cnf 5 5\n1 2 0\n-1 3 0\n2 4 0\n-2 5 0\n3 4 5 0\n";
    let log = run_solo(
        cnf,
        "\
macro peel = resolve @top-bve-shrink ; pass t0
expand-seq while m2 > 0 and has @top-bve-shrink do peel
expand-seq while 1 m2 > 0 and has @top-bve-shrink do peel
expand-seq int i = 0 ; while i < 300 do set i = i + 1
",
    );
    assert_eq!(events(&log, "error").len(), 1, "{log}");
    let exps = events(&log, "expand_seq");
    assert_eq!(exps.len(), 2, "{log}");

    // Control-flow errors in `while` and reserved keywords.
    let err_log = run_solo(
        cnf,
        "\
eval-seq while 0 n > 0 do pass t0
eval-seq while 257 n > 0 do pass t0
eval-seq while n > 0 do missing_primitive
eval-seq while n > 0 pass t0
eval-seq noop extra
macro while = pass t0
macro do = pass t0
macro noop = pass t0
",
    );
    assert_eq!(events(&err_log, "error").len(), 8, "{err_log}");
    assert!(events(&err_log, "eval_seq").is_empty(), "{err_log}");
}

#[test]
fn sim_eq_selector_finds_cross_circuit_xor_equivalence_and_skips_random_3sat() {
    // Circuit A: z3 = x1 ^ x2 (direct 4-clause 3-XOR)
    // Circuit B: z7 = x1 ^ x2 via 4-NAND gates:
    //   t4 = !(x1 & x2)  ->  (4 -1 -2), (-4 1), (-4 2)  [wait: and2(1,2)=4, nand=-4]
    //   Let's encode:
    //     4 = 1 & 2       : (-4 1), (-4 2), (4 -1 -2)
    //     5 = 1 & -4      : (-5 1), (-5 -4), (5 -1 4)
    //     6 = 2 & -4      : (-6 2), (-6 -4), (6 -2 4)
    //     7 = -5 & -6     : (-7 -5), (-7 -6), (7 5 6)   -> 7 = !(1^2) = -(x1^x2)!
    //   So z3 (x1^x2) and z7 (-(x1^x2)) are exact complements across different encodings!
    let miter = "\
p cnf 7 16
-3 1 2 0
-3 -1 -2 0
3 -1 2 0
3 1 -2 0
-4 1 0
-4 2 0
4 -1 -2 0
-5 1 0
-5 -4 0
5 -1 4 0
-6 2 0
-6 -4 0
6 -2 4 0
-7 -5 0
-7 -6 0
7 5 6 0
";
    let log = run_solo(
        miter,
        "\
macro fin = pass t0 ; solve-leaf
expand-seq eqsplit @top-sim-eq recurse fin
eval-seq --model if has @top-sim-eq then eqsplit @top-sim-eq recurse fin else solve-leaf
verify-model
eval-seq eqsplit -@top-sim-eq recurse fin
",
    );
    assert_eq!(events(&log, "error").len(), 1, "{log}"); // only `-@top-sim-eq` should error
    let exp = events(&log, "expand_seq")[0];
    assert!(
        exp.contains("eqsplit 3 7 recurse fin"),
        "expected eqsplit 3 7, got: {exp}"
    );
    let ev = events(&log, "eval_seq")[0];
    assert!(ev.contains(r#""verdict":"SAT""#), "{ev}");
    let ev_cost = count(ev, "selector_cost");
    let exp_cost = count(exp, "selector_cost");
    assert!(
        ev_cost > exp_cost && count(ev.split_once("\"@top-sim-eq#1\":").unwrap().1,"cache_hits")==1,
        "has @top-sim-eq + eqsplit @top-sim-eq expected discovery + streaming cache hit (ev={ev_cost}, exp={exp_cost})"
    );
    assert!(
        events(&log, "verify_model")[0].contains("verified"),
        "{log}"
    );

    // Gate-free 3-SAT: @top-sim-eq must return empty (no false positives) and still bill selector_cost > 0.
    let pure3 = "p cnf 4 2\n1 2 3 0\n-1 -2 4 0\n";
    let plog = run_solo(
        pure3,
        "expand-seq if !has @top-sim-eq then pass t0 else noop\n",
    );
    assert!(events(&plog, "error").is_empty(), "{plog}");
    let pexp = events(&plog, "expand_seq")[0];
    assert!(pexp.contains("pass:t0"), "{pexp}");
    assert!(count(pexp, "selector_cost") > 0, "{pexp}");
}

#[test]
fn false_while_conditions_cannot_refund_instruction_fuel() {
    let cnf = "p cnf 2 1\n1 2 0\n";
    let guard = "while n < 0 do noop ; ";
    let log = run_solo(
        cnf,
        &format!(
            "eval-seq {}solve-leaf\neval-seq {}solve-leaf\n",
            guard.repeat(4095),
            guard.repeat(4096)
        ),
    );
    let rows = events(&log, "eval_seq");
    assert!(rows[0].contains(r#""verdict":"SAT""#));
    assert!(rows[1].contains(r#""verdict":"STOPPED""#));
    assert!(rows[1].contains(r#""stop_reason":"control_fuel""#));
}

#[test]
fn max_len_includes_units_but_empty_formulas_still_have_length_zero() {
    for (input, expected) in [
        ("p cnf 2 0\n", 0),
        ("p cnf 2 2\n1 0\n-2 0\n", 1),
        ("p cnf 3 2\n1 0\n-2 3 0\n", 2),
    ] {
        let log = run_solo(input, &format!(
            "eval-seq while max_len != {expected} do invalid ; if max_len == {expected} then solve-leaf else invalid\n"));
        assert!(log.contains(r#""verdict":"SAT""#), "{log}");
    }
}

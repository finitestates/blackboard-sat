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
    assert!(exps[0].contains("split 1 recurse fin"), "precedence: {}", exps[0]);
    // Parentheses override precedence: `(T or F) and F` == F.
    assert!(exps[1].contains("split 2 recurse fin"), "parens: {}", exps[1]);
    // `and` + `not has`
    assert!(exps[2].contains("split 1 recurse fin"), "and+not has: {}", exps[2]);
    // `!(...) and has @top-cut-var` -> picks cut var 3
    assert!(exps[3].contains("split 3 recurse fin"), "neg parens + has: {}", exps[3]);
    // `not (T and !F)` == F
    assert!(exps[4].contains("split 2 recurse fin"), "not(and !has): {}", exps[4]);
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
    let cut_ticks = count(exps[0], "selector_ticks");
    assert!(cut_ticks > 0);
    // Short-circuited `and` and `or` must bill 0 selector_ticks!
    assert_eq!(count(exps[1], "selector_ticks"), 0, "and short-circuit billed: {}", exps[1]);
    assert_eq!(count(exps[2], "selector_ticks"), 0, "or short-circuit billed: {}", exps[2]);
    // Non-short-circuited `and has @top-cut-var then split @top-cut-var` must reuse cache (exact match, no double count).
    assert_eq!(
        count(exps[3], "selector_ticks"),
        cut_ticks,
        "compound has + split double-counted: {}",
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
    let var_ticks = count(exps[0], "selector_ticks");
    let tau_ticks = count(exps[1], "selector_ticks");
    assert!(tau_ticks > var_ticks);

    let ev = events(&log, "eval_seq")[0];
    assert!(ev.contains(r#""verdict":"CUTOFF""#), "{ev}");
    assert!(ev.contains(r#""stop_reason":"selector_cutoff""#), "{ev}");
    // Must stop right after @top-var without ever probing @split:sp-tau4!
    assert_eq!(
        count(ev, "selector_ticks"),
        var_ticks,
        "cutoff did not short-circuit before rhs selector: {ev}"
    );
    assert_eq!(count(ev, "cache_ticks"), 0, "arm should not have run after cutoff: {ev}");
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
    let bridge_cnf = "p cnf 5 8\n1 3 0\n-1 4 0\n2 3 0\n-2 4 0\n1 -3 5 0\n-2 4 -5 0\n-3 -4 5 0\n3 4 -5 0\n";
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
        assert!(events(&log, "verify_model")[0].contains("verified"), "{name}: {log}");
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

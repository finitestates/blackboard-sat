//! Regression tests for `let x = y`, `active`, and `try X else Y` with work-v5 accounting.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

fn run_log(cnf: &str, cmds: &str) -> String {
    let mut out = vec![];
    run_pilot_io(
        Formula::parse_dimacs(cnf).unwrap(),
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(cmds),
        &mut out,
    );
    String::from_utf8(out).unwrap()
}

fn assert_audit_ok(log: &str) {
    let line = log
        .lines()
        .find(|l| l.contains(r#""event":"audit_work""#))
        .unwrap_or_else(|| panic!("audit_work missing in:\n{log}"));
    assert!(
        line.contains(r#""consistent":true"#),
        "audit failed: {line}"
    );
    for delta in [
        r#""total_delta":0"#,
        r#""policy_delta":0"#,
        r#""operation_delta":0"#,
        r#""macro_delta":0"#,
        r#""depth_delta":0"#,
    ] {
        assert!(line.contains(delta), "non-zero delta {delta} in {line}");
    }
}

fn chain(n: usize) -> String {
    let mut cnf = format!("p cnf {n} {}\n", n - 1);
    for i in 1..n {
        cnf.push_str(&format!("{i} {} 0\n", i + 1));
    }
    cnf
}

#[test]
fn let_binds_selector_and_active_checks_liveness() {
    // 3-clause formula that pass t0 does not immediately close.
    let cnf = "p cnf 4 4\n1 2 3 0\n-1 2 4 0\n1 -2 4 0\n-1 -2 -3 0\n";
    let log = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro go = let p = @top-var ; pass t0 ; if active p then split p recurse leaf else solve-leaf\n\
         eval-seq --model go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""let":"#), "expected let cost row in {log}");
    assert!(
        log.contains(r#""active":"#),
        "expected active cost row in {log}"
    );
    assert!(
        log.contains(r#""let-read":"#),
        "expected let-read cost row in {log}"
    );
    assert_audit_ok(&log);
}

#[test]
fn let_none_candidate_and_try_fallback() {
    let cnf = chain(8);
    let log = run_log(
        &cnf,
        "macro leaf = solve-leaf\n\
         macro fallback = try split x recurse leaf else split @top-var recurse leaf\n\
         macro go = let x = @top-xor3 ; if active x then solve-leaf else fallback\n\
         eval-seq --model go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(
        log.contains(r#""try:fallback":"#),
        "expected try:fallback cost row in {log}"
    );
    assert_audit_ok(&log);
}

#[test]
fn active_works_with_macro_parameter_after_t0() {
    // Variable 1 is forced by a unit clause, so after pass t0 it is inactive.
    let cnf = "p cnf 4 3\n1 0\n2 3 0\n3 4 0\n";
    let log = run_log(
        &cnf,
        "macro pick(V) = pass t0 ; if active V then split V recurse leaf else solve-leaf\n\
         macro leaf = solve-leaf\n\
         eval-seq --model pick(1)\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn try_sym_break_preserves_verification_work_and_recovers() {
    // 1:2 does NOT preserve this asymmetric formula, so sym-break fails before mutating F.
    let cnf = "p cnf 4 3\n1 2 0\n1 3 0\n-2 4 0\n";
    let log = run_log(
        &cnf,
        "macro go = try sym-break 1:2 else noop ; solve-leaf\n\
         eval-seq --model go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(
        log.contains(r#""sym-break":"#),
        "sym-break verification cost must stay charged in {log}"
    );
    assert!(
        log.contains(r#""try:fallback":"#),
        "expected try:fallback cost row in {log}"
    );
    assert_audit_ok(&log);
}

#[test]
fn try_does_not_swallow_selector_cutoff() {
    let cnf = chain(8);
    let log = run_log(
        &cnf,
        "macro leaf = solve-leaf\n\
         cutoff-selector 80\n\
         macro go = try split @top-wave recurse leaf else solve-leaf\n\
         eval-seq go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(
        log.contains(r#""verdict":"CUTOFF""#),
        "expected CUTOFF to punch through try in {log}"
    );
    assert!(
        !log.contains(r#""try:fallback":"#),
        "try must not enter fallback on cutoff: {log}"
    );
    assert_audit_ok(&log);
}

#[test]
fn let_bindings_do_not_leak_between_evaluations() {
    let cnf = chain(6);
    let log = run_log(
        &cnf,
        "eval-seq let p = 2 ; solve-leaf\n\
         eval-seq if active p then solve-leaf else noop\n\
         quit\n",
    );
    assert!(
        log.contains(r#"Unknown binding 'p' in active check"#),
        "expected lexical isolation across eval-seq calls in {log}"
    );
}

#[test]
fn let_eo_handle_works_with_choicesplit() {
    // One explicit EO group over {1, 2, 3}: clause plus all 3 pairwise exclusions.
    let cnf = "p cnf 4 5\n1 2 3 0\n-1 -2 0\n-1 -3 0\n-2 -3 0\n-1 4 0\n";
    let log = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro go = let group = @tightest-eo ; let g = group ; try choicesplit g recurse leaf else solve-leaf\n\
         eval-seq --model go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""let":"#), "expected let cost row in {log}");
    assert!(
        log.contains(r#""let-read":"#),
        "expected let-read cost row in {log}"
    );
    assert!(
        !log.contains(r#""try:fallback":"#),
        "expected choicesplit g to succeed without fallback: {log}"
    );
    assert!(log.contains(r#""active":{"calls":1"#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn choicesplit_rejects_non_eo_let_binding() {
    let cnf = "p cnf 4 4\n1 2 3 0\n-1 2 4 0\n1 -2 4 0\n-1 -2 -3 0\n";
    let log = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro go = let bad = @top-var ; try choicesplit bad recurse leaf else solve-leaf\n\
         eval-seq --model go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(
        log.contains(r#""try:fallback":"#),
        "expected non-EO binding to trigger try fallback: {log}"
    );
    assert_audit_ok(&log);
}

#[test]
fn sym_break_blocks_skip_and_compact_work_end_to_end() {
    // 3 blocks of stride 3 (colors 1,2,3); block 0 has color 1 fixed by unit `1`, so colors 2<->3 remain symmetric!
    let cnf = "p cnf 9 10\n1 0\n1 2 3 0\n-1 -2 0\n-1 -3 0\n-2 -3 0\n4 5 6 0\n-5 -6 0\n7 8 9 0\n-8 -9 0\n-1 -4 0\n";
    let log = run_log(
        cnf,
        "macro go = sym-break mode=compact prefix=2 blocks=3x3 skip=1 2:3 ; solve-leaf\n\
         eval-seq --model go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn sym_break_compact_rejects_missing_exclusions_and_try_recovers() {
    // Symmetric under 1:2, but lacks binary exclusion -1 -2.
    let cnf = "p cnf 2 2\n1 2 0\n1 2 0\n";
    let log = run_log(
        cnf,
        "macro go = try sym-break mode=compact 1:2 else noop ; solve-leaf\n\
         eval-seq --model go\n\
         audit-work\n\
         quit\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""try:fallback":"#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn sym_break_prefix_bounds_fail_fast_before_verification() {
    // Invalid symmetry AND prefix=5 > 2 comparisons: must fail with prefix error, not multiset mismatch.
    let cnf = "p cnf 4 3\n1 2 0\n1 3 0\n-2 4 0\n";
    let log = run_log(
        cnf,
        "eval-seq sym-break prefix=5 1:2 3:4 ; solve-leaf\n\
         quit\n",
    );
    assert!(
        log.contains("Prefix exceeds nonredundant comparison count"),
        "expected fail-fast prefix bounds error in {log}"
    );
}

const ASYM: &str = "p cnf 4 3\n1 2 0\n1 3 0\n-2 4 0\n";
fn flight(body: &str) -> String {
    run_log(
        ASYM,
        &format!("macro leaf = solve-leaf\n{body}\naudit-work\nquit\n"),
    )
}
fn rejected(body: &str) {
    let log = flight(body);
    assert!(
        log.contains(r#""event":"error""#) && !log.contains(r#""logical_verdict":"SAT""#),
        "{log}"
    );
}
#[test]
fn recovery_preserves_completed_macro_writes() {
    let log = flight(
        "macro bad = set search.tried = 1 ; solve-horn
eval-seq try bad else set search.recovered = 1
registers",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(
        log.contains(r#""tried":1"#) && log.contains(r#""recovered":1"#),
        "{log}"
    );
    assert_audit_ok(&log);
}
#[test]
fn impossible_block_count_is_rejected_before_expansion() {
    rejected(&format!(
        "eval-seq try sym-break blocks={}x1 1:2 else solve-leaf",
        usize::MAX
    ));
}
#[test]
fn minimum_signed_literal_cannot_overflow() {
    rejected("eval-seq let p = -2147483648 ; try split -p recurse leaf else solve-leaf");
}
#[test]
fn failed_verification_checks_solver_before_fallback() {
    let log = flight("cutoff 1\ncutoff-selector 1\neval-seq try sym-break 1:2 else solve-leaf");
    assert!(
        log.contains(r#""kind":"total""#)
            && log.contains(r#""last_operation":"sym-break""#)
            && !log.contains(r#""try:fallback":"#),
        "{log}"
    );
    assert_audit_ok(&log);
}
#[test]
fn fallback_charged_to_caller() {
    let log = flight(
        "macro bad = split 99 recurse leaf\nmacro outer = try bad else solve-leaf\neval-seq outer",
    );
    assert!(
        log.contains(r#""macro:outer":{"calls":3,"#)
            && log.contains(r#""macro:bad":{"calls":1,"#)
            && log.contains("try:fallback"),
        "{log}"
    );
    assert_audit_ok(&log);
}
#[test]
fn er_binding_keeps_operand_polarity() {
    for expected in ["def-or -1 -2", "def-xor 1 2"] {
        let op = expected.split_whitespace().next().unwrap();
        let log = run_log(
            "p cnf 5 4\n-1 -2 3 0\n-1 -2 4 0\n-1 -2 5 0\n1 2 3 0\n",
            &format!(
                "eval-seq let p = @top-er ; let q = p ; {op} q ; solve-leaf\naudit-work\nquit\n"
            ),
        );
        assert!(log.contains(expected), "{log}");
        assert_audit_ok(&log);
    }
}
#[test]
fn binding_work_includes_failed_reads_and_live_scans() {
    let log = flight("eval-seq let p = 1 2 ; try split -p recurse leaf else solve-leaf");
    assert!(
        log.contains("let-read") && log.contains("try:fallback"),
        "{log}"
    );
    assert_audit_ok(&log);
    let cost = |values: &str| {
        let log = flight(&format!(
            "eval-seq let p = {values} ; if active p then solve-leaf"
        ));
        assert_audit_ok(&log);
        log.split_once(r#""active":{"#)
            .unwrap()
            .1
            .split_once(r#""cost":"#)
            .unwrap()
            .1
            .split(|c: char| !c.is_ascii_digit())
            .next()
            .unwrap()
            .parse::<u64>()
            .unwrap()
    };
    assert!(cost("1 1 1 1 1 1 1") > cost("1"));
}
#[test]
fn try_propagates_program_errors() {
    for op in [
        "typo",
        "solve",
        "split @typo recurse leaf",
        "sym-break mode=typo 1:2",
    ] {
        rejected(&format!("eval-seq try {op} else solve-leaf"));
    }
}
#[test]
fn duplicate_auto_modes_are_invalid() {
    for mode in ["auto", "compact"] {
        rejected(&format!(
            "eval-seq try sym-break mode=auto mode={mode} 1:2 else solve-leaf"
        ));
    }
}

#[test]
fn integer_controls_reject_overflow_and_unbounded_expansion() {
    for bad in [
        "int a = 9223372036854775807 + 1",
        "int a = 1 / 0",
        "for i = 0..65536 do noop",
        "for i = 1..2 do noop ; int j = i",
        "sym-chain blocks=1x4 1..18446744073709551615",
        "sym-chain blocks=1x4 1:2:3:1",
    ] {
        rejected(&format!("eval-seq try {bad} else solve-leaf"));
    }
}

#[test]
fn loop_uses_enclosing_integer_and_releases_index() {
    let log = flight("macro mark(v) = set search.last = v\neval-seq int width = 2 ; for i = 1..2 do mark({i * width - 1}) ; for i = 1..1 do def-or {i} {get(search.last)} ; solve-leaf\nregisters");
    assert!(log.contains("def-or 1 3"), "{log}");
    assert!(log.contains(r#""last":3"#), "{log}");
    assert_audit_ok(&log);
}
#[test]
fn compact_chain_never_skips_verification() {
    let log = flight("eval-seq try sym-chain blocks=1x4 1..4 else solve-leaf\nfallbacks");
    assert!(log.contains(r#""reasons":{"permutation":1}"#), "{log}");
    assert!(log.contains(r#""sym-break":{"calls":1"#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn fallback_report_distinguishes_missing_exclusions() {
    let log = run_log(
        "p cnf 3 1\n1 2 3 0\n",
        "eval-seq try sym-break mode=compact 1:2 else solve-leaf\nfallbacks\naudit-work\nquit\n",
    );
    assert!(log.contains(r#""missing_exclusion":1"#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn counter_scope_is_per_evaluation_and_rank() {
    let log=flight("eval-seq let p = @top-xor3#2 ; let q = @top-xor3#2 ; if misses(@top-xor3#2) == 2 and misses(@top-xor3) == 0 then solve-leaf\neval-seq if misses(@top-xor3#2) == 0 and fallback_rate(root) == 0 then solve-leaf");
    assert_eq!(
        log.matches(r#""logical_verdict":"SAT""#).count(),
        2,
        "{log}"
    );
    assert_audit_ok(&log);
}

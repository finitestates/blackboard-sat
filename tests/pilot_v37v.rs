//! Regression tests for v37-v Pilot syntax tightening, bound-EO choicesplit soundness,
//! eager hook/get validation, and work-v8 accounting reconciliations.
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
    assert!(line.contains(r#""consistent":true"#), "audit failed: {line}");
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

fn field_u64(line: &str, key: &str) -> u64 {
    line.split_once(&format!("\"{key}\":"))
        .unwrap_or_else(|| panic!("missing {key} in {line}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn outer_and_recipe_m2_have_identical_header_scan_work() {
    // Stable formula: 4 clauses (2 binary, 2 ternary), 5 declared vars.
    let cnf = "p cnf 5 4\n1 2 0\n3 4 0\n1 3 5 0\n-1 -3 -5 0\n";
    let log = run_log(
        cnf,
        "macro step = fixpoint compact ; if m2 > 0 then compact plain\n\
         eval-seq if m2 > 0 then noop\n\
         eval-seq normalize step ; noop\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    let evals: Vec<&str> = log
        .lines()
        .filter(|l| l.contains(r#""event":"eval_seq""#))
        .collect();
    assert_eq!(evals.len(), 2, "{log}");
    // Outer `if m2 > 0` and recipe `if m2 > 0` must bill the exact same selector_ticks!
    let outer_sel = field_u64(evals[0], "selector_ticks");
    let recipe_sel = field_u64(evals[1], "selector_ticks");
    assert_eq!(
        outer_sel, recipe_sel,
        "outer m2 ({outer_sel}) != recipe m2 ({recipe_sel})\nouter={}\nrecipe={}",
        evals[0], evals[1]
    );
    // 4 clause_visits (32) + 2 bin word_ops + 2 operand word_ops + 1 cmp word_op = 37 ticks.
    assert_eq!(outer_sel, 37, "unexpected m2 scan ticks: {}", evals[0]);
    assert_audit_ok(&log);
}

#[test]
fn bound_eo_choicesplit_rechecks_alo_clause_after_bce_mutation() {
    // Clause (1 2 6) is a 3-literal EO ALO with (-1 -2), (-1 -6), (-2 -6), and is
    // blocked on literal 1 because every clause with -1 contains -2 or -6.
    // Positive clauses keep 1, 2, 6 active and prevent (-1 -2), (-1 -6), (-2 -6)
    // from being blocked, while vars 3,4,5 form an unblocked core. `pass bce` deletes
    // ONLY (1 2 6), leaving 1, 2, 6 active; `choicesplit g` must re-verify the ALO
    // clause and fall back with `non_eo`!
    let cnf = "p cnf 6 15\n\
        1 2 6 0\n-1 -2 0\n-1 -6 0\n-2 -6 0\n\
        1 3 4 0\n2 3 5 0\n6 4 5 0\n\
        3 4 5 0\n3 4 -5 0\n3 -4 5 0\n3 -4 -5 0\n\
        -3 4 5 0\n-3 4 -5 0\n-3 -4 5 0\n-3 -4 -5 0\n";
    let log = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro go = let g = @smallest-eo ; pass bce ; try choicesplit g recurse leaf else solve-leaf\n\
         eval-seq go\n\
         fallbacks\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"UNSAT""#), "{log}");
    assert!(
        log.contains(r#""choicesplit:verify":"#),
        "expected metered choicesplit:verify row after formula mutation: {log}"
    );
    assert!(
        log.contains(r#""non_eo":1"#),
        "expected stale EO binding to trigger non_eo fallback: {log}"
    );
    assert_audit_ok(&log);
}

#[test]
fn bound_eo_choicesplit_succeeds_when_alo_clause_survives_mutation() {
    // 1 2 3 is NOT blocked (each lit appears negated without the others), so pass t0
    // eliminates only unit 5 while preserving the EO group {1, 2, 3}.
    let cnf = "p cnf 5 7\n1 2 3 0\n-1 -2 0\n-1 -3 0\n-2 -3 0\n-1 4 0\n-2 -4 0\n5 0\n";
    let log = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro go = let g = @smallest-eo ; pass t0 ; try choicesplit g recurse leaf else solve-leaf\n\
         eval-seq --model go\n\
         fallbacks\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(
        log.contains(r#""choicesplit:verify":"#),
        "expected choicesplit:verify after t0 mutation: {log}"
    );
    assert!(
        !log.contains(r#""try:fallback":"#),
        "surviving EO clause should not fall back: {log}"
    );
    assert_audit_ok(&log);
}

#[test]
fn eager_hook_validation_rejects_bad_expressions_at_split_time() {
    let cnf = "p cnf 3 2\n1 2 0\n2 3 0\n";
    for bad_hook in [
        "set search.x = unknown_var + 1",
        "set search.x = 1 +",
        "if bogus_cond then set search.x = 1",
        "if 1 == 1 or 2 == 2 then set search.x = 1",
        "set search[bad_idx] = 1",
        "set search.x = get(bogus, 0)",
    ] {
        let log = run_log(
            cnf,
            &format!(
                "macro child = solve-leaf\n\
                 macro h = {bad_hook}\n\
                 expand-seq split 1 recurse child after h\n"
            ),
        );
        assert!(
            log.contains(r#""event":"error""#),
            "expected eager validation error for hook '{bad_hook}': {log}"
        );
    }
    // Runtime-guarded 1 / 0 must still pass eager syntax validation.
    let ok = run_log(
        cnf,
        "macro child = solve-leaf\n\
         macro h = if last_child_conflict == 1 and 1 / 0 > 0 then set search.x = 1 else set search.x = 2\n\
         expand-seq split 1 recurse child after h\n",
    );
    assert!(!ok.contains(r#""event":"error""#), "{ok}");
}

#[test]
fn eager_indexed_get_and_nested_if_try_syntax_are_rejected() {
    let cnf = "p cnf 3 2\n1 2 0\n2 3 0\n";
    let bad_get = run_log(
        cnf,
        "eval-seq if 0 == 1 and get(bogus, 0) == 0 then noop\n",
    );
    assert!(
        bad_get.contains(r#""event":"error""#),
        "expected invalid indexed get bank to fail eagerly: {bad_get}"
    );

    let bad_if_try = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         eval-seq if n > 0 then try split 1 recurse leaf else solve-leaf\n",
    );
    assert!(
        bad_if_try.contains(r#""event":"error""#),
        "expected nested try inside if to be rejected instead of stealing else: {bad_if_try}"
    );

    let bad_try_if = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         eval-seq try if n > 0 then solve-leaf else noop else solve-leaf\n",
    );
    assert!(
        bad_try_if.contains(r#""event":"error""#),
        "expected nested if inside try to be rejected: {bad_try_if}"
    );
}

#[test]
fn track_window_checkpoint_resume_preserves_exact_total_ticks() {
    // Complete 4-CNF UNSAT on 4 vars (16 clauses) so normalize track pushes
    // multiple SCC history samples across multiple DFS splits.
    let mut cnf = String::from("p cnf 4 16\n");
    for mask in 0..16 {
        for v in 1..=4 {
            let l = if (mask >> (v - 1)) & 1 == 0 { v } else { -v };
            cnf.push_str(&format!("{l} "));
        }
        cnf.push_str("0\n");
    }
    let policy = "macro round = fixpoint compact ; scc\n\
        macro go = normalize track fixpoint round ; if active-at-most 1 then solve-leaf else split @top-var recurse go\n";
    let full = run_log(&cnf, &format!("{policy}eval-seq go\naudit-work\n"));
    assert!(!full.contains(r#""event":"error""#), "{full}");
    assert_audit_ok(&full);
    let full_row = full
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    let full_ticks = field_u64(full_row, "total_ticks");
    assert!(full_ticks > 2000, "{full_row}");

    let cut = full_ticks / 2;
    let resumed = run_log(
        &cnf,
        &format!(
            "{policy}\
             cutoff-total {cut}\n\
             eval-seq go\n\
             checkpoint mid\n\
             resume mid 1000000\n\
             audit-work\n"
        ),
    );
    assert!(!resumed.contains(r#""event":"error""#), "{resumed}");
    assert_audit_ok(&resumed);
    let res_row = resumed
        .lines()
        .find(|l| l.contains(r#""event":"resume""#))
        .unwrap();
    let res_ticks = field_u64(res_row, "total_ticks");
    assert_eq!(
        res_ticks, full_ticks,
        "checkpoint resume ticks ({res_ticks}) != full ticks ({full_ticks})\nfull={full_row}\nresumed={res_row}"
    );
}

#[test]
fn eager_ast_rejects_malformed_syntax_in_untaken_arms() {
    let cnf = "p cnf 3 2\n1 2 0\n2 3 0\n";
    for bad in [
        "eval-seq if 0 == 1 then repeat 999 noop\n",
        "eval-seq if 0 == 1 then while unknown_metric > 0 do noop\n",
        "eval-seq if 0 == 1 then let 123 = 1\n",
        "eval-seq if 0 == 1 then solve-leaf extra\n",
        "eval-seq if 0 == 1 then noop else noop extra\n",
        "eval-seq try noop else repeat 0 noop\n",
    ] {
        let log = run_log(cnf, bad);
        assert!(
            log.contains(r#""event":"error""#),
            "expected eager AST syntax error for `{bad}`: {log}"
        );
    }
}


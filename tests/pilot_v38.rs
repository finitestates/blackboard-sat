//! Regression tests for v38 Pilot syntax tightening, bound-EO choicesplit soundness,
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
        "if (1 == 1 or 2 == 2 then set search.x = 1",
        "if 1 == 1 then { set search.x = 1 ; set path.y = 2 }",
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
    // Runtime-guarded 1 / 0 and rich or/parens/multi-set hooks must pass eager validation.
    let ok = run_log(
        cnf,
        "macro child = solve-leaf\n\
         macro h = if (last_child_conflict == 1 or 1 == 1) and (1 == 1 or 1 / 0 > 0) then { set search.x = 1 ; set search.y = 2 } else set search.z = 3\n\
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

#[test]
fn v38_1_uncapped_metered_registers_and_checkpoint_roundtrip() {
    let cnf = "p cnf 4 4\n1 2 0\n-1 2 0\n3 4 0\n-3 -4 0\n";
    let init = (0..24)
        .map(|i| format!("set search[{i}] = {}", i + 1))
        .collect::<Vec<_>>()
        .join(" ; ");
    let log = run_log(
        cnf,
        &format!(
            "macro leaf = solve-leaf\n\
             macro go = {init} ; set search.extra = get(search, 23) + get(search, 0) ; split 1 recurse leaf\n\
             eval-seq go\n\
             registers\n\
             audit-work\n"
        ),
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""_23":24"#), "{log}");
    assert!(log.contains(r#""extra":25"#), "{log}");
    assert_audit_ok(&log);

    // Negative index must still fail cleanly.
    let neg = run_log(cnf, "eval-seq set search[-1] = 1\n");
    assert!(neg.contains("non-negative"), "{neg}");
}

#[test]
fn v38_1_multi_set_or_hooks_and_else_try_chains() {
    let cnf = "p cnf 4 6\n1 2 0\n-1 -2 0\n3 4 0\n-3 -4 0\n1 3 0\n-2 -4 0\n";
    let log = run_log(
        cnf,
        "macro learn = if last_child_conflict == 1 or last_child_depth <= 2 then { set search.hits = get(search.hits) + 1 ; set search[20] = get(search, 20) + 10 } else set search.miss = get(search.miss) + 1\n\
         macro go = pass t0 ; if active-at-most 1 then solve-leaf else try choicesplit @smallest-eo recurse go else split @top-bal-var recurse go after learn\n\
         eval-seq --model go\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert_audit_ok(&log);

    // Verify multi-set hook executes both assignments on split return.
    let unsat = "p cnf 3 8\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n-1 2 3 0\n-1 2 -3 0\n-1 -2 3 0\n-1 -2 -3 0\n";
    let hlog = run_log(
        unsat,
        "macro leaf = solve-leaf\n\
         macro learn = if (last_child_conflict == 1 or last_child_depth == 99) and last_child_ticks > 0 then { set search.pulls = get(search.pulls) + 1 ; set search[18] = get(search, 18) + 7 } else set search.skip = 1\n\
         macro go = split 1 recurse leaf after learn\n\
         eval-seq go\n\
         registers\n\
         inspect-learning go\n\
         audit-work\n",
    );
    assert!(!hlog.contains(r#""event":"error""#), "{hlog}");
    assert!(hlog.contains(r#""pulls":2"#), "{hlog}");
    assert!(hlog.contains(r#""_18":14"#), "{hlog}");
    assert!(hlog.contains(r#""hook_overhead_ticks":"#), "{hlog}");
    let il_line = hlog
        .lines()
        .find(|l| l.contains(r#""event":"inspect_learning""#))
        .unwrap();
    assert!(
        field_u64(il_line, "hook_ticks") >= field_u64(il_line, "hook_overhead_ticks"),
        "{il_line}"
    );
    assert_audit_ok(&hlog);
}

#[test]
fn v38_1_symbolic_macro_parameters_and_portfolio_audit() {
    let cnf = "p cnf 4 6\n1 2 0\n2 3 0\n3 4 0\n-1 -3 0\n-2 -4 0\n1 4 0\n";
    let log = run_log(
        cnf,
        "macro arm(ID, SEL) = set path.arm = ID ; split SEL recurse leaf\n\
         macro leaf = solve-leaf\n\
         eval-seq arm(1, @top-bal-var)\n\
         sweep-param arm ID=0,1 SEL=@top-var,@top-bal-var\n\
         portfolio --stats arm(0,@top-var):50000 arm(1,@top-bal-var):50000\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""event":"portfolio""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"UNSAT""#), "{log}");
    assert!(log.contains(r#""solver_ticks":"#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn v38_1_auto_symmetry_discovery_and_top_sym_selector() {
    // PHP(4,3): 12 vars, pigeon swaps and hole swaps are compact-eligible!
    let mut php = String::from("p cnf 12 34\n");
    for p in 0..4 {
        php.push_str(&format!("{} {} {} 0\n", p * 3 + 1, p * 3 + 2, p * 3 + 3));
        for h1 in 0..3 {
            for h2 in (h1 + 1)..3 {
                php.push_str(&format!("-{} -{} 0\n", p * 3 + h1 + 1, p * 3 + h2 + 1));
            }
        }
    }
    for h in 0..3 {
        for p1 in 0..4 {
            for p2 in (p1 + 1)..4 {
                php.push_str(&format!("-{} -{} 0\n", p1 * 3 + h + 1, p2 * 3 + h + 1));
            }
        }
    }
    let log = run_log(
        &php,
        "macro go = pass t0 ; if has @top-sym then sym-break mode=compact auto ; if active-at-most 12 then solve-leaf else split @top-bal-var recurse go\n\
         eval-seq go\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"UNSAT""#), "{log}");
    assert!(log.contains(r#""sym-break":"#), "{log}");
    assert_audit_ok(&log);

    // Asymmetric CNF: `try sym-break auto else noop` recovers cleanly via `no_symmetry`.
    let asym = "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n";
    let alog = run_log(
        asym,
        "eval-seq try sym-break auto else noop ; solve-leaf\nfallbacks\naudit-work\n",
    );
    assert!(!alog.contains(r#""event":"error""#), "{alog}");
    assert!(alog.contains(r#""no_symmetry":1"#), "{alog}");
    assert_audit_ok(&alog);

    // 14-bucket 3-color Schur(3,14): Pass 1 has 42 direct pairs > default limit=32,
    // so Pass 1 local pre-filtering must not starve Pass 2's strided color swap.
    let mut schur = String::new();
    let mut cls = Vec::new();
    for i in 1..=14 {
        let base = (i - 1) * 3;
        cls.push(format!("{} {} {} 0\n", base + 1, base + 2, base + 3));
        cls.push(format!("-{} -{} 0\n", base + 1, base + 2));
        cls.push(format!("-{} -{} 0\n", base + 1, base + 3));
        cls.push(format!("-{} -{} 0\n", base + 2, base + 3));
    }
    for a in 1..=14 {
        for b in a..=14 {
            if a + b <= 14 {
                for c in 1..=3 {
                    if a == b {
                        cls.push(format!("-{} -{} 0\n", (a - 1) * 3 + c, (a + b - 1) * 3 + c));
                    } else {
                        cls.push(format!(
                            "-{} -{} -{} 0\n",
                            (a - 1) * 3 + c,
                            (b - 1) * 3 + c,
                            (a + b - 1) * 3 + c
                        ));
                    }
                }
            }
        }
    }
    schur.push_str(&format!("p cnf 42 {}\n", cls.len()));
    for cl in cls {
        schur.push_str(&cl);
    }
    let slog = run_log(
        &schur,
        "eval-seq try sym-break mode=compact limit=8 auto else noop ; noop\nfallbacks\naudit-work\n",
    );
    assert!(!slog.contains(r#""event":"error""#), "{slog}");
    assert!(
        !slog.contains(r#""no_symmetry":"#),
        "expected strided 3-color symmetry discovery on Schur(3,14): {slog}"
    );
    assert_audit_ok(&slog);

    // Block-reversal mirror: palindromic 2-color 3-AP on 1..6 (12 vars, reversal 1<->6, 2<->5, 3<->4).
    // Break the 2-color swap first? Even simpler: an asymmetric color coloring with palindromic reversal!
    // Use 3 blocks of 2 vars: (1,2), (3,4), (5,6) where block 0 <-> block 2 preserves the formula,
    // while color 0 and color 1 have DIFFERENT clauses so only block reversal is a symmetry.
    let pal = "p cnf 6 5\n1 3 0\n5 3 0\n-1 -5 0\n2 4 6 0\n-2 -6 0\n";
    let plog = run_log(
        pal,
        "eval-seq try sym-break limit=8 auto else noop ; solve-leaf\nfallbacks\naudit-work\n",
    );
    assert!(!plog.contains(r#""event":"error""#), "{plog}");
    assert!(
        !plog.contains(r#""no_symmetry":"#),
        "expected block-reversal mirror discovery: {plog}"
    );
    assert_audit_ok(&plog);
}

#[test]
fn v38_1_brace_blocks_and_sweep_param_budget() {
    let cnf = "p cnf 4 6\n1 2 0\n-1 -2 0\n3 4 0\n-3 -4 0\n1 3 0\n-2 -4 0\n";
    let log = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro go = let x = @top-bal-var ; \
           if active x then { set search.a = 1 ; try sym-break auto else { set search.b = 2 ; split x recurse leaf } } \
           else { set search.c = 3 ; solve-leaf } ; solve-leaf\n\
         eval-seq --model go\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""logical_verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""a":1"#), "{log}");
    assert!(log.contains(r#""sym-break":"#), "{log}");
    assert_audit_ok(&log);

    // Braced multi-statement body inside `for` with `{i}` interpolation.
    let flog = run_log(
        cnf,
        "eval-seq for i = 1..3 do { set search[{i}] = {i} * 10 ; noop } ; solve-leaf\nregisters\naudit-work\n",
    );
    assert!(!flog.contains(r#""event":"error""#), "{flog}");
    assert!(flog.contains(r#""_1":10,"_2":20,"_3":30"#), "{flog}");
    assert_audit_ok(&flog);

    // `try { if ... } else ...` works cleanly when braced.
    let tlog = run_log(
        cnf,
        "eval-seq try { if n > 0 then sym-break 1:3 else noop } else solve-leaf\naudit-work\n",
    );
    assert!(!tlog.contains(r#""event":"error""#), "{tlog}");
    assert!(tlog.contains(r#""logical_verdict":"SAT""#), "{tlog}");
    assert_audit_ok(&tlog);

    // `sweep-param --budget=TICKS` caps each trial independently.
    let slog = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro strat(SEL) = split SEL recurse leaf\n\
         sweep-param --budget=50 strat SEL=@top-var,@top-bal-var\n\
         sweep-param --budget=50000 strat SEL=@top-var,@top-bal-var\n",
    );
    assert!(!slog.contains(r#""event":"error""#), "{slog}");
    let rows: Vec<&str> = slog
        .lines()
        .filter(|l| l.contains(r#""event":"sweep_param""#))
        .collect();
    assert_eq!(rows.len(), 4, "{slog}");
    assert!(rows[0].contains(r#""verdict":"CUTOFF""#), "{}", rows[0]);
    assert!(rows[1].contains(r#""verdict":"CUTOFF""#), "{}", rows[1]);
    assert!(rows[2].contains(r#""verdict":"SAT""#), "{}", rows[2]);
    assert!(rows[3].contains(r#""verdict":"SAT""#), "{}", rows[3]);
}




//! Integration tests for Pilot v44 Tier-1 QoL upgrades:
//! 1. Multi-line REPL/script input (balanced `{ ... }` blocks, trailing `\` continuations, `#` comment lines).
//! 2. Dense table inspection commands (`tables`, `table NAME [LO..HI] [--nonzero] [--top N]`).
//! 3. Actionable error diagnostics (loop variable names, macro context at root and depth >= 1, and post-commit `try` refusal reasons).

use std::io::Cursor;

use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};

fn run_log(cnf: &str, cmds: &str, json_mode: bool) -> String {
    let f = Formula::parse_dimacs(cnf).unwrap();
    let cfg = PilotConfig {
        solo: true,
        json_mode,
        leaf_limit: 14,
        ..PilotConfig::default()
    };
    let mut out = Vec::new();
    run_pilot_io(f, cfg, Cursor::new(cmds.as_bytes()), &mut out);
    String::from_utf8(out).unwrap()
}

#[test]
fn v44_multiline_braced_macros_and_backslash_continuations() {
    let cnf = "p cnf 4 4\n1 2 0\n-1 3 0\n-2 4 0\n-3 -4 0\n";
    let script = r#"
# Multi-line braced macro with inner comment lines and mid-line selector rank (#2)
macro walk_like = {
  # compute a small table entry and verify rank token #2 is preserved
  int acc = 0 ;
  for i = 1..3 do {
    set acc = acc + i ;
    set table.hist[i] = acc
  } ;
  let c2 = @top-var#2 ;
  if active c2 then set search.second = var(c2) ;
  pass t0 ;
  if active-at-most 14 then solve-leaf else split @top-var recurse walk_like
}

# Trailing backslash continuation across lines
macro wrapped = pass t0 ; \
  # comment inside continuation
  if active-at-most 14 then solve-leaf \
  else split @top-var recurse wrapped

eval-seq --model walk_like
verify-model
registers
tables
table hist 1..3
eval-seq wrapped
quit
"#;
    let log = run_log(cnf, script, true);
    assert!(!log.contains(r#""event":"error""#), "unexpected error:\n{log}");
    assert!(log.contains(r#""verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""event":"verify_model","message":"verified""#), "{log}");
    assert!(
        log.contains(r#""event":"tables","tables":[{"name":"hist","len":4,"nonzero":3}]"#),
        "{log}"
    );
    assert!(
        log.contains(r#""event":"table","name":"hist","len":4,"nonzero":3,"range":[1,3],"truncated":false,"entries":[{"index":1,"value":1},{"index":2,"value":3},{"index":3,"value":6}]"#),
        "{log}"
    );
}

#[test]
fn v44_multiline_braced_normalize_recipe_and_after_hook() {
    let cnf = "\
p cnf 4 9
1 2 3 0
1 2 -3 0
1 -2 3 0
1 -2 -3 0
-1 2 3 0
-1 2 -3 0
-1 -2 3 0
-1 -2 -3 0
1 2 4 0
";
    let script = r#"
macro round = {
  fixpoint compact ;
  if residual_m2 > 0 and scc_calls == 0 then scc
}

macro hook = {
  int d = get(path.d) ;
  set table.visits[d] = table.visits[d] + 1
}

macro go = {
  normalize track cached=lengths fixpoint round ;
  set path.d = depth ;
  if active-at-most 1 then solve-leaf
  else split @top-var recurse go after hook
}

eval-seq go
tables
table visits --nonzero
quit
"#;
    let log = run_log(cnf, script, true);
    assert!(!log.contains(r#""event":"error""#), "unexpected error:\n{log}");
    assert!(log.contains(r#""verdict":"UNSAT""#), "{log}");
    assert!(log.contains(r#""name":"visits""#), "{log}");
    assert!(log.contains(r#""entries":[{"index":0,"value":2}"#), "{log}");
}

#[test]
fn v44_multiline_unclosed_input_reports_clean_error() {
    let cnf = "p cnf 2 1\n1 2 0\n";
    let log_brace = run_log(cnf, "macro bad = {\n  pass t0\n", true);
    assert!(
        log_brace.contains(r#""event":"error""#) && log_brace.contains("Unclosed '{'"),
        "{log_brace}"
    );
    let log_bs = run_log(cnf, "macro bad = pass t0 ; \\\n", true);
    assert!(
        log_bs.contains(r#""event":"error""#) && log_bs.contains("continuation"),
        "{log_bs}"
    );
}

#[test]
fn v44_table_inspection_filters_top_ranges_and_errors() {
    let cnf = "p cnf 3 2\n1 2 0\n2 3 0\n";
    // Pre-eval errors
    let pre = run_log(cnf, "tables\ntable act\nquit\n", true);
    assert!(pre.contains("Run eval-seq or resume first"), "{pre}");

    // Populated tables: inspect via JSON and text modes
    let cmds = r#"
macro fill = {
  set table.scores[1] = 10 ;
  set table.scores[3] = 50 ;
  set table.scores[5] = 50 ;
  set table.scores[7] = 25 ;
  set table.empty_like[0] = 0 ;
  solve-leaf
}
eval-seq fill
tables
table scores --nonzero
table scores --nonzero --top 2
table scores --top=3 0..100
table scores 2..4
table scores 20..30
table missing_tbl
quit
"#;
    let log_json = run_log(cnf, cmds, true);
    assert!(
        log_json.contains(r#"{"name":"scores","len":8,"nonzero":4}"#),
        "{log_json}"
    );
    assert!(
        log_json.contains(r#""entries":[{"index":1,"value":10},{"index":3,"value":50},{"index":5,"value":50},{"index":7,"value":25}]"#),
        "{log_json}"
    );
    // --top 2 sorts by value desc, index asc => [3]=50, [5]=50 (truncated: true because 4 nonzero entries)
    assert!(
        log_json.contains(r#""truncated":true,"entries":[{"index":3,"value":50},{"index":5,"value":50}]"#),
        "{log_json}"
    );
    // --top=3 with range 0..100 clamps to len-1=7 => [3]=50, [5]=50, [7]=25
    assert!(
        log_json.contains(r#""range":[0,7],"truncated":true,"entries":[{"index":3,"value":50},{"index":5,"value":50},{"index":7,"value":25}]"#),
        "{log_json}"
    );
    // range 2..4 includes zero slots: [2]=0, [3]=50, [4]=0
    assert!(
        log_json.contains(r#""range":[2,4],"truncated":false,"entries":[{"index":2,"value":0},{"index":3,"value":50},{"index":4,"value":0}]"#),
        "{log_json}"
    );
    // out-of-allocated range 20..30 returns empty entries cleanly
    assert!(
        log_json.contains(r#""range":null,"truncated":false,"entries":[]"#),
        "{log_json}"
    );
    // Unknown table lists available table names
    assert!(
        log_json.contains("Unknown table 'missing_tbl' (available: empty_like, scores)"),
        "{log_json}"
    );

    // Also verify text mode output is clean and readable
    let log_txt = run_log(cnf, "eval-seq set table.sc[2] = 7 ; solve-leaf\ntables\ntable sc --nonzero\nquit\n", false);
    assert!(log_txt.contains("tables: sc(len=3, nonzero=1)"), "{log_txt}");
    assert!(log_txt.contains("table sc (len=3, nonzero=1): [2]=7"), "{log_txt}");
}

#[test]
fn v44_actionable_error_diagnostics_loop_vars_macro_context_and_try_commit() {
    let cnf = "p cnf 4 3\n1 2 3 0\n-1 2 4 0\n1 -2 -3 0\n";

    // 1. Nested loop variable collision names variable, macro, and enclosing loop at depth 0
    let log_nested_loop = run_log(
        cnf,
        "macro nest = for k = 1..2 do for k = 1..2 do noop\neval-seq nest\nquit\n",
        true,
    );
    assert!(
        log_nested_loop.contains("in macro 'nest'")
            && log_nested_loop.contains("Loop variable 'k' already bound by an enclosing loop"),
        "{log_nested_loop}"
    );

    // 3. Overwriting active loop variable names variable
    let log_overwrite = run_log(
        cnf,
        "macro ov = for i = 1..2 do int i = 9\neval-seq ov\nquit\n",
        true,
    );
    assert!(
        log_overwrite.contains("in macro 'ov'")
            && log_overwrite.contains("Cannot overwrite active loop variable 'i'"),
        "{log_overwrite}"
    );

    // 4. Post-commit `try` refusal explains WHY recovery failed while preserving original error
    let log_try_write = run_log(
        cnf,
        "macro bad_try = try { set search.tried = 1 ; solve-horn } else noop\neval-seq bad_try\nquit\n",
        true,
    );
    assert!(
        log_try_write.contains("in macro 'bad_try'")
            && log_try_write.contains("not_horn")
            && log_try_write.contains("not recovered by try: prior binding/register/table write already committed"),
        "{log_try_write}"
    );

    // 5. Post-commit `try` refusal after a committed formula step
    let log_try_step = run_log(
        cnf,
        "macro bad_step_try = try { assume 1 ; solve-horn } else noop\neval-seq bad_step_try\nquit\n",
        true,
    );
    assert!(
        log_try_step.contains("in macro 'bad_step_try'")
            && log_try_step.contains("not_horn")
            && log_try_step.contains("not recovered by try: prior formula step already committed"),
        "{log_try_step}"
    );

    // 6. Recovered `try` clears last_error_owner so a later error reports the actual failing macro
    let log_rec_then_err = run_log(
        cnf,
        "macro fail_rec = solve-horn\nmacro fail_real = split @top-big-var recurse fail_real\nmacro go = try fail_rec else fail_real\neval-seq go\nquit\n",
        true,
    );
    assert!(
        log_rec_then_err.contains("in macro 'fail_real'")
            && !log_rec_then_err.contains("in macro 'fail_rec'"),
        "{log_rec_then_err}"
    );

    // 7. Hook loop variable overwrite / shadow names the variable
    let log_hook_err = run_log(
        cnf,
        "macro bad_hook = for h = 1..2 do for h = 1..2 do set search.x = h\nmacro leaf = solve-leaf\neval-seq split 1 recurse leaf after bad_hook\nquit\n",
        true,
    );
    assert!(
        log_hook_err.contains("Loop variable 'h' already bound in hook"),
        "{log_hook_err}"
    );
}

#[test]
fn v44_break_exits_innermost_for_loop_in_nodes_and_hooks() {
    let cnf = "p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n";
    let script = r#"
# Node nested for loop: break exits ONLY inner loop
macro scan = {
  int total = 0 ;
  for outer = 1..3 do {
    for inner = 1..10 do {
      set total = total + 1 ;
      if inner == 2 then break
    }
  } ;
  set search.total = total ;
  # break inside probe's own loop is valid; outer int `p` updated via `set`
  int p = 0 ;
  probe {
    for k = 1..10 do {
      set p = p + 1 ;
      if k == 3 then break
    }
  } ;
  set search.p = p ;
  solve-leaf
}

# Hook for loop with break
macro hook_break = {
  int hits = 0 ;
  for i = 1..10 do {
    set hits = hits + 1 ;
    if i == 3 then break
  } ;
  set search.hook_hits = get(search.hook_hits) + hits
}

macro leaf = solve-leaf
macro with_hook = split 1 recurse leaf after hook_break

eval-seq scan
registers
eval-seq with_hook
registers
quit
"#;
    let log = run_log(cnf, script, true);
    assert!(!log.contains(r#""event":"error""#), "unexpected error:\n{log}");
    assert!(log.contains(r#""total":6"#), "{log}");
    assert!(log.contains(r#""p":3"#), "{log}");
    assert!(log.contains(r#""hook_hits":3"#), "{log}");

    // break outside a loop is rejected in both nodes and hooks
    let err_node = run_log(cnf, "eval-seq break\nquit\n", true);
    assert!(
        err_node.contains("break is only allowed inside a for loop"),
        "{err_node}"
    );
    let err_probe = run_log(cnf, "eval-seq for i = 1..2 do probe { break }\nquit\n", true);
    assert!(
        err_probe.contains("break cannot exit across a probe"),
        "{err_probe}"
    );
    let err_hook = run_log(
        cnf,
        "macro bad = break\nmacro leaf = solve-leaf\neval-seq split 1 recurse leaf after bad\nquit\n",
        true,
    );
    assert!(
        err_hook.contains("break is only allowed inside a for loop in hook"),
        "{err_hook}"
    );
}

#[test]
fn v44_trace_policy_loop_guard_filtering_and_structured_search_events() {
    // Two disjoint 3-var components so factor compact, split, restart, and after hooks all fire
    let cnf = "\
p cnf 6 8
1 2 0
-1 3 0
-2 -3 0
1 -3 0
4 5 0
-4 6 0
-5 -6 0
4 -6 0
";
    let script = r#"
macro hook = {
  set search.returns = get(search.returns) + 1
}

macro inner_scan = {
  int hits = 0 ;
  for i = 1..25 do {
    if i <= 10 then set hits = hits + 1
  }
}

macro policy = {
  inner_scan ;
  if get(search.restarted) == 0 then {
    set search.restarted = 1 ;
    restart
  } else try factor compact recurse policy after hook
  else if active-at-most 2 then solve-leaf
  else split @top-var recurse policy after hook
}

trace-policy policy count=64
trace-policy policy count=64 guards=all only=guard
trace-policy policy count=64 only=search
quit
"#;
    let log = run_log(cnf, script, true);
    assert!(!log.contains(r#""event":"error""#), "unexpected error:\n{log}");

    let traces: Vec<&str> = log
        .lines()
        .filter(|l| l.contains(r#""event":"trace_policy""#))
        .collect();
    assert_eq!(traces.len(), 3, "expected 3 trace_policy outputs:\n{log}");

    // 1. Default guards=top suppresses inner for-loop policy_guard rows (i <= 10)
    assert!(
        !traces[0].contains(r#"Metric(\"i\")"#),
        "default guards=top should omit inner loop guards: {}",
        traces[0]
    );
    // 2. Explicit guards=all includes inner for-loop policy_guard rows
    assert!(
        traces[1].contains(r#"Metric(\"i\")"#),
        "guards=all should include inner loop guards: {}",
        traces[1]
    );
    // 3. only=search emits structured node_enter, restart, factor, split, and after with "data":{...}
    let search_trace = traces[2];
    assert!(search_trace.contains(r#""kind":"node_enter""#), "{search_trace}");
    assert!(search_trace.contains(r#""kind":"restart""#), "{search_trace}");
    assert!(search_trace.contains(r#""kind":"factor""#), "{search_trace}");
    assert!(search_trace.contains(r#""kind":"split""#), "{search_trace}");
    assert!(search_trace.contains(r#""kind":"after""#), "{search_trace}");
    assert!(search_trace.contains(r#""data":{"hook":"hook","child":"#), "{search_trace}");
    assert!(search_trace.contains(r#""split_kind":"factor""#), "{search_trace}");
    assert!(search_trace.contains(r#""restart":1"#), "{search_trace}");
}

#[test]
fn v44_lexical_scoping_int_declares_and_set_mutates() {
    let cnf = "p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n";
    let script = r#"
# Helper macro declares its own local `tmp` without colliding with caller's `tmp`,
# yet can still `set` caller's `total` and be called repeatedly.
macro bump_helper = {
  int tmp = 5 ;
  set total = total + tmp
}

macro test_node_scope = {
  int total = 0 ;
  int tmp = 1000 ;
  int v = 99 ;
  # Shadowing in an inner block reads outer `tmp`, mutates inner `tmp`, and restores outer `tmp` on exit
  {
    int tmp = tmp + 7 ;
    set tmp = tmp + 1 ;
    set search.inner_tmp = tmp
  } ;
  # Shadowing outer non-loop `v` in `for` saves & restores `v`; inner `tmp` shadows outer `tmp` cleanly
  for v = 1..4 do {
    int tmp = v * 10 ;
    set total = total + tmp
  } ;
  # Call helper macro twice: local `tmp` is hygienic and doesn't touch outer `tmp`
  bump_helper ;
  bump_helper ;
  # `probe` opens a lexical scope: inner `tmp` stays local while `set observed = ...` exports out
  int observed = 0 ;
  probe {
    int tmp = 42 ;
    set observed = tmp
  } ;
  set search.total = total ;
  set search.tmp_restored = tmp ;
  set search.v_restored = v ;
  set search.observed = observed ;
  solve-leaf
}

macro hook_scope = {
  int acc = 0 ;
  int k = 77 ;
  int shadow = 50 ;
  {
    int shadow = shadow + 5 ;
    set shadow = shadow + 1 ;
    set search.hook_inner_shadow = shadow
  } ;
  for k = 1..3 do {
    int shadow = k * 2 ;
    set acc = acc + shadow
  } ;
  set search.hook_acc = acc ;
  set search.hook_k = k ;
  set search.hook_shadow = shadow
}

macro leaf = solve-leaf
macro run_hook = split 1 recurse leaf after hook_scope

eval-seq test_node_scope
registers
eval-seq run_hook
registers
quit
"#;
    let log = run_log(cnf, script, true);
    assert!(!log.contains(r#""event":"error""#), "unexpected error:\n{log}");
    // inner_tmp = 1000 + 7 + 1 = 1008; outer tmp restored to 1000; v restored to 99;
    // total = (10 + 20 + 30 + 40) + 5 + 5 = 110; observed = 42
    assert!(log.contains(r#""inner_tmp":1008"#), "{log}");
    assert!(log.contains(r#""tmp_restored":1000"#), "{log}");
    assert!(log.contains(r#""v_restored":99"#), "{log}");
    assert!(log.contains(r#""total":110"#), "{log}");
    assert!(log.contains(r#""observed":42"#), "{log}");
    // Hook: inner_shadow = 56, shadow restored = 50, acc = 2 + 4 + 6 = 12, k restored = 77
    assert!(log.contains(r#""hook_inner_shadow":56"#), "{log}");
    assert!(log.contains(r#""hook_shadow":50"#), "{log}");
    assert!(log.contains(r#""hook_acc":12"#), "{log}");
    assert!(log.contains(r#""hook_k":77"#), "{log}");

    // 1. Same-scope redeclaration via `int` is rejected with actionable guidance to use `set`
    let redecl_node = run_log(cnf, "eval-seq int x = 1 ; int x = 2\nquit\n", true);
    assert!(
        redecl_node.contains("already declared in this scope; use 'set x = ...'"),
        "{redecl_node}"
    );
    let redecl_hook = run_log(
        cnf,
        "macro bad = int x = 1 ; int x = 2 ; set search.x = x\nmacro leaf = solve-leaf\neval-seq split 1 recurse leaf after bad\nquit\n",
        true,
    );
    assert!(
        redecl_hook.contains("already declared in this scope; use 'set x = ...'"),
        "{redecl_hook}"
    );

    // 2. `set` on an undeclared local is rejected in both nodes and hooks
    let undecl_node = run_log(cnf, "eval-seq set nope = 1\nquit\n", true);
    assert!(
        undecl_node.contains("Unknown local integer 'nope'"),
        "{undecl_node}"
    );
    let undecl_hook = run_log(
        cnf,
        "macro bad = set nope = 1\nmacro leaf = solve-leaf\neval-seq split 1 recurse leaf after bad\nquit\n",
        true,
    );
    assert!(
        undecl_hook.contains("Unknown local integer 'nope'"),
        "{undecl_hook}"
    );

    // 3. `set` on an active loop variable is rejected in both nodes and hooks
    let set_loop_node = run_log(cnf, "eval-seq for i = 1..2 do set i = 9\nquit\n", true);
    assert!(
        set_loop_node.contains("Cannot overwrite active loop variable 'i'"),
        "{set_loop_node}"
    );
    let set_loop_hook = run_log(
        cnf,
        "macro bad = for i = 1..2 do set i = 9\nmacro leaf = solve-leaf\neval-seq split 1 recurse leaf after bad\nquit\n",
        true,
    );
    assert!(
        set_loop_hook.contains("Cannot overwrite active loop variable 'i'"),
        "{set_loop_hook}"
    );

    // 4. Inner-only `int` does NOT leak out of `for`, `if`, or `probe`
    for snippet in [
        "eval-seq for i = 1..2 do { int secret = i * 5 } ; set search.x = {secret}\nquit\n",
        "eval-seq if 1 == 1 then int secret = 7 else int secret = 9 ; set search.x = {secret}\nquit\n",
        "eval-seq probe { int secret = 11 } ; set search.x = {secret}\nquit\n",
    ] {
        let leaked = run_log(cnf, snippet, true);
        assert!(
            leaked.contains(r#""event":"error""#),
            "inner variable should not leak for `{snippet}`:\n{leaked}"
        );
    }
}

#[test]
fn v44_argmax_argmin_active_auto_map_original_var_in_compact_components() {
    // Two disjoint 3-variable components:
    //   Comp A: vars {1, 2, 3} -> compact local {1->1, 2->2, 3->3}
    //   Comp B: vars {4, 5, 6} -> compact local {1->4, 2->5, 3->6}
    let cnf = "\
p cnf 6 6
1 2 0
2 3 0
-1 3 0
4 5 0
5 6 0
-4 6 0
";
    let script = r#"
macro comp_pick = {
  int mx = argmax_active(score) ;
  int mn = argmin_active(score) ;
  int mx_orig = original_var(mx) ;
  int mn_orig = original_var(mn) ;
  if mx_orig >= 4 then {
    set search.b_mx_local = mx ;
    set search.b_mx_orig = mx_orig ;
    set search.b_mn_local = mn ;
    set search.b_mn_orig = mn_orig
  } else {
    set search.a_mx_local = mx ;
    set search.a_mx_orig = mx_orig
  } ;
  split {mx} recurse leaf
}

macro leaf = solve-leaf

macro root = {
  # Set distinct root-indexed scores so local IDs in Comp B (1,2,3) would pick WRONG vars if not mapped!
  # Comp A: root 1=100, 2=20, 3=30   => argmax=1 (local 1)
  # Comp B: root 4=10,  5=900, 6=50  => argmax=5 (local 2), argmin=4 (local 1)
  set table.score[1] = 100 ;
  set table.score[2] = 20 ;
  set table.score[3] = 30 ;
  set table.score[4] = 10 ;
  set table.score[5] = 900 ;
  set table.score[6] = 50 ;
  factor compact recurse comp_pick
}

eval-seq --model root
verify-model
registers
quit
"#;
    let log = run_log(cnf, script, true);
    assert!(!log.contains(r#""event":"error""#), "unexpected error:\n{log}");
    assert!(log.contains(r#""verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""event":"verify_model","message":"verified""#), "{log}");
    // Comp A picked local 1 (orig 1, score 100)
    assert!(log.contains(r#""a_mx_local":1"#), "{log}");
    assert!(log.contains(r#""a_mx_orig":1"#), "{log}");
    // Comp B picked local 2 (orig 5, score 900) for argmax and local 1 (orig 4, score 10) for argmin!
    assert!(log.contains(r#""b_mx_local":2"#), "{log}");
    assert!(log.contains(r#""b_mx_orig":5"#), "{log}");
    assert!(log.contains(r#""b_mn_local":1"#), "{log}");
    assert!(log.contains(r#""b_mn_orig":4"#), "{log}");
}



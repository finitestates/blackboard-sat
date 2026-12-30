//! Integration and regression tests for v39 / work-v9:
//! - O(1) metered dense arrays (`scratch[]`, `table.NAME[]`, `clear scratch`, `table_len`, `scratch_len`)
//! - Factor-graph, binding, math, and decision-trail introspection
//! - Pure-Pilot Belief Propagation decimation (`BP-Decide`)
//! - Pure-Pilot Conflict-Driven VSIDS + Phase Saving (`Pilot-VSIDS`) over stateless RFS
//! - Mid-flight `.pilotcp` checkpoint/resume exact cost & table parity
//! - True integer UCB1 bandit with `isqrt`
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
    assert!(
        line.contains(r#""accounting_version":"fuel-v1""#),
        "expected fuel-v1 in audit: {line}"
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

/// Deterministic seeded 3-SAT generator (planted satisfying assignment) for testing.
fn planted_3sat(n: usize, m: usize, seed: u64) -> String {
    let mut state = seed;
    let mut next = || -> u64 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state >> 32
    };
    // Planted assignment: var v is true iff v % 3 != 0
    let truth = |v: usize| v % 3 != 0;
    let mut out = format!("p cnf {n} {m}\n");
    for _ in 0..m {
        let mut vars = [0usize; 3];
        for i in 0..3 {
            loop {
                let v = (next() as usize % n) + 1;
                if !vars[..i].contains(&v) {
                    vars[i] = v;
                    break;
                }
            }
        }
        let mut lits = [0i64; 3];
        let mut sat = false;
        for i in 0..3 {
            let neg = (next() & 1) == 1;
            let val = if neg { !truth(vars[i]) } else { truth(vars[i]) };
            sat |= val;
            lits[i] = if neg { -(vars[i] as i64) } else { vars[i] as i64 };
        }
        if !sat {
            // Flip literal 0 so the clause is satisfied by the planted assignment.
            lits[0] = -lits[0];
        }
        out.push_str(&format!("{} {} {} 0\n", lits[0], lits[1], lits[2]));
    }
    out
}

/// Pigeonhole principle PHP(p, h): p pigeons into h holes (UNSAT when p > h).
fn php_cnf(pigeons: usize, holes: usize) -> String {
    let var = |p: usize, h: usize| -> usize { p * holes + h + 1 };
    let n = pigeons * holes;
    let mut clauses = Vec::new();
    for p in 0..pigeons {
        let row: Vec<String> = (0..holes).map(|h| var(p, h).to_string()).collect();
        clauses.push(format!("{} 0", row.join(" ")));
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                clauses.push(format!("-{} -{} 0", var(p1, h), var(p2, h)));
            }
        }
    }
    format!("p cnf {n} {}\n{}\n", clauses.len(), clauses.join("\n"))
}

#[test]
fn v39_scratch_and_table_arrays_metered_and_bounded() {
    let cnf = "p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n";
    let log = run_log(
        cnf,
        "macro leaf = set search.child_slen = scratch_len ; set search.child_tlen = table_len(scores) ; set search.child_v3 = get(table.scores, 3) ; solve-leaf\n\
         macro go = set scratch[5] = 42 ; set search.s1 = get(scratch, 5) ; set search.s2 = get(scratch, 99) ; set search.slen1 = scratch_len ; clear scratch ; set search.slen2 = scratch_len ; set table.scores[3] = 777 ; set table.scores[10] = get(table.scores, 3) + 23 ; set search.tlen = table_len(scores) ; set search.t10 = get(table.scores, 10) ; split 1 recurse leaf\n\
         eval-seq go\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""s1":42"#), "{log}");
    assert!(log.contains(r#""s2":0"#), "{log}");
    assert!(log.contains(r#""slen1":6"#), "{log}");
    assert!(log.contains(r#""slen2":0"#), "{log}");
    assert!(log.contains(r#""tlen":11"#), "{log}");
    assert!(log.contains(r#""t10":800"#), "{log}");
    // Scratch is node-local (starts empty at child); tables persist across nodes.
    assert!(log.contains(r#""child_slen":0"#), "{log}");
    assert!(log.contains(r#""child_tlen":11"#), "{log}");
    assert!(log.contains(r#""child_v3":777"#), "{log}");
    assert!(log.contains(r#""tables":{"scores":{"len":11}}"#), "{log}");
    assert_audit_ok(&log);

    // Out-of-bounds and invalid table names are rejected cleanly.
    for bad in [
        "eval-seq set scratch[-1] = 1\n",
        "eval-seq set table.scores[-1] = 1\n",
        "eval-seq set table.123[0] = 1\n",
        "eval-seq set scratch[1048576] = 1\n",
        "eval-seq clear other\n",
    ] {
        let err = run_log(cnf, bad);
        assert!(err.contains(r#""event":"error""#), "expected error for `{bad}`: {err}");
    }
}

#[test]
fn v39_factor_graph_bindings_math_and_mutable_locals() {
    let cnf = "p cnf 5 3\n1 0\n-1 2 -3 0\n3 4 5 0\n";
    let log = run_log(
        cnf,
        "macro inspect_fg = \
            set search.nv = num_vars ; \
            set search.cc = clause_count ; \
            set search.uc = unit_count ; \
            set search.u0 = unit_lit(0) ; \
            set search.cl0 = clause_len(0) ; \
            set search.c0l2 = clause_lit(0, 2) ; \
            set search.a1_before = var_active(1) ; \
            set search.a2_before = var_active(2) ; \
            let top = @top-var ; \
            set search.tv = var(top) ; \
            set search.tl = lit(top) ; \
            set search.lv = lit_var(-42) ; \
            set search.ls1 = lit_sign(-42) ; \
            set search.ls2 = lit_sign(42) ; \
            set search.ls0 = lit_sign(0) ; \
            set search.ab = abs(-19) ; \
            set search.sq0 = isqrt(0) ; \
            set search.sq1 = isqrt(1) ; \
            set search.sq2 = isqrt(100) ; \
            set search.sq3 = isqrt(99) ; \
            int acc = 0 ; \
            for i = 5..1 do { set acc = acc + 999 } ; \
            for c = 0..clause_count - 1 do { \
                for j = 0..clause_len(c) - 1 do { \
                    int l = clause_lit(c, j) ; \
                    if l > 0 then set acc = acc + l \
                } \
            } ; \
            set search.pos_sum = acc ; \
            pass t0 ; \
            set search.a1_after = var_active(1) ; \
            solve-leaf\n\
         eval-seq inspect_fg\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""nv":5"#), "{log}");
    assert!(log.contains(r#""cc":2"#), "{log}");
    assert!(log.contains(r#""uc":1"#), "{log}");
    assert!(log.contains(r#""u0":1"#), "{log}");
    assert!(log.contains(r#""cl0":3"#), "{log}");
    assert!(log.contains(r#""c0l2":-3"#), "{log}");
    assert!(log.contains(r#""a1_before":1"#), "{log}");
    assert!(log.contains(r#""a2_before":1"#), "{log}");
    assert!(log.contains(r#""lv":42"#), "{log}");
    assert!(log.contains(r#""ls1":-1"#), "{log}");
    assert!(log.contains(r#""ls2":1"#), "{log}");
    assert!(log.contains(r#""ls0":0"#), "{log}");
    assert!(log.contains(r#""ab":19"#), "{log}");
    assert!(log.contains(r#""sq0":0"#), "{log}");
    assert!(log.contains(r#""sq1":1"#), "{log}");
    assert!(log.contains(r#""sq2":10"#), "{log}");
    assert!(log.contains(r#""sq3":9"#), "{log}");
    // Positive literals across the 2 non-unit clauses: 2 + 3 + 4 + 5 = 14 (empty 5..1 loop ran 0 times).
    assert!(log.contains(r#""pos_sum":14"#), "{log}");
    // Active-variable cache was invalidated by `pass t0` (unit 1 propagated out).
    assert!(log.contains(r#""a1_after":0"#), "{log}");
    assert_audit_ok(&log);

    // Overwriting an active `for` loop variable is rejected.
    let bad = run_log(cnf, "eval-seq for i = 1..3 do { int i = 5 }\n");
    assert!(bad.contains(r#""event":"error""#), "{bad}");
}

#[test]
fn v39_pure_pilot_belief_propagation_decimation() {
    // 26-variable planted 3-SAT near threshold (~4.0 ratio): forces splitting past leaf limit 14.
    let cnf = planted_3sat(26, 104, 0xBEEF_1234);
    let script = "\
macro bp_decide = \
  pass t0 ; \
  if active-at-most 12 then solve-leaf else { \
    clear scratch ; \
    int nv = num_vars ; \
    for iter = 1..2 do { \
      for v = 1..nv do set scratch[nv + v] = 0 ; \
      for c = 0..clause_count - 1 do { \
        int k = clause_len(c) ; \
        for j = 0..k - 1 do { \
          int lj = clause_lit(c, j) ; \
          int vj = lit_var(lj) ; \
          int sj = lit_sign(lj) ; \
          int pf = 1000 ; \
          for r = 0..k - 1 do { \
            if r != j then { \
              int lr = clause_lit(c, r) ; \
              int vr = lit_var(lr) ; \
              int sr = lit_sign(lr) ; \
              set pf = (pf * (1000 - sr * get(scratch, vr))) / 2000 \
            } \
          } ; \
          set scratch[nv + vj] = get(scratch, nv + vj) + sj * pf \
        } \
      } ; \
      for v = 1..nv do { \
        if var_active(v) == 1 then { \
          int raw = clamp(get(scratch, nv + v), -1000, 1000) ; \
          set scratch[v] = clamp((get(scratch, v) + raw) / 2, -950, 950) \
        } \
      } \
    } ; \
    int best_v = 0 ; \
    int best_mag = -1 ; \
    int best_lit = 0 ; \
    for v = 1..nv do { \
      if var_active(v) == 1 then { \
        int b = get(scratch, v) ; \
        int mag = abs(b) ; \
        if mag > best_mag then { \
          set best_mag = mag ; \
          set best_v = v ; \
          if b < 0 then set best_lit = -v else set best_lit = v \
        } \
      } \
    } ; \
    split {best_lit} recurse bp_decide \
  }\n\
eval-seq bp_decide\n\
audit-work\n";
    let log = run_log(&cnf, script);
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""verdict":"SAT""#), "{log}");
    let eval_row = log
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    assert!(
        field_u64(eval_row, "policy_splits") >= 1,
        "expected BP decimation to split: {eval_row}"
    );
    assert_audit_ok(&log);
}

#[test]
fn v39_pure_pilot_vsids_phase_saving_and_checkpoint_parity() {
    // PHP(5, 4): 20 vars, 45 clauses, UNSAT. Forces real branching & conflicts past leaf limit 8.
    let unsat_cnf = php_cnf(5, 4);
    let vsids_defs = "\
macro bump = \
  if last_child_conflict == 1 then { \
    set search.conflicts = get(search.conflicts) + 1 ; \
    if last_child_var > 0 then { \
      set table.act[last_child_var] = get(table.act, last_child_var) + 200 ; \
      set table.phase[last_child_var] = -lit_sign(last_child_lit) \
    } ; \
    for d = 0..path_depth - 1 do { \
      int tv = lit_var(path_lit(d)) ; \
      if tv > 0 then set table.act[tv] = get(table.act, tv) + 100 \
    } ; \
    if get(search.conflicts) % 4 == 0 then { \
      for v = 1..table_len(act) - 1 do { \
        set table.act[v] = (get(table.act, v) * 3) / 4 \
      } \
    } \
  } else { \
    if last_child_var > 0 then set table.phase[last_child_var] = lit_sign(last_child_lit) \
  }\n\
macro vsids = \
  pass t0 ; \
  if active-at-most 8 then solve-leaf else { \
    int nv = num_vars ; \
    int best_v = 0 ; \
    int best_score = -1 ; \
    for v = 1..nv do { \
      if var_active(v) == 1 then { \
        int sc = get(table.act, v) ; \
        if sc > best_score then { \
          set best_score = sc ; \
          set best_v = v \
        } \
      } \
    } ; \
    int ph = get(table.phase, best_v) ; \
    int best_lit = best_v ; \
    if ph < 0 then set best_lit = -best_v ; \
    split {best_lit} recurse vsids after bump \
  }\n";

    // 1. Full uninterrupted UNSAT run.
    let full = run_log(
        &unsat_cnf,
        &format!("{vsids_defs}eval-seq vsids\nregisters\naudit-work\n"),
    );
    assert!(!full.contains(r#""event":"error""#), "{full}");
    assert!(full.contains(r#""verdict":"UNSAT""#), "{full}");
    assert!(full.contains(r#""act":{"len":"#), "{full}");
    assert!(full.contains(r#""phase":{"len":"#), "{full}");
    assert_audit_ok(&full);
    let full_eval = full
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    let full_cost = field_u64(full_eval, "total_cost");
    assert!(full_cost > 10_000, "unexpectedly tiny run: {full_eval}");

    // 2. Mid-flight checkpoint save & resume in a fresh session must match total_cost exactly!
    let cp_path = std::env::temp_dir().join(format!("v39-vsids-{}.pilotcp", std::process::id()));
    let cut = full_cost / 2;
    let paused = run_log(
        &unsat_cnf,
        &format!(
            "{vsids_defs}cutoff-total {cut}\neval-seq vsids\ncheckpoint mid\nsave-checkpoint mid {}\n",
            cp_path.display()
        ),
    );
    assert!(!paused.contains(r#""event":"error""#), "{paused}");
    assert!(paused.contains(r#""verdict":"CUTOFF""#), "{paused}");

    let resumed = run_log(
        &unsat_cnf,
        &format!(
            "load-checkpoint mid {}\ncutoff-total off\nresume mid 10000000\nregisters\naudit-work\n",
            cp_path.display()
        ),
    );
    let _ = std::fs::remove_file(&cp_path);
    assert!(!resumed.contains(r#""event":"error""#), "{resumed}");
    assert!(resumed.contains(r#""verdict":"UNSAT""#), "{resumed}");
    assert_audit_ok(&resumed);
    let res_row = resumed
        .lines()
        .find(|l| l.contains(r#""event":"resume""#))
        .unwrap();
    let res_cost = field_u64(res_row, "total_cost");
    assert_eq!(
        res_cost, full_cost,
        "VSIDS checkpoint resume cost ({res_cost}) != uninterrupted cost ({full_cost})"
    );

    // 3. Also verify SAT + witness lifting with Pilot-VSIDS on a planted 3-SAT instance.
    let sat_cnf = planted_3sat(24, 96, 0xCAFE_5678);
    let sat_log = run_log(&sat_cnf, &format!("{vsids_defs}eval-seq vsids\naudit-work\n"));
    assert!(!sat_log.contains(r#""event":"error""#), "{sat_log}");
    assert!(sat_log.contains(r#""verdict":"SAT""#), "{sat_log}");
    assert_audit_ok(&sat_log);
}

#[test]
fn v39_true_integer_ucb1_bandit_with_isqrt() {
    let cnf = php_cnf(5, 4);
    let log = run_log(
        &cnf,
        "macro reward_hook = \
           int arm = get(path.arm) ; \
           set table.pulls[arm] = get(table.pulls, arm) + 1 ; \
           set search.total_pulls = get(search.total_pulls) + 1 ; \
           set table.reward[arm] = get(table.reward, arm) + last_child_removed\n\
         macro arm0 = set path.arm = 0 ; try split @top-bal-var recurse ucb after reward_hook else split @top-var recurse ucb after reward_hook\n\
         macro arm1 = set path.arm = 1 ; try split @top-var recurse ucb after reward_hook else split @top-bal-var recurse ucb after reward_hook\n\
         macro ucb = \
           pass t0 ; \
           if active-at-most 8 then solve-leaf else { \
             int p0 = get(table.pulls, 0) ; \
             int p1 = get(table.pulls, 1) ; \
             if p0 == 0 then arm0 else if p1 == 0 then arm1 else { \
               int tot = get(search.total_pulls) ; \
               int u0 = (get(table.reward, 0) * 100) / p0 + 20 * isqrt((100 * tot) / p0) ; \
               int u1 = (get(table.reward, 1) * 100) / p1 + 20 * isqrt((100 * tot) / p1) ; \
               if u1 > u0 then arm1 else arm0 \
             } \
           }\n\
         eval-seq ucb\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""verdict":"UNSAT""#), "{log}");
    assert!(log.contains(r#""pulls":{"len":2}"#), "{log}");
    assert!(log.contains(r#""reward":{"len":2}"#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn v39_hook_safety_and_eager_validation() {
    let cnf = "p cnf 3 2\n1 2 0\n2 3 0\n";
    for bad_hook in [
        "set scratch[0] = 1",
        "set search.x = clause_len(0)",
        "set search.x = clause_lit(0, 0)",
        "set search.x = var_active(1)",
        "set search.x = num_vars",
        "set search.x = get(scratch, 0)",
        "for i = 0..2 do { int i = 5 }",
    ] {
        let log = run_log(
            cnf,
            &format!(
                "macro leaf = solve-leaf\n\
                 macro bad = {bad_hook}\n\
                 eval-seq split 1 recurse leaf after bad\n"
            ),
        );
        assert!(
            log.contains(r#""event":"error""#),
            "expected hook validation/runtime error for `{bad_hook}`: {log}"
        );
    }
    // Direct bracket read of scratch inside hook must also be rejected eagerly.
    let bad_bracket = run_log(
        cnf,
        "macro leaf = solve-leaf\n\
         macro bad = set search.x = scratch[0]\n\
         eval-seq split 1 recurse leaf after bad\n",
    );
    assert!(bad_bracket.contains(r#""event":"error""#), "{bad_bracket}");
}

#[test]
fn v39_both_arms_if_else_locals_and_cross_macro_int_visibility() {
    let cnf = "p cnf 4 2\n1 2 0\n3 4 0\n";
    // Declare before `if` and update via `set` in both arms; caller `x` is visible in subsequent guards and macros.
    let log = run_log(
        cnf,
        "macro check = if x == 7 then set search.from_macro = x else set search.from_macro = -1\n\
         macro hook = int h = 0 ; if last_child_conflict == 1 then set h = 11 else set h = 22 ; set search.h = h\n\
         macro leaf = solve-leaf\n\
         macro go = \
           int x = 0 ; \
           if 1 == 1 then set x = 7 else set x = 9 ; \
           if x == 7 then set search.ok = 1 else set search.ok = 0 ; \
           check ; \
           split 1 recurse leaf after hook\n\
         eval-seq go\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""ok":1"#), "{log}");
    assert!(log.contains(r#""from_macro":7"#), "{log}");
    assert!(log.contains(r#""h":22"#), "{log}");
    assert_audit_ok(&log);

    // Defining `only_yes` inside an `if` arm stays scoped to that arm and is rejected in subsequent guards.
    let err_one_arm = run_log(
        cnf,
        "eval-seq if 1 == 1 then int only_yes = 1 ; if only_yes == 1 then noop\n",
    );
    assert!(err_one_arm.contains(r#""event":"error""#), "{err_one_arm}");

    // Calling `check` without `x` defined in the caller must still fail eagerly.
    let err_missing = run_log(
        cnf,
        "macro check = if x == 7 then noop\neval-seq check\n",
    );
    assert!(err_missing.contains(r#""event":"error""#), "{err_missing}");
}

#[test]
fn v39_direct_bracket_read_syntax_matches_get() {
    let cnf = "p cnf 4 3\n1 2 0\n-1 2 0\n3 4 0\n";
    let log = run_log(
        cnf,
        "macro hook = set table.act[last_child_var] = table.act[last_child_var] + 50 ; set search[2] = search[2] + 1\n\
         macro leaf = if path[1] == 9 and table.act[1] == 5 then set search.child_ok = 1 ; solve-leaf\n\
         macro go = \
           set scratch[1] = 10 ; \
           set scratch[2] = 35 ; \
           set path[1] = 9 ; \
           set table.act[1] = 5 ; \
           int diff = abs(scratch[1] - scratch[2]) ; \
           if scratch[2] > scratch[1] and table.act[1] == 5 and path[1] == 9 then set search.diff = diff ; \
           split 1 recurse leaf after hook\n\
         eval-seq go\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""diff":25"#), "{log}");
    assert!(log.contains(r#""child_ok":1"#), "{log}");
    assert!(log.contains(r#""_2":1"#), "{log}");
    assert_audit_ok(&log);
}

#[test]
fn v39_shared_ranked_selector_cache_for_top_selectors() {
    let cnf = planted_3sat(30, 120, 0x1234_5678);
    let one = run_log(&cnf, "eval-seq let a1 = @top-bal-var#1 ; noop\naudit-work\n");
    let four = run_log(
        &cnf,
        "eval-seq let a1 = @top-bal-var#1 ; let a2 = @top-bal-var#2 ; let a3 = @top-bal-var#3 ; let a4 = @top-bal-var#4 ; \
         set search.v1 = var(a1) ; set search.v2 = var(a2) ; set search.v3 = var(a3) ; set search.v4 = var(a4) ; noop\n\
         registers\naudit-work\n",
    );
    assert!(!one.contains(r#""event":"error""#), "{one}");
    assert!(!four.contains(r#""event":"error""#), "{four}");
    assert_audit_ok(&one);
    assert_audit_ok(&four);
    let row1 = one.lines().find(|l| l.contains(r#""event":"eval_seq""#)).unwrap();
    let row4 = four.lines().find(|l| l.contains(r#""event":"eval_seq""#)).unwrap();
    let sel1 = field_u64(row1, "selector_cost");
    let sel4 = field_u64(row4, "selector_cost");
    // Shared ranked discovery means ranks #2..#4 pay only O(1) cache hits instead of 4x rescans.
    assert!(
        sel4 < sel1 * 2,
        "expected shared ranked discovery cache: 1-rank={sel1}, 4-ranks={sel4}"
    );
}

#[test]
fn v39_dynamic_rup_slice_and_recoverable_not_rup() {
    // Clauses (1 2) and (-1 2) entail unit (2), so (2 3) is RUP while (3 4) is NOT RUP.
    let cnf = "p cnf 4 3\n1 2 0\n-1 2 0\n-3 4 0\n";
    let log = run_log(
        cnf,
        "eval-seq \
           set scratch[0] = 2 ; set scratch[1] = 0 ; set scratch[2] = 3 ; \
           add-clause --rup-scratch 0..2 ; \
           set table.cand[0] = 3 ; set table.cand[1] = 4 ; \
           try add-clause --rup-table cand 0..1 else set search.recovered = 1 ; \
           solve-leaf\n\
         fallbacks\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""recovered":1"#), "{log}");
    assert!(log.contains(r#""not_rup":1"#), "{log}");
    assert_audit_ok(&log);

    // End-to-end conflict trail recorded into table.conf and attempted via --rup-table inside UNSAT search.
    let unsat = php_cnf(4, 3);
    let cd = run_log(
        &unsat,
        "macro bump = \
           if last_child_conflict == 1 then { \
             for d = 0..path_depth - 1 do set table.conf[d] = -path_lit(d) ; \
             set table.conf[path_depth] = -last_child_lit ; \
             set search.clen = path_depth + 1 \
           }\n\
         macro go = \
           pass t0 ; \
           if get(search.clen) > 0 then { \
             int len = get(search.clen) ; \
             set search.clen = 0 ; \
             try add-clause --rup-table conf 0..len - 1 else noop ; \
             pass t0 \
           } ; \
           if active-at-most 6 then solve-leaf else split @top-var recurse go after bump\n\
         eval-seq go\n\
         audit-work\n",
    );
    assert!(!cd.contains(r#""event":"error""#), "{cd}");
    assert!(cd.contains(r#""verdict":"UNSAT""#), "{cd}");
    assert_audit_ok(&cd);
}


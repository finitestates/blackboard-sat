//! Integration and regression tests for v40 / work-v12-a:
//! 1. AND-component factoring (`factor recurse`, `components`, witness merge, UNSAT short-circuit, checkpoint parity)
//! 2. Multi-literal cube partitions (`cubesplit @split:<rule>`, verified explicit & RUP covers, checkpoint parity)
//! 3. Composable read-only `probe { ... }` blocks (zero-UP `assume`, lookahead, verified-model SAT shortcut, exploratory safety)
//! 4. Candidate-model exit (`try-model`) & pure-Pilot WalkSAT
//! 5. Occurrence-list & degree introspection (`var_pos_deg`, `var_neg_deg`, `var_bin_deg`, `lit_occ_count`, `lit_occ_clause`)
//! 6. Search-wide restarts (`restart` + checkpoint parity, `portfolio --keep-tables`)
//! 7. Algebraic & ergonomic completeness (`binding_len`/`binding_lit`, bitwise + `hash`, `del-clause --rup`, `is_2sat`/`is_horn`, `solve-2sat`/`solve-horn`).

use blackboard_sat::lit::Formula;
use blackboard_sat::pilot::{run_pilot_io, PilotConfig};
use std::io::Cursor;

fn run_log(cnf: &str, script: &str) -> String {
    let formula = Formula::parse_dimacs(cnf).expect("parse DIMACS");
    let cfg = PilotConfig {
        solo: true,
        json_mode: true,
        ..Default::default()
    };
    let mut out = Vec::new();
    run_pilot_io(formula, cfg, Cursor::new(script), &mut out);
    String::from_utf8(out).expect("utf8")
}

fn assert_audit_ok(log: &str) {
    let line = log
        .lines()
        .rev()
        .find(|l| l.contains(r#""event":"audit_work""#))
        .unwrap_or_else(|| panic!("audit_work missing in:\n{log}"));
    assert!(
        line.contains(r#""consistent":true"#),
        "audit failed: {line}"
    );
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
        assert!(line.contains(delta), "missing {delta} in {line}");
    }
}

fn eval_seq_field(log: &str, field: &str) -> Option<u64> {
    let line = log
        .lines()
        .rev()
        .find(|l| l.contains(r#""event":"eval_seq""#) || l.contains(r#""event":"resume""#))?;
    let needle = format!(r#""{field}":"#);
    let rest = line.split(&needle).nth(1)?;
    let num: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    num.parse().ok()
}

fn generate_php(pigeons: usize, holes: usize) -> String {
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let var = |p: usize, h: usize| -> i32 { (p * holes + h + 1) as i32 };
    for p in 0..pigeons {
        clauses.push((0..holes).map(|h| var(p, h)).collect());
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                clauses.push(vec![-var(p1, h), -var(p2, h)]);
            }
        }
    }
    let mut out = format!("p cnf {} {}\n", pigeons * holes, clauses.len());
    for cl in clauses {
        for l in cl {
            out.push_str(&format!("{l} "));
        }
        out.push_str("0\n");
    }
    out
}

fn generate_planted_3sat(n: usize, m: usize, seed: u64) -> String {
    let mut s = seed;
    let mut next_u64 = || {
        s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    let mut planted = vec![false; n + 1];
    for v in 1..=n {
        planted[v] = (next_u64() & 1) == 1;
    }
    let mut out = format!("p cnf {n} {m}\n");
    for _ in 0..m {
        let mut vars = [0usize; 3];
        vars[0] = (next_u64() as usize % n) + 1;
        loop {
            let v = (next_u64() as usize % n) + 1;
            if v != vars[0] {
                vars[1] = v;
                break;
            }
        }
        loop {
            let v = (next_u64() as usize % n) + 1;
            if v != vars[0] && v != vars[1] {
                vars[2] = v;
                break;
            }
        }
        let mut lits = [0i32; 3];
        let mut sat = false;
        for i in 0..3 {
            let neg = (next_u64() & 1) == 1;
            lits[i] = if neg {
                -(vars[i] as i32)
            } else {
                vars[i] as i32
            };
            if planted[vars[i]] ^ neg {
                sat = true;
            }
        }
        if !sat {
            lits[0] = -lits[0];
        }
        out.push_str(&format!("{} {} {} 0\n", lits[0], lits[1], lits[2]));
    }
    out
}

#[test]
fn v40_factor_components_sat_merge_unsat_shortcircuit_and_checkpoint_parity() {
    // 3 disjoint SAT components:
    // Comp A (vars 1..4), Comp B (vars 5..8), Comp C (vars 9..12)
    let cnf_sat = "\
p cnf 12 12
1 2 3 0
-1 2 4 0
-2 3 -4 0
1 -3 4 0
5 6 7 0
-5 6 8 0
-6 7 -8 0
5 -7 8 0
9 10 11 0
-9 10 12 0
-10 11 -12 0
9 -11 12 0
";
    let log = run_log(
        cnf_sat,
        "macro comp_solve = pass t0 ; if n <= 2 then solve-leaf else split @top-var recurse comp_solve\n\
         macro root = set search.comps = components ; if components > 1 then factor recurse comp_solve else comp_solve\n\
         eval-seq root\n\
         registers\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""verdict":"SAT""#), "{log}");
    assert!(log.contains(r#""comps":3"#), "{log}");
    assert!(
        log.contains(r#""event":"verify_model","message":"verified""#),
        "{log}"
    );
    assert_audit_ok(&log);

    // Disjoint UNSAT short-circuit: tiny 2-var UNSAT block + 2 larger blocks.
    // Smallest component is sorted first and refuted immediately without touching blocks 2 & 3.
    let cnf_unsat = "\
p cnf 14 16
1 2 0
1 -2 0
-1 2 0
-1 -2 0
3 4 5 0
-3 4 6 0
-4 5 7 0
3 -5 8 0
-6 -7 8 0
3 6 -8 0
9 10 11 0
-9 10 12 0
-10 11 13 0
9 -11 14 0
-12 -13 14 0
9 12 -14 0
";
    let log_u = run_log(
        cnf_unsat,
        "macro comp_solve = pass t0 ; if n <= 2 then solve-leaf else split @top-var recurse comp_solve\n\
         eval-seq factor recurse comp_solve\n\
         audit-work\n",
    );
    assert!(!log_u.contains(r#""event":"error""#), "{log_u}");
    assert!(log_u.contains(r#""verdict":"UNSAT""#), "{log_u}");
    let nodes = eval_seq_field(&log_u, "policy_nodes").unwrap();
    assert!(
        nodes <= 4,
        "expected UNSAT short-circuit in <= 4 policy nodes, got {nodes}: {log_u}"
    );
    assert_audit_ok(&log_u);

    // Recoverable `single_component` on connected formula.
    let cnf_single = "p cnf 3 2\n1 2 0\n2 3 0\n";
    let log_s = run_log(
        cnf_single,
        "macro s = solve-leaf\n\
         eval-seq try factor recurse s else solve-leaf\n\
         fallbacks\n\
         audit-work\n",
    );
    assert!(!log_s.contains(r#""event":"error""#), "{log_s}");
    assert!(log_s.contains(r#""verdict":"SAT""#), "{log_s}");
    assert!(log_s.contains(r#""single_component":1"#), "{log_s}");
    assert_audit_ok(&log_s);

    // Checkpoint/resume parity across mid-flight `factor recurse` cutoff!
    let full = run_log(
        cnf_sat,
        "macro comp_solve = pass t0 ; if n <= 1 then solve-leaf else split @top-var recurse comp_solve\n\
         eval-seq factor recurse comp_solve\n\
         audit-work\n",
    );
    let full_cost = eval_seq_field(&full, "total_cost").unwrap();
    assert!(full.contains(r#""verdict":"SAT""#), "{full}");
    assert_audit_ok(&full);

    let cp_path = std::env::temp_dir().join(format!("v40-factor-{}.pilotcp", std::process::id()));
    let cut = (full_cost / 2).max(1);
    let paused = run_log(
        cnf_sat,
        &format!(
            "macro comp_solve = pass t0 ; if n <= 1 then solve-leaf else split @top-var recurse comp_solve\n\
             cutoff-total {cut}\n\
             eval-seq factor recurse comp_solve\n\
             checkpoint fcp\n\
             save-checkpoint fcp {}\n",
            cp_path.display()
        ),
    );
    assert!(!paused.contains(r#""event":"error""#), "{paused}");
    assert!(paused.contains(r#""verdict":"CUTOFF""#), "{paused}");

    let resumed = run_log(
        cnf_sat,
        &format!(
            "load-checkpoint fcp {}\n\
             cutoff-total off\n\
             resume fcp 10000000\n\
             verify-model\n\
             audit-work\n",
            cp_path.display()
        ),
    );
    let _ = std::fs::remove_file(&cp_path);
    assert!(!resumed.contains(r#""event":"error""#), "{resumed}");
    assert!(resumed.contains(r#""verdict":"SAT""#), "{resumed}");
    assert!(
        resumed.contains(r#""event":"verify_model","message":"verified""#),
        "{resumed}"
    );
    let resumed_cost = eval_seq_field(&resumed, "total_cost").unwrap();
    assert_eq!(
        full_cost, resumed_cost,
        "factor checkpoint cost parity mismatch"
    );
    assert_audit_ok(&resumed);
}

#[test]
fn v40_cubesplit_rule_explicit_rup_cover_rejection_and_checkpoint_parity() {
    let php = generate_php(4, 3);
    // 1. `@split:sp-cube4` on PHP(4,3) UNSAT
    let log_rule = run_log(
        &php,
        "macro s = pass t0 ; if n <= 4 then solve-leaf else cubesplit @split:sp-cube4 recurse s\n\
         eval-seq s\n\
         audit-work\n",
    );
    assert!(!log_rule.contains(r#""event":"error""#), "{log_rule}");
    assert!(log_rule.contains(r#""verdict":"UNSAT""#), "{log_rule}");
    assert_audit_ok(&log_rule);

    // 2. Explicit 2-ply tautology cover + witness lifting on SAT formula
    let sat_cnf = generate_planted_3sat(14, 52, 42);
    let log_exp = run_log(
        &sat_cnf,
        "macro leaf = pass t0 ; if n <= 6 then solve-leaf else split @top-var recurse leaf\n\
         eval-seq cubesplit 1 2 | 1 -2 | -1 3 | -1 -3 recurse leaf\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_exp.contains(r#""event":"error""#), "{log_exp}");
    assert!(log_exp.contains(r#""verdict":"SAT""#), "{log_exp}");
    assert!(
        log_exp.contains(r#""event":"verify_model","message":"verified""#),
        "{log_exp}"
    );
    assert_audit_ok(&log_exp);

    // 3. Monien-Speckenmeyer cover verified via RUP against clause (1 2 3)
    let ms_cnf = "p cnf 5 5\n1 2 3 0\n-1 4 5 0\n-2 4 -5 0\n-3 -4 5 0\n-3 -4 -5 0\n";
    let log_ms = run_log(
        ms_cnf,
        "macro s = pass t0 ; solve-leaf\n\
         eval-seq cubesplit 1 | -1 2 | -1 -2 3 recurse s\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_ms.contains(r#""event":"error""#), "{log_ms}");
    assert!(log_ms.contains(r#""verdict":"SAT""#), "{log_ms}");
    assert!(
        log_ms.contains(r#""event":"verify_model","message":"verified""#),
        "{log_ms}"
    );
    assert_audit_ok(&log_ms);

    // 4. Incomplete cube cover rejected cleanly as recoverable `incomplete_cover`
    let log_bad = run_log(
        "p cnf 4 2\n1 2 3 0\n-1 3 4 0\n",
        "macro s = solve-leaf\n\
         eval-seq try cubesplit 1 2 | -1 2 recurse s else solve-leaf\n\
         fallbacks\n\
         audit-work\n",
    );
    assert!(!log_bad.contains(r#""event":"error""#), "{log_bad}");
    assert!(log_bad.contains(r#""verdict":"SAT""#), "{log_bad}");
    assert!(log_bad.contains(r#""incomplete_cover":1"#), "{log_bad}");
    assert_audit_ok(&log_bad);

    // 5. Checkpoint/resume parity across `cubesplit`
    let full = run_log(
        &php,
        "macro s = pass t0 ; if n <= 4 then solve-leaf else cubesplit @split:sp-cube4 recurse s\n\
         eval-seq s\n\
         audit-work\n",
    );
    let full_cost = eval_seq_field(&full, "total_cost").unwrap();
    let cp_path = std::env::temp_dir().join(format!("v40-cube-{}.pilotcp", std::process::id()));
    let cut = (full_cost / 2).max(1);
    let paused = run_log(
        &php,
        &format!(
            "macro s = pass t0 ; if n <= 4 then solve-leaf else cubesplit @split:sp-cube4 recurse s\n\
             cutoff-total {cut}\n\
             eval-seq s\n\
             checkpoint ccp\n\
             save-checkpoint ccp {}\n",
            cp_path.display()
        ),
    );
    assert!(paused.contains(r#""verdict":"CUTOFF""#), "{paused}");
    let resumed = run_log(
        &php,
        &format!(
            "load-checkpoint ccp {}\n\
             cutoff-total off\n\
             resume ccp 10000000\n\
             audit-work\n",
            cp_path.display()
        ),
    );
    let _ = std::fs::remove_file(&cp_path);
    assert!(!resumed.contains(r#""event":"error""#), "{resumed}");
    assert!(resumed.contains(r#""verdict":"UNSAT""#), "{resumed}");
    assert_eq!(full_cost, eval_seq_field(&resumed, "total_cost").unwrap());
    assert_audit_ok(&resumed);
}

#[test]
fn v40_probe_read_only_lookahead_sat_shortcut_and_soundness_guards() {
    // 1. Failed literal detection via `probe { assume 1 ; pass t0 }` vs pure `probe { assume 1 }`
    let fl_cnf = "p cnf 3 4\n-1 2 0\n-1 -2 0\n-1 3 0\n2 3 0\n";
    let log_fl = run_log(
        fl_cnf,
        "macro test_fl = \
            int before_m = m ; \
            probe { assume 1 } ; \
            set search.raw_status = probe_status ; \
            set search.raw_m = probe_m_after ; \
            probe { assume 1 ; pass t0 } ; \
            set search.up_status = probe_status ; \
            set search.parent_m_after = m ; \
            if probe_status == -1 then add-clause --rup -1 ; \
            pass t0 ; \
            solve-leaf\n\
         eval-seq test_fl\n\
         registers\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_fl.contains(r#""event":"error""#), "{log_fl}");
    assert!(log_fl.contains(r#""raw_status":0"#), "{log_fl}");
    assert!(log_fl.contains(r#""up_status":-1"#), "{log_fl}");
    assert!(log_fl.contains(r#""parent_m_after":4"#), "{log_fl}");
    assert!(log_fl.contains(r#""verdict":"SAT""#), "{log_fl}");
    assert!(
        log_fl.contains(r#""event":"verify_model","message":"verified""#),
        "{log_fl}"
    );
    assert_audit_ok(&log_fl);

    // 2. Verified-model SAT shortcut directly from `probe { assume 1 }`!
    let easy_sat = "p cnf 3 2\n1 2 0\n1 -3 0\n";
    let log_sc = run_log(
        easy_sat,
        "eval-seq probe { assume 1 } ; noop\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_sc.contains(r#""event":"error""#), "{log_sc}");
    assert!(log_sc.contains(r#""verdict":"SAT""#), "{log_sc}");
    assert!(
        log_sc.contains(r#""event":"verify_model","message":"verified""#),
        "{log_sc}"
    );
    assert_audit_ok(&log_sc);

    // 3. Exploratory `del-clause` inside `probe` on an UNSAT formula MUST NOT falsely promote SAT!
    let tiny_unsat = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
    let log_guard = run_log(
        tiny_unsat,
        "eval-seq probe { del-clause 0 ; solve-2sat } ; pass t0 ; solve-leaf\n\
         audit-work\n",
    );
    assert!(!log_guard.contains(r#""event":"error""#), "{log_guard}");
    assert!(log_guard.contains(r#""verdict":"UNSAT""#), "{log_guard}");
    assert_audit_ok(&log_guard);

    // 4. Persistent memory writes and split inside `probe` are rejected!
    let err_write = run_log(
        easy_sat,
        "eval-seq probe { set search.bad = 1 } ; solve-leaf\n",
    );
    assert!(err_write.contains(r#""event":"error""#), "{err_write}");
    let err_table = run_log(
        easy_sat,
        "eval-seq probe { set table.bad[0] = 1 } ; solve-leaf\n",
    );
    assert!(err_table.contains(r#""event":"error""#), "{err_table}");
    let err_split = run_log(
        easy_sat,
        "macro s = solve-leaf\neval-seq probe { split 1 recurse s } ; solve-leaf\n",
    );
    assert!(err_split.contains(r#""event":"error""#), "{err_split}");

    // 5. Pure-Pilot March-style lookahead using `probe { assume {v} ; normalize fixpoint compact plain }` solving PHP(4,3)!
    let php = generate_php(4, 3);
    let log_la = run_log(
        &php,
        "macro lookahead = \
            pass t0 ; \
            if n <= 4 then solve-leaf else { \
                int best_v = 0 ; \
                int best_score = -1 ; \
                int forced = 0 ; \
                for v = 1..num_vars do { \
                    if var_active(v) == 1 and forced == 0 then { \
                        int l0 = lits ; \
                        probe { assume {v} ; normalize fixpoint compact plain } ; \
                        int sp = probe_status ; \
                        int dp = l0 - probe_lits_after ; \
                        if sp == -1 then { \
                            add-clause --rup {-v} ; \
                            set forced = 1 \
                        } else { \
                            probe { assume {-v} ; normalize fixpoint compact plain } ; \
                            int sn = probe_status ; \
                            int dn = l0 - probe_lits_after ; \
                            if sn == -1 then { \
                                add-clause --rup {v} ; \
                                set forced = 1 \
                            } else { \
                                int sc = (dp + 1) * (dn + 1) ; \
                                if sc > best_score then { \
                                    set best_score = sc ; \
                                    set best_v = v \
                                } \
                            } \
                        } \
                    } \
                } ; \
                if forced == 1 then lookahead else split {best_v} recurse lookahead \
            }\n\
         eval-seq lookahead\n\
         audit-work\n",
    );
    assert!(!log_la.contains(r#""event":"error""#), "{log_la}");
    assert!(log_la.contains(r#""verdict":"UNSAT""#), "{log_la}");
    assert_audit_ok(&log_la);
}

#[test]
fn v40_try_model_and_pure_pilot_walksat_zero_splits() {
    // 1. Direct `try-model` failure sets `model_unsat` and `model_first_unsat`, then passes on fix.
    let small = "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n";
    let log_tm = run_log(
        small,
        "macro test_tm = \
            set scratch[1] = 1 ; \
            set scratch[2] = 1 ; \
            set scratch[3] = 1 ; \
            try try-model scratch 1..3 else { \
                set search.u1 = model_unsat ; \
                set search.f1 = model_first_unsat ; \
                set scratch[2] = 0 ; \
                try-model scratch 1..3 \
            }\n\
         eval-seq test_tm\n\
         registers\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_tm.contains(r#""event":"error""#), "{log_tm}");
    assert!(log_tm.contains(r#""verdict":"SAT""#), "{log_tm}");
    assert!(log_tm.contains(r#""u1":1"#), "{log_tm}");
    assert!(log_tm.contains(r#""f1":2"#), "{log_tm}");
    assert!(
        log_tm.contains(r#""event":"verify_model","message":"verified""#),
        "{log_tm}"
    );
    assert_audit_ok(&log_tm);

    // 2. Pure-Pilot WalkSAT solving a 20-variable planted 3-SAT instance with ZERO splits!
    // Uses `scratch[1..=num_vars]` for assignment, `hash`, `lit_occ_count`/`lit_occ_clause` for break counts,
    // and `try-model scratch 1..num_vars` for instant verified SAT exit.
    let cnf = generate_planted_3sat(20, 82, 1337);
    let log_ws = run_log(
        &cnf,
        "macro walksat = \
            int seed = 42 ; \
            for v = 1..num_vars do { \
                set seed = hash(seed + v) ; \
                set scratch[v] = seed & 1 \
            } ; \
            for step = 1..800 do { \
                try try-model scratch 1..num_vars else { \
                    int cid = model_first_unsat ; \
                    int clen = clause_len(cid) ; \
                    set seed = hash(seed + step) ; \
                    int best_v = lit_var(clause_lit(cid, 0)) ; \
                    int best_brk = 1000000 ; \
                    for j = 0..clen - 1 do { \
                        int l = clause_lit(cid, j) ; \
                        int v = lit_var(l) ; \
                        int cur_lit = v ; \
                        if scratch[v] == 0 then set cur_lit = -v ; \
                        int occs = lit_occ_count(cur_lit) ; \
                        int brk = 0 ; \
                        for oi = 0..occs - 1 do { \
                            int oc = lit_occ_clause(cur_lit, oi) ; \
                            int sat_other = 0 ; \
                            for k = 0..clause_len(oc) - 1 do { \
                                int ol = clause_lit(oc, k) ; \
                                if ol != cur_lit then { \
                                    int ov = lit_var(ol) ; \
                                    if (ol > 0 and scratch[ov] == 1) or (ol < 0 and scratch[ov] == 0) then set sat_other = 1 \
                                } \
                            } ; \
                            if sat_other == 0 then set brk = brk + 1 \
                        } ; \
                        if brk < best_brk then { \
                            set best_brk = brk ; \
                            set best_v = v \
                        } \
                    } ; \
                    if best_brk > 0 and (seed & 3) == 0 then { \
                        int pick = (seed >> 2) % clen ; \
                        set best_v = lit_var(clause_lit(cid, pick)) \
                    } ; \
                    set scratch[best_v] = scratch[best_v] ^ 1 \
                } \
            }\n\
         eval-seq walksat\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_ws.contains(r#""event":"error""#), "{log_ws}");
    assert!(log_ws.contains(r#""verdict":"SAT""#), "{log_ws}");
    assert_eq!(eval_seq_field(&log_ws, "policy_splits"), Some(0));
    assert!(
        log_ws.contains(r#""event":"verify_model","message":"verified""#),
        "{log_ws}"
    );
    assert_audit_ok(&log_ws);
}

#[test]
fn v40_occ_degrees_bindings_bitwise_hash_poly_exits_and_del_clause_rup() {
    // 1. Occurrence lists, degrees, binding_len/binding_lit, bitwise ops, hash
    let cnf = "p cnf 4 4\n1 2 0\n-1 -2 0\n1 3 4 0\n-1 3 0\n";
    let log = run_log(
        cnf,
        "macro check = \
            set search.p1 = var_pos_deg(1) ; \
            set search.n1 = var_neg_deg(1) ; \
            set search.b1 = var_bin_deg(1) ; \
            set search.oc_pos1 = lit_occ_count(1) ; \
            set search.oc0 = lit_occ_clause(1, 0) ; \
            set search.oc1 = lit_occ_clause(1, 1) ; \
            let eo = @smallest-eo ; \
            set search.blen = binding_len(eo) ; \
            set search.bl0 = binding_lit(eo, 0) ; \
            set search.bl1 = binding_lit(eo, 1) ; \
            set search.bw_or = 5 | 2 ; \
            set search.bw_xor = 7 ^ 3 ; \
            set search.bw_and = 15 & 6 ; \
            set search.bw_shl = 1 << 5 ; \
            set search.bw_shr = 64 >> 3 ; \
            set search.h1 = hash(12345) ; \
            set search.h2 = hash(12345) ; \
            solve-leaf\n\
         eval-seq check\n\
         registers\n\
         audit-work\n",
    );
    assert!(!log.contains(r#""event":"error""#), "{log}");
    assert!(log.contains(r#""p1":2"#), "{log}");
    assert!(log.contains(r#""n1":2"#), "{log}");
    assert!(log.contains(r#""b1":3"#), "{log}");
    assert!(log.contains(r#""oc_pos1":2"#), "{log}");
    assert!(log.contains(r#""oc0":0"#), "{log}");
    assert!(log.contains(r#""oc1":2"#), "{log}");
    assert!(log.contains(r#""blen":2"#), "{log}");
    assert!(log.contains(r#""bw_or":7"#), "{log}");
    assert!(log.contains(r#""bw_xor":4"#), "{log}");
    assert!(log.contains(r#""bw_and":6"#), "{log}");
    assert!(log.contains(r#""bw_shl":32"#), "{log}");
    assert!(log.contains(r#""bw_shr":8"#), "{log}");
    assert_audit_ok(&log);

    // 2. Shift out of range rejected
    let bad_shift = run_log(cnf, "eval-seq int x = 1 << 64 ; solve-leaf\n");
    assert!(bad_shift.contains(r#""event":"error""#), "{bad_shift}");

    // 3. `is_2sat` + `solve-2sat` (SAT and UNSAT, including 30-var 2-SAT beyond MAX_LEAF_LIMIT)
    let mut cnf_2sat_sat = String::from("p cnf 30 30\n");
    for v in 1..30 {
        cnf_2sat_sat.push_str(&format!("-{v} {} 0\n", v + 1));
    }
    cnf_2sat_sat.push_str("1 30 0\n");
    let log_2sat = run_log(
        &cnf_2sat_sat,
        "eval-seq if is_2sat == 1 then solve-2sat else noop\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_2sat.contains(r#""event":"error""#), "{log_2sat}");
    assert!(log_2sat.contains(r#""verdict":"SAT""#), "{log_2sat}");
    assert!(
        log_2sat.contains(r#""event":"verify_model","message":"verified""#),
        "{log_2sat}"
    );
    assert_audit_ok(&log_2sat);

    let cnf_2sat_unsat = "p cnf 3 6\n1 2 0\n-2 3 0\n-3 1 0\n-1 -2 0\n2 -3 0\n3 -1 0\n";
    let log_2u = run_log(cnf_2sat_unsat, "eval-seq solve-2sat\naudit-work\n");
    assert!(log_2u.contains(r#""verdict":"UNSAT""#), "{log_2u}");
    assert_audit_ok(&log_2u);

    // 4. `is_horn` + `solve-horn` (SAT and UNSAT)
    let cnf_horn_sat = "p cnf 5 4\n1 0\n-1 2 0\n-1 -2 3 0\n-3 -4 0\n";
    let log_hs = run_log(
        cnf_horn_sat,
        "eval-seq if is_horn == 1 then solve-horn else noop\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!log_hs.contains(r#""event":"error""#), "{log_hs}");
    assert!(log_hs.contains(r#""verdict":"SAT""#), "{log_hs}");
    assert!(
        log_hs.contains(r#""event":"verify_model","message":"verified""#),
        "{log_hs}"
    );
    assert_audit_ok(&log_hs);

    let cnf_horn_unsat = "p cnf 3 4\n1 0\n-1 2 0\n-1 -2 3 0\n-1 -2 -3 0\n";
    let log_hu = run_log(cnf_horn_unsat, "eval-seq solve-horn\naudit-work\n");
    assert!(log_hu.contains(r#""verdict":"UNSAT""#), "{log_hu}");
    assert_audit_ok(&log_hu);

    // 5. Recoverable `not_2sat` and `not_horn` on non-Horn 3-SAT
    let cnf_3sat = "p cnf 3 2\n1 2 3 0\n-1 2 3 0\n";
    let log_rec = run_log(
        cnf_3sat,
        "eval-seq try solve-2sat else try solve-horn else solve-leaf\n\
         fallbacks\n\
         audit-work\n",
    );
    assert!(!log_rec.contains(r#""event":"error""#), "{log_rec}");
    assert!(log_rec.contains(r#""not_2sat":1"#), "{log_rec}");
    assert!(log_rec.contains(r#""not_horn":1"#), "{log_rec}");
    assert_audit_ok(&log_rec);

    // 6. Recoverable metered `del-clause --rup`:
    // Clause 2 `(1 3)` is RUP-entailed by `(1 2)` + `(-2 3)`! Clause 0 `(1 2)` is NOT RUP.
    let cnf_rup = "p cnf 3 3\n1 2 0\n-2 3 0\n1 3 0\n";
    let log_del = run_log(
        cnf_rup,
        "eval-seq try del-clause --rup 0 else set search.refused = 1 ; del-clause --rup 2 ; set search.m_after = m ; solve-leaf\n\
         registers\n\
         fallbacks\n\
         audit-work\n",
    );
    assert!(!log_del.contains(r#""event":"error""#), "{log_del}");
    assert!(log_del.contains(r#""refused":1"#), "{log_del}");
    assert!(log_del.contains(r#""m_after":2"#), "{log_del}");
    assert!(log_del.contains(r#""not_rup":1"#), "{log_del}");
    assert_audit_ok(&log_del);
}

#[test]
fn v40_restart_checkpoint_parity_and_portfolio_keep_tables() {
    let php = generate_php(5, 4);
    let policy = "\
macro bump = \
    if last_child_conflict == 1 then { \
        set search.conflicts = get(search.conflicts) + 1 ; \
        int v = lit_var(last_child_lit) ; \
        if v > 0 then set table.act[v] = table.act[v] + 10 \
    }\n\
macro step = \
    pass t0 ; \
    if n <= 4 then solve-leaf else { \
        if get(search.restarts) < 2 and get(search.conflicts) >= 2 then { \
            set search.restarts = get(search.restarts) + 1 ; \
            set search.conflicts = 0 ; \
            restart \
        } else { \
            int best_v = 0 ; \
            int best_a = -1 ; \
            for v = 1..num_vars do { \
                if var_active(v) == 1 then { \
                    int a = table.act[v] ; \
                    if a > best_a then { \
                        set best_a = a ; \
                        set best_v = v \
                    } \
                } \
            } ; \
            split {best_v} recurse step after bump \
        } \
    }\n";

    // Full uninterrupted run with 2 restarts
    let full = run_log(
        &php,
        &format!("{policy}eval-seq step\nregisters\naudit-work\n"),
    );
    assert!(!full.contains(r#""event":"error""#), "{full}");
    assert!(full.contains(r#""verdict":"UNSAT""#), "{full}");
    assert!(full.contains(r#""restarts":2"#), "{full}");
    assert_audit_ok(&full);
    let full_cost = eval_seq_field(&full, "total_cost").unwrap();

    // Checkpoint/resume AFTER restart has already fired!
    let cp_path = std::env::temp_dir().join(format!("v40-restart-{}.pilotcp", std::process::id()));
    let cut = (full_cost * 2 / 3).max(1);
    let paused = run_log(
        &php,
        &format!(
            "{policy}cutoff-total {cut}\neval-seq step\ncheckpoint rcp\nsave-checkpoint rcp {}\n",
            cp_path.display()
        ),
    );
    assert!(!paused.contains(r#""event":"error""#), "{paused}");
    assert!(paused.contains(r#""verdict":"CUTOFF""#), "{paused}");

    let resumed = run_log(
        &php,
        &format!(
            "load-checkpoint rcp {}\ncutoff-total off\nresume rcp 10000000\nregisters\naudit-work\n",
            cp_path.display()
        ),
    );
    let _ = std::fs::remove_file(&cp_path);
    assert!(!resumed.contains(r#""event":"error""#), "{resumed}");
    assert!(resumed.contains(r#""verdict":"UNSAT""#), "{resumed}");
    assert!(resumed.contains(r#""restarts":2"#), "{resumed}");
    assert_eq!(full_cost, eval_seq_field(&resumed, "total_cost").unwrap());
    assert_audit_ok(&resumed);

    // `portfolio --keep-tables` threads `table.*` and `search.*` across attempts; default resets.
    let sat = generate_planted_3sat(14, 52, 99);
    let keep_log = run_log(
        &sat,
        "macro warm = set table.warm[1] = 777 ; set search.seen = 1 ; split @top-var recurse warm\n\
         macro finish = if table.warm[1] == 777 and get(search.seen) == 1 then { pass t0 ; if n <= 6 then solve-leaf else split @top-var recurse finish } else noop\n\
         portfolio --keep-tables warm:5000 finish:500000\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!keep_log.contains(r#""event":"error""#), "{keep_log}");
    assert!(keep_log.contains(r#""verdict":"SAT""#), "{keep_log}");
    assert!(keep_log.contains(r#""consistent":true"#), "{keep_log}");
    assert!(
        keep_log.contains(r#""event":"verify_model","message":"verified""#),
        "{keep_log}"
    );

    // Without `--keep-tables`, `finish` sees `table.warm[1] == 0` -> executes `noop` -> INCOMPLETE
    let reset_log = run_log(
        &sat,
        "macro warm = set table.warm[1] = 777 ; set search.seen = 1 ; split @top-var recurse warm\n\
         macro finish = if table.warm[1] == 777 and get(search.seen) == 1 then { pass t0 ; if n <= 6 then solve-leaf else split @top-var recurse finish } else noop\n\
         portfolio warm:5000 finish:500000\n",
    );
    assert!(!reset_log.contains(r#""event":"error""#), "{reset_log}");
    assert!(
        reset_log.contains(r#""verdict":"INCOMPLETE""#),
        "{reset_log}"
    );
}

#[test]
fn v40_adversarial_probe_isolation_and_nested_factor_restarts() {
    // 1. B6b soundness regression: `let` binding created inside `probe` after exploratory
    //    `add-clause` MUST NOT leak out to parent even if parent subsequently advances `formula_gen`.
    let b6b_cnf = "p cnf 2 3\n-1 -2 0\n-1 2 0\n1 -2 0\n"; // unique model: 1=F, 2=F (SAT)
    let exploit_log = run_log(
        b6b_cnf,
        "macro leaf = solve-leaf\n\
         macro exploit = probe { add-clause 1 2 ; let fake_eo = @smallest-eo } ; add-clause --rup -1 -2 ; choicesplit fake_eo recurse leaf\n\
         eval-seq exploit\n",
    );
    assert!(
        !exploit_log.contains(r#""verdict":"UNSAT""#),
        "probe leaked exploratory EO binding across formula_gen! {exploit_log}"
    );
    assert!(exploit_log.contains(r#""event":"error""#), "{exploit_log}");

    // 2. `probe` running `normalize cached` must NOT overwrite parent's `residual_m2`.
    let m2_cnf = "p cnf 6 5\n1 2 0\n1 3 0\n-1 4 5 0\n-4 5 6 0\n4 -5 6 0\n";
    let m2_log = run_log(
        m2_cnf,
        "macro t = normalize cached=lengths fixpoint compact ; set search.before = residual_m2 ; probe { assume 1 ; normalize cached=lengths fixpoint compact } ; set search.after = residual_m2 ; solve-leaf\n\
         eval-seq t\n\
         registers\n\
         audit-work\n",
    );
    assert!(!m2_log.contains(r#""event":"error""#), "{m2_log}");
    assert!(m2_log.contains(r#""before":2"#), "{m2_log}");
    assert!(m2_log.contains(r#""after":2"#), "{m2_log}");
    assert_audit_ok(&m2_log);

    // 3. OR(AND(SAT, UNSAT), SAT) backtracking + verified witness.
    let b1_cnf = "p cnf 5 8\n-1 2 3 0\n-1 -2 3 0\n-1 4 5 0\n-1 4 -5 0\n-1 -4 5 0\n-1 -4 -5 0\n1 2 4 0\n1 -2 -4 0\n";
    let b1_log = run_log(
        b1_cnf,
        "macro s = pass t0 ; if components > 1 then factor recurse s else if active-at-most 3 then solve-leaf else split @top-var recurse s\n\
         eval-seq split 1 recurse s\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!b1_log.contains(r#""event":"error""#), "{b1_log}");
    assert!(b1_log.contains(r#""verdict":"SAT""#), "{b1_log}");
    assert!(
        b1_log.contains(r#""event":"verify_model","message":"verified""#),
        "{b1_log}"
    );
    assert_audit_ok(&b1_log);

    // 4. `restart` triggered from inside an active `factor` AND-group after Comp 1 solved SAT.
    let two_comp = "p cnf 8 8\n1 2 3 0\n-1 2 4 0\n-2 -3 4 0\n1 -4 3 0\n5 6 7 0\n-5 6 8 0\n-6 -7 8 0\n5 -8 7 0\n";
    let r_log = run_log(
        two_comp,
        "macro comp = pass t0 ; if get(search.restarted) == 0 and var_active(5) == 1 then { set search.restarted = 1 ; restart } else solve-leaf\n\
         eval-seq factor recurse comp\n\
         registers\n\
         verify-model\n\
         audit-work\n",
    );
    assert!(!r_log.contains(r#""event":"error""#), "{r_log}");
    assert!(r_log.contains(r#""verdict":"SAT""#), "{r_log}");
    assert!(r_log.contains(r#""restarted":1"#), "{r_log}");
    assert!(
        r_log.contains(r#""event":"verify_model","message":"verified""#),
        "{r_log}"
    );
    assert_audit_ok(&r_log);
}

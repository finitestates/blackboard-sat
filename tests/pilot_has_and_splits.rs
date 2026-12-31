//! Regression tests for `if [!]has @selector` (work billing, caching, cutoffs, control flow)
//! and structural recursive splits (`eqsplit`, `xorsplit`, `clausesplit` + `recurse`).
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

// 3x2 biclique: {1,2} x {3,4,5} -> BVA finds a clean candidate; also SAT.
const BVA_CNF: &str = "\
p cnf 5 6
1 3 0
1 4 0
1 5 0
2 3 0
2 4 0
2 5 0
";

// Small 3-SAT with no BVA biclique and no bipolar bridge, plus a unit clause for mutation tests.
const NO_BVA_UNIT_CNF: &str = "\
p cnf 5 4
5 0
1 2 3 0
-1 2 4 0
-2 -3 4 0
";

// SAT formula where v1 != v2 is the ONLY satisfying parity (v1 == v2 is UNSAT).
// Forces backtracking to eq(1!=2) and tests Trail::lift for Eq { neg: true }.
const EQ_NEQ_ONLY_SAT: &str = "\
p cnf 4 6
1 2 0
-1 -2 0
2 3 4 0
-2 -3 4 0
-2 3 -4 0
1 -3 -4 0
";

// UNSAT formula on 4 vars for refutation billing checks.
const UNSAT_4: &str = "\
p cnf 4 8
1 2 3 0
1 2 -3 0
1 -2 3 0
1 -2 -3 0
-1 2 4 0
-1 2 -4 0
-1 -2 4 0
-1 -2 -4 0
";

// SAT 5-var formula where x1^x2^x3 == 1 and x1^x2^x3^x4^x5 == 1 are the ONLY satisfying parities.
// Forces backtracking from even parity (==0) to odd parity (==1), testing both 3-XOR and 5-XOR Tseitin aux-var stripping.
const XOR_ODD_ONLY_SAT: &str = "\
p cnf 5 7
1 0
-2 0
-3 0
4 0
-5 0
1 2 3 0
-1 4 5 0
";

// SAT 4-var formula where (1 v 2) is UNSAT (because -1 and -2 are forced by remaining clauses),
// forcing clausesplit 1 2 to backtrack to clause_neg[-1, -2] and lift both negated literals.
const CLAUSE_NEG_ONLY_SAT: &str = "\
p cnf 4 7
-1 3 0
-1 -3 0
-2 4 0
-2 -4 0
1 2 3 4 0
-1 -2 3 0
-1 -2 4 0
";

#[test]
fn has_selector_caches_on_unchanged_formula_without_double_counting() {
    // 1. Positive `if has @top-bva then bva @top-bva` must bill identical selector_cost and solver_cost
    //    as direct `bva @top-bva` (no double counting!).
    let cmds = "\
macro direct = bva @top-bva ; solve-leaf
macro guarded = if has @top-bva then bva @top-bva else pass t0 ; solve-leaf
eval-seq direct
eval-seq guarded
";
    let log = run_solo(BVA_CNF, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let evals = events(&log, "eval_seq");
    assert_eq!(evals.len(), 2, "{log}");
    let bva_direct = count(evals[0], "selector_cost");
    let bva_guarded = count(evals[1], "selector_cost");
    // work-v5: cache hit pays streaming cost (word_ops=1 + payload bytes_copied), not 0 and not a full rescan.
    assert!(
        bva_guarded > bva_direct && bva_guarded < bva_direct * 2,
        "has @top-bva + bva @top-bva expected small cache-hit cost (direct={bva_direct}, guarded={bva_guarded})"
    );
    assert!(count(evals[1], "selector_cost") > 0, "{log}");
    assert_eq!(
        count(evals[0], "solver_cost"),
        count(evals[1], "solver_cost"),
        "{log}"
    );
    assert_eq!(
        count(evals[1], "total_cost"),
        count(evals[1], "solver_cost") + count(evals[1], "selector_cost")
    );

    // 2. Polarity flip after `has`: `if has @top-wave then split -@top-wave recurse ...`
    //    must also hit the cache and bill identical selector_cost to `split -@top-wave recurse ...`.
    let wave_cmds = "\
macro leaf = solve-leaf
macro w_direct = split -@top-wave recurse leaf
macro w_guarded = if has @top-wave then split -@top-wave recurse leaf else solve-leaf
eval-seq w_direct
eval-seq w_guarded
";
    let wlog = run_solo(BVA_CNF, wave_cmds);
    assert!(events(&wlog, "error").is_empty(), "{wlog}");
    let wevals = events(&wlog, "eval_seq");
    assert_eq!(wevals.len(), 2, "{wlog}");
    let w_direct = count(wevals[0], "selector_cost");
    let w_guarded = count(wevals[1], "selector_cost");
    assert!(
        w_guarded > w_direct && w_guarded < w_direct * 2,
        "polarity-flipped split after has @top-wave expected small cache-hit cost (direct={w_direct}, guarded={w_guarded})"
    );
    assert!(count(wevals[1], "selector_cost") > 0);

    // 3. `!has @top-er` taking the `else` arm into `def-xor @top-er` must also reuse the cached ErPair.
    let er_cmds = "\
macro er_direct = def-xor @top-er ; solve-leaf
macro er_inv = if !has @top-er then pass t0 else def-xor @top-er ; solve-leaf
eval-seq er_direct
eval-seq er_inv
";
    let erlog = run_solo(UNSAT_4, er_cmds);
    assert!(events(&erlog, "error").is_empty(), "{erlog}");
    let erevals = events(&erlog, "eval_seq");
    assert_eq!(erevals.len(), 2, "{erlog}");
    let er_direct = count(erevals[0], "selector_cost");
    let er_guarded = count(erevals[1], "selector_cost");
    assert!(
        er_guarded > er_direct && er_guarded < er_direct * 2,
        "!has @top-er else def-xor @top-er expected small cache-hit cost (direct={er_direct}, guarded={er_guarded})"
    );
    assert!(count(erevals[1], "selector_cost") > 0);
}

#[test]
fn has_selector_never_zero_counts_and_invalidates_cache_after_mutation() {
    // 1. Failed `has @top-bva` probe must still bill non-zero selector_cost and take the else arm.
    let log = run_solo(
        NO_BVA_UNIT_CNF,
        "expand-seq if has @top-bva then bva @top-bva else pass t0\n",
    );
    assert!(events(&log, "error").is_empty(), "{log}");
    let exp = events(&log, "expand_seq")[0];
    assert!(
        count(exp, "selector_cost") > 0,
        "negative has @top-bva probe was zero-counted: {exp}"
    );
    assert!(exp.contains("pass:t0"), "else arm did not run: {exp}");

    // 2. After `pass t0` mutates the formula (eliminating unit 5), a second `has @top-var`
    //    must miss the cache and bill additional selector_cost.
    let cmds = "\
expand-seq if has @top-var then pass t0
expand-seq if has @top-var then pass t0 ; if has @top-var then pass t0
";
    let mlog = run_solo(NO_BVA_UNIT_CNF, cmds);
    assert!(events(&mlog, "error").is_empty(), "{mlog}");
    let exps = events(&mlog, "expand_seq");
    assert_eq!(exps.len(), 2, "{mlog}");
    let once = count(exps[0], "selector_cost");
    let twice = count(exps[1], "selector_cost");
    assert!(once > 0, "{mlog}");
    assert!(
        twice > once,
        "selector cache failed to invalidate after pass t0 mutation: once={once}, twice={twice}"
    );

    // 3. Selector cutoff triggered inside `has @top-wave` must stop before running either arm.
    let cut_cmds = "\
macro leaf = solve-leaf
cutoff-cost 1
eval-seq if has @top-wave then split @top-wave recurse leaf else pass t0
";
    let clog = run_solo(BVA_CNF, cut_cmds);
    assert!(events(&clog, "error").is_empty(), "{clog}");
    let ceval = events(&clog, "eval_seq")[0];
    assert!(ceval.contains(r#""verdict":"CUTOFF""#), "{ceval}");
    assert!(
        ceval.contains(r#""stop_reason":"total_cutoff""#),
        "{ceval}"
    );
    assert_eq!(count(ceval, "policy_splits"), 0, "{ceval}");
    assert_eq!(count(ceval, "solver_cost"), 0, "{ceval}");
    assert!(count(ceval, "selector_cost") > 0, "{ceval}");
}

#[test]
fn eqsplit_xorsplit_clausesplit_recurse_soundness_witness_and_billing() {
    // 1. eqsplit: SAT on second branch eq(1!=2) -> witness must lift v2 = !v1 and pass verify-model.
    let eq_sat_cmds = "\
macro fin = pass t0 ; solve-leaf
macro root_eq = eqsplit 1 2 recurse fin
eval-seq --model root_eq
verify-model
";
    let log = run_solo(EQ_NEQ_ONLY_SAT, eq_sat_cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let ev = events(&log, "eval_seq")[0];
    assert!(ev.contains(r#""verdict":"SAT""#), "{ev}");
    assert!(ev.contains("eq(1==2)") && ev.contains("eq(1!=2)"), "{ev}");
    assert_eq!(count(ev, "native_calls"), 0, "{ev}");
    assert_eq!(count(ev, "policy_splits"), 1, "{ev}");
    assert!(count(ev, "solver_cost") > 0, "{ev}");
    assert_eq!(
        count(ev, "solver_cost"),
        count(ev, "move_cost") + count(ev, "downstream_cost"),
        "move + downstream must equal solver_cost: {ev}"
    );
    assert!(
        events(&log, "verify_model")[0].contains("verified"),
        "{log}"
    );

    // 2. eqsplit with @top-er selector on UNSAT_4 -> UNSAT, native_calls=0, positive billing.
    let eq_unsat_cmds = "\
macro fin = pass t0 ; if n <= 4 then solve-leaf else split @top-var recurse fin
macro er_eq = if has @top-er then eqsplit @top-er recurse fin else solve-leaf
eval-seq er_eq
";
    let ulog = run_solo(UNSAT_4, eq_unsat_cmds);
    assert!(events(&ulog, "error").is_empty(), "{ulog}");
    let uev = events(&ulog, "eval_seq")[0];
    assert!(uev.contains(r#""verdict":"UNSAT""#), "{uev}");
    assert_eq!(count(uev, "native_calls"), 0, "{uev}");
    assert!(
        count(uev, "solver_cost") > 0 && count(uev, "selector_cost") > 0,
        "{uev}"
    );
    assert_eq!(
        count(uev, "solver_cost"),
        count(uev, "move_cost") + count(uev, "downstream_cost"),
        "{uev}"
    );

    // 3. xorsplit k=3 and k=5 (with Tseitin aux vars) on XOR_ODD_ONLY_SAT -> SAT + verified 5-var witness.
    for split_cmd in [
        "xorsplit 1 2 3 recurse fin",
        "xorsplit 1 2 3 4 5 recurse fin",
    ] {
        let cmds = format!(
            "macro fin = pass t0 ; solve-leaf\nmacro go = {split_cmd}\neval-seq --model go\nverify-model\n"
        );
        let xlog = run_solo(XOR_ODD_ONLY_SAT, &cmds);
        assert!(events(&xlog, "error").is_empty(), "{split_cmd}: {xlog}");
        let xev = events(&xlog, "eval_seq")[0];
        assert!(xev.contains(r#""verdict":"SAT""#), "{split_cmd}: {xev}");
        assert_eq!(count(xev, "native_calls"), 0, "{xev}");
        assert!(count(xev, "solver_cost") > 0, "{xev}");
        assert_eq!(
            count(xev, "solver_cost"),
            count(xev, "move_cost") + count(xev, "downstream_cost"),
            "{xev}"
        );
        assert!(
            events(&xlog, "verify_model")[0].contains("verified"),
            "{split_cmd}: {xlog}"
        );
    }

    // 4. clausesplit on CLAUSE_NEG_ONLY_SAT -> first branch clause(+1,+2) UNSAT,
    //    second branch clause_neg(-1,-2) SAT, witness must lift -1 and -2 and verify!
    let cl_cmds = "\
macro fin = pass t0 ; solve-leaf
macro go = clausesplit 1 2 recurse fin
eval-seq --model go
verify-model
";
    let clog = run_solo(CLAUSE_NEG_ONLY_SAT, cl_cmds);
    assert!(events(&clog, "error").is_empty(), "{clog}");
    let cev = events(&clog, "eval_seq")[0];
    assert!(cev.contains(r#""verdict":"SAT""#), "{cev}");
    assert!(
        cev.contains("clause") && cev.contains("clause_neg"),
        "{cev}"
    );
    assert_eq!(count(cev, "native_calls"), 0, "{cev}");
    assert!(count(cev, "solver_cost") > 0, "{cev}");
    assert_eq!(
        count(cev, "solver_cost"),
        count(cev, "move_cost") + count(cev, "downstream_cost"),
        "{cev}"
    );
    assert!(
        events(&clog, "verify_model")[0].contains("verified"),
        "{clog}"
    );
}

#[test]
fn structural_split_checkpoint_round_trip_matches_uninterrupted_cost() {
    let path = std::env::temp_dir().join(format!(
        "pilot-structural-cp-{}.pilotcp",
        std::process::id()
    ));
    let ps = path.to_string_lossy();
    let policy = "\
macro fin = pass t0 ; if n <= 2 then solve-leaf else split @top-var recurse fin
macro go = eqsplit 1 2 recurse fin
";
    // Baseline uninterrupted run
    let base_log = run_solo(
        EQ_NEQ_ONLY_SAT,
        &format!("{policy}eval-seq --model go\nverify-model\n"),
    );
    assert!(events(&base_log, "error").is_empty(), "{base_log}");
    let base = events(&base_log, "eval_seq")[0];
    assert!(base.contains(r#""verdict":"SAT""#), "{base}");

    // Interrupted run with tight solver cutoff -> save checkpoint to disk
    let cut_log = run_solo(
        EQ_NEQ_ONLY_SAT,
        &format!("{policy}cutoff 1\neval-seq go\ncheckpoint mid\nsave-checkpoint mid {ps}\n"),
    );
    assert!(events(&cut_log, "error").is_empty(), "{cut_log}");
    assert!(
        events(&cut_log, "eval_seq")[0].contains(r#""verdict":"CUTOFF""#),
        "{cut_log}"
    );

    // Fresh process loads checkpoint, resumes to completion, verifies model
    let res_log = run_solo(
        EQ_NEQ_ONLY_SAT,
        &format!("load-checkpoint restored {ps}\nresume restored 1000000\nverify-model\n"),
    );
    let _ = std::fs::remove_file(&path);
    assert!(events(&res_log, "error").is_empty(), "{res_log}");
    let res = events(&res_log, "resume")[0];
    assert!(res.contains(r#""verdict":"SAT""#), "{res}");
    assert_eq!(
        count(res, "solver_cost"),
        count(base, "solver_cost"),
        "{res}\n{base}"
    );
    assert_eq!(
        count(res, "selector_cost"),
        count(base, "selector_cost"),
        "{res}\n{base}"
    );
    assert_eq!(
        count(res, "policy_nodes"),
        count(base, "policy_nodes"),
        "{res}\n{base}"
    );
    assert_eq!(
        count(res, "policy_splits"),
        count(base, "policy_splits"),
        "{res}\n{base}"
    );
    assert!(
        events(&res_log, "verify_model")[0].contains("verified"),
        "{res_log}"
    );
}

#[test]
fn control_flow_and_syntax_errors_are_rejected_cleanly() {
    let cmds = "\
macro fin = solve-leaf
macro has = pass t0
macro eqsplit = pass t0
macro xorsplit = pass t0
macro clausesplit = pass t0
eval-seq if has foo then pass t0
eval-seq if has @bogus then pass t0
eval-seq if has @top-bva#0 then pass t0
eval-seq if has -@top-bva then pass t0
eval-seq if has @top-var then if n > 0 then pass t0
eval-seq if has @top-var then pass t0 else
eval-seq if !has @top-var then
eval-seq eqsplit 1 2
eval-seq eqsplit 1 1 recurse fin
eval-seq eqsplit 1 2 recurse missing_policy
eval-seq eqsplit 1 2 recurse fin extra
eval-seq repeat 2 do eqsplit 1 2 recurse missing_policy
seq eqsplit 1 2 recurse fin
eval-seq xorsplit 1 recurse fin
eval-seq clausesplit recurse fin
";
    let log = run_solo(BVA_CNF, cmds);
    // Every command after `macro fin = solve-leaf` (19 commands) must emit an error.
    let errs = events(&log, "error");
    assert_eq!(
        errs.len(),
        19,
        "expected 20 control-flow/syntax errors, got {}:\n{}",
        errs.len(),
        log
    );
    assert!(events(&log, "eval_seq").is_empty(), "{log}");
    assert!(events(&log, "seq").is_empty(), "{log}");
}

#[test]
fn recursive_clause_split_rejects_repeated_variables_after_expansion() {
    let log = run_solo(
        "p cnf 3 1\n1 2 3 0\n",
        "macro fin = solve-leaf
eval-seq clausesplit 1 1 recurse fin
eval-seq clausesplit 1 -1 recurse fin
eval-seq clausesplit @top-var -@top-var recurse fin
eval-seq clausesplit 1 -2 recurse fin
",
    );
    assert_eq!(events(&log, "error").len(), 3, "{log}");
    assert_eq!(log.matches("distinct variables").count(), 3);
    assert_eq!(events(&log, "eval_seq").len(), 1);
    assert!(log.contains(r#""verdict":"SAT""#));
}

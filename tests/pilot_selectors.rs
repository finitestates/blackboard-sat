//! Regression tests for Pilot selectors:
//! @top-jw, @top-bal-var, @top-big-var, @top-bve-var, @top-cut-var,
//! @top-eq, @top-xor3, @top-xor3-miss, and @split:<rule>.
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
fn jw_bal_big_and_bve_selectors_rank_and_negate_accurately() {
    // Var 1: 5 long 4-lit positive clauses (deg=5 -> @top-var, pure -> bal=0, jw(+1)=5*4096=20480).
    // Var 2: 2 binary negative clauses + 2 4-lit positive clauses (deg=4, jw(-2)=2*16384=32768 -> @top-jw, bal>0).
    // Var 3: 4 binary clauses (bdeg=4 -> @top-big-var, balanced 2+/2- -> @top-bal-var).
    // Var 4: 1 positive occurrence only (bve prod=0, deg=1 -> @top-bve-var).
    let cnf = "\
p cnf 8 10
1 5 6 4 0
1 -5 7 8 0
1 6 -7 2 0
1 -6 8 2 0
1 5 -8 7 0
-2 3 0
-2 -3 0
3 5 0
-3 6 0
-7 -8 0
";
    let cmds = "\
macro fin = solve-leaf
expand-seq split @top-var recurse fin
expand-seq split @top-jw recurse fin
expand-seq split -@top-jw recurse fin
expand-seq split @top-bal-var recurse fin
expand-seq split @top-big-var recurse fin
expand-seq resolve @top-bve-var
";
    let log = run_solo(cnf, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let exps = events(&log, "expand_seq");
    assert_eq!(exps.len(), 6, "{log}");
    assert!(
        exps[0].contains("split 1 recurse fin"),
        "top-var: {}",
        exps[0]
    );
    assert!(
        exps[1].contains("split -2 recurse fin"),
        "top-jw: {}",
        exps[1]
    );
    assert!(
        exps[2].contains("split 2 recurse fin"),
        "-top-jw: {}",
        exps[2]
    );
    assert!(
        !exps[3].contains("split 1 recurse fin"),
        "top-bal-var should not pick pure var 1: {}",
        exps[3]
    );
    assert!(
        exps[4].contains("split 3 recurse fin"),
        "top-big-var: {}",
        exps[4]
    );
    assert!(
        exps[5].contains("resolve 4"),
        "top-bve-var should pick pure deg-1 var 4: {}",
        exps[5]
    );

    // Pure 3-SAT (no binaries): has @top-big-var must be false and still bill selector_cost > 0.
    let pure3 = "p cnf 4 2\n1 2 3 0\n-1 -2 4 0\n";
    let plog = run_solo(
        pure3,
        "expand-seq if has @top-big-var then pass t0 else pass t0\n",
    );
    assert!(events(&plog, "error").is_empty(), "{plog}");
    assert!(count(events(&plog, "expand_seq")[0], "selector_cost") > 0);
}

#[test]
fn cut_var_finds_balanced_articulation_points_and_rejects_biconnected() {
    // Chain (1 2) (2 3) (3 4) (4 5): cut vars ranked [3 (min_side=2), 2 (min_side=1), 4 (min_side=1)].
    let chain = "\
p cnf 5 4
1 2 0
2 3 0
3 4 0
4 5 0
";
    let cmds = "\
macro fin = solve-leaf
expand-seq split @top-var recurse fin
expand-seq split @top-cut-var recurse fin
expand-seq split @top-cut-var#2 recurse fin
";
    let log = run_solo(chain, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let exps = events(&log, "expand_seq");
    assert!(
        exps[1].contains("split 3 recurse fin"),
        "chain cut#1: {}",
        exps[1]
    );
    assert!(
        exps[2].contains("split 2 recurse fin"),
        "chain cut#2: {}",
        exps[2]
    );
    // Tarjan DFS work must be billed on top of the base scan.
    assert!(
        count(exps[1], "selector_cost") > count(exps[0], "selector_cost"),
        "cut-var should bill Tarjan graph traversal: cut={} vs var={}",
        count(exps[1], "selector_cost"),
        count(exps[0], "selector_cost")
    );

    // Star centered at DFS root v=1: (1 2) (1 3) (1 4) -> v=1 must be detected as cut var!
    let star = "p cnf 4 3\n1 2 0\n1 3 0\n1 4 0\n";
    let slog = run_solo(
        star,
        "macro fin = solve-leaf\nexpand-seq split @top-cut-var recurse fin\n",
    );
    assert!(events(&slog, "error").is_empty(), "{slog}");
    assert!(
        events(&slog, "expand_seq")[0].contains("split 1 recurse fin"),
        "{slog}"
    );

    // Biconnected triangle (1 2) (2 3) (1 3) and single 3-clause (1 2 3): no cut vars!
    for bicon in ["p cnf 3 3\n1 2 0\n2 3 0\n1 3 0\n", "p cnf 3 1\n1 2 3 0\n"] {
        let blog = run_solo(
            bicon,
            "macro fin = solve-leaf\nexpand-seq if has @top-cut-var then split @top-cut-var recurse fin else pass t0\n",
        );
        assert!(events(&blog, "error").is_empty(), "{blog}");
        let exp = events(&blog, "expand_seq")[0];
        assert!(exp.contains("pass:t0") && !exp.contains("split "), "{exp}");
        assert!(count(exp, "selector_cost") > 0, "{exp}");
    }
}

#[test]
fn eq_xor3_and_xor3_miss_selectors_drive_structural_splits() {
    // 1. Binary bridge: vars 1 and 2 share binary neighbors 3 and 4, not adjacent to each other.
    let bridge = "\
p cnf 4 6
1 3 0
-1 4 0
2 3 0
-2 4 0
3 4 0
-3 -4 0
";
    let blog = run_solo(
        bridge,
        "\
macro fin = pass t0 ; solve-leaf
macro go = if has @top-eq then eqsplit @top-eq recurse fin else solve-leaf
eval-seq --model go
verify-model
",
    );
    assert!(events(&blog, "error").is_empty(), "{blog}");
    let bev = events(&blog, "eval_seq")[0];
    assert!(bev.contains(r#""verdict":"SAT""#), "{bev}");
    assert!(bev.contains("eqsplit 1 2 recurse fin"), "{bev}");
    assert_eq!(count(bev, "native_calls"), 0, "{bev}");
    assert!(
        events(&blog, "verify_model")[0].contains("verified"),
        "{blog}"
    );

    // 2. Partial XOR3 (3 of 4 even-neg clauses of x1^x2^x3 == 1, missing clause (-1 -2 3)).
    let pxor = "\
p cnf 4 4
1 2 3 0
1 -2 -3 0
-1 2 -3 0
-1 -2 4 0
";
    let xlog = run_solo(
        pxor,
        "\
macro fin = pass t0 ; solve-leaf
macro by_xor = if has @top-xor3 then xorsplit @top-xor3 recurse fin else solve-leaf
macro by_miss = if has @top-xor3-miss then clausesplit @top-xor3-miss recurse fin else solve-leaf
eval-seq --model by_xor
verify-model
eval-seq --model by_miss
verify-model
",
    );
    assert!(events(&xlog, "error").is_empty(), "{xlog}");
    let xevs = events(&xlog, "eval_seq");
    assert_eq!(xevs.len(), 2, "{xlog}");
    assert!(
        xevs[0].contains("xorsplit 1 2 3 recurse fin"),
        "{}",
        xevs[0]
    );
    assert!(
        xevs[1].contains("clausesplit -1 -2 3 recurse fin"),
        "{}",
        xevs[1]
    );
    assert!(xevs[0].contains(r#""verdict":"SAT""#) && xevs[1].contains(r#""verdict":"SAT""#));
    assert_eq!(events(&xlog, "verify_model").len(), 2, "{xlog}");
    for vm in events(&xlog, "verify_model") {
        assert!(vm.contains("verified"), "{vm}");
    }
}

#[test]
fn split_rule_selector_billing_caching_and_errors() {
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
macro fin = pass t0 ; solve-leaf
expand-seq split @split:vanilla-ms recurse fin
expand-seq split @split:sp-tau4 recurse fin
expand-seq split -@split:sp-tau4 recurse fin
eval-seq --model split @split:sp-tau4 recurse fin
verify-model
eval-seq if has @split:sp-tau4 then split @split:sp-tau4 recurse fin else solve-leaf
";
    let log = run_solo(cnf, cmds);
    assert!(events(&log, "error").is_empty(), "{log}");
    let exps = events(&log, "expand_seq");
    let van_cost = count(exps[0], "selector_cost");
    let sp_cost = count(exps[1], "selector_cost");
    assert!(
        sp_cost > van_cost,
        "@split:sp-tau4 ({sp_cost}) should bill more than @split:vanilla-ms ({van_cost})"
    );
    // Guarded `if has @split:sp-tau4 then split @split:sp-tau4` must match direct `split @split:sp-tau4` (no double count).
    let evals = events(&log, "eval_seq");
    let sp_direct = count(evals[0], "selector_cost");
    let sp_guarded = count(evals[1], "selector_cost");
    assert!(
        sp_guarded > sp_direct && sp_guarded < sp_direct * 2,
        "has @split:sp-tau4 expected discovery + streaming cache hit (direct={sp_direct}, guarded={sp_guarded})"
    );
    assert!(
        events(&log, "verify_model")[0].contains("verified"),
        "{log}"
    );

    // Invalid rule name and invalid negations on multi-token selectors must fail cleanly.
    let err_cmds = "\
macro fin = solve-leaf
eval-seq split @split:not-a-rule recurse fin
eval-seq if has @split:not-a-rule then pass t0
eval-seq eqsplit -@top-eq recurse fin
eval-seq xorsplit -@top-xor3 recurse fin
eval-seq clausesplit -@top-xor3-miss recurse fin
";
    let elog = run_solo(cnf, err_cmds);
    assert_eq!(events(&elog, "error").len(), 5, "{elog}");
    assert!(events(&elog, "eval_seq").is_empty(), "{elog}");
}

#[test]
fn portable_solo_policy_adapts_across_three_distinct_formula_families() {
    // One single macro policy addressing cut-vars, partial XOR3s, binary bridges, BIG vars, and JW fallback!
    let portable = "\
macro solve_any = pass t0 ; if n <= 2 then solve-leaf else try_cut
macro try_cut = if has @top-cut-var then split @top-cut-var recurse solve_any else try_xor
macro try_xor = if has @top-xor3 then xorsplit @top-xor3 recurse solve_any else try_eq
macro try_eq = if has @top-eq then eqsplit @top-eq recurse solve_any else try_big
macro try_big = if has @top-big-var then split @top-big-var recurse solve_any else split @top-jw recurse solve_any
eval-seq --model solve_any
verify-model
";
    // Balanced two-lobe articulation formula: {1,2} and {4,5} joined solely through cut var 3.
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
    let cases = [
        ("cut", cut_cnf, "split 3 recurse solve_any"),
        (
            "xor3",
            "p cnf 4 4\n1 2 3 0\n1 -2 -3 0\n-1 2 -3 0\n-1 -2 4 0\n",
            "xorsplit 1 2 3 recurse solve_any",
        ),
        (
            "bridge",
            "p cnf 5 8\n1 3 0\n-1 4 0\n2 3 0\n-2 4 0\n1 -3 5 0\n-2 4 -5 0\n-3 -4 5 0\n3 4 -5 0\n",
            "eqsplit 1 2 recurse solve_any",
        ),
    ];
    for (name, cnf, expected_root_move) in cases {
        let log = run_solo(cnf, portable);
        assert!(events(&log, "error").is_empty(), "{name}: {log}");
        let ev = events(&log, "eval_seq")[0];
        assert!(ev.contains(r#""verdict":"SAT""#), "{name}: {ev}");
        assert!(
            ev.contains(expected_root_move),
            "{name}: expected {expected_root_move} in {ev}"
        );
        assert_eq!(count(ev, "native_calls"), 0, "{name}: {ev}");
        assert!(
            events(&log, "verify_model")[0].contains("verified"),
            "{name}: {log}"
        );
    }
}

//! Regression fixtures for the work-v5 audit.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

fn run(cnf: &str, cmd: &str) -> String {
    let mut out = vec![];
    run_pilot_io(
        Formula::parse_dimacs(cnf).unwrap(),
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(cmd),
        &mut out,
    );
    let log = String::from_utf8(out).unwrap();
    assert!(!log.contains(r#""event":"error""#), "{log}");
    log.lines()
        .find(|l| l.contains(r#""event":"eval_seq""#) || l.contains(r#""event":"fl_local""#))
        .unwrap()
        .into()
}
fn chain(n: usize) -> String {
    let mut cnf = format!("p cnf {n} {}\n", n - 1);
    for i in 1..n {
        cnf.push_str(&format!("{i} {} 0\n", i + 1));
    }
    cnf
}
fn after<'a>(s: &'a str, k: &str) -> &'a str {
    s.split_once(&format!("\"{k}\":"))
        .unwrap_or_else(|| panic!("{k} missing in {s}"))
        .1
}
fn val(s: &str, k: &str) -> u64 {
    after(s, k)
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}
fn reconcile(row: &str) {
    let p = after(row, "policy_profile");
    let t = val(row, "selector_ticks");
    assert_eq!(val(row, "total_ticks"), t + val(row, "cache_ticks"));
    assert_eq!(val(p, "billed_policy_ticks"), t);
    assert_eq!(val(after(p, "policy_work"), "ticks"), t);
}

#[test]
fn recursive_depth_reports_do_not_rebill_inherited_carry() {
    let r=run(&chain(20),"macro leaf = if n > 0 then solve-leaf\nmacro a = if n > 0 then split 1 recurse leaf\neval-all on\neval-seq a\n");
    let p = after(&r, "policy_profile");
    // Three 21-byte masks plus 20+19+19 marks cross exactly one line.
    assert_eq!(val(after(p, "policy_work"), "bytes"), 121);
    assert_eq!(val(&r, "selector_ticks"), 111 + 289 + 1);
    assert_eq!(
        val(after(p, "macro:a"), "ticks") + val(after(p, "macro:leaf"), "ticks"),
        val(&r, "total_ticks")
    );
    reconcile(&r);
}

#[test]
fn discovery_belongs_to_both_operation_and_macro() {
    for sel in [
        "@top-cut-var",
        "@top-wave",
        "@top-wave-var",
        "@top-sim-eq",
        "@top-bva",
        "@split:sp-tau4",
    ] {
        let r = run(
            &chain(5),
            &format!("macro a = if has {sel} then solve-leaf else solve-leaf\neval-seq a\n"),
        );
        let p = after(&r, "policy_profile");
        assert_eq!(
            val(after(p, "macro:a"), "ticks"),
            val(&r, "total_ticks"),
            "{sel}"
        );
        assert_eq!(
            val(after(p, &format!("{sel}#1")), "ticks"),
            val(&r, "selector_ticks")
        );
        reconcile(&r);
    }
}

#[test]
fn all_wave_trials_stream_bytes_before_cutoff() {
    for sel in ["@top-wave", "@top-wave-var"] {
        let r = run(
            &chain(5),
            &format!("cutoff-selector 2305\neval-seq if has {sel} then solve-leaf\n"),
        );
        // Ten v6 probes stream graph, compaction and lifting scratch together.
        assert_eq!(
            val(after(after(&r, "policy_profile"), "policy_work"), "bytes"),
            6676
        );
        assert_eq!(val(&r, "selector_ticks"), 2202 + 6676 / 64);
        assert_eq!(val(&r, "leaf_calls"), 0);
        assert!(r.contains("\"verdict\":\"CUTOFF\""));
        reconcile(&r);
    }
}

#[test]
fn compact_cone_charges_remap_once_even_without_candidates() {
    let r = run("p cnf 6 2\n1 2 3 0\n4 5 6 0\n", "fl-local cone hops=0 1\n");
    assert_eq!(val(&r, "cands_selected"), 0);
    // Neighborhood, membership and index work: 57. Logical copies: 259 bytes.
    // Remap one clause with three reads and three writes, without watch setup.
    assert_eq!(val(&r, "ticks"), 57 + 259 / 64 + 8 + 3 + 2 * 3);
}

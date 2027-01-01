//! Cross-layer `fuel-v2` accounting invariants. Run with `cargo test --test accounting`.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
    reduce::LadderSpec,
    rfs::{solve_rfs, solve_rfs_parallel, RfsConfig, SplitRule},
    scheduler::SolveOutcome,
    work::ACCOUNTING_VERSION,
};
use std::io::Cursor;

fn parse(text: &str) -> Formula {
    Formula::parse_dimacs(text).unwrap()
}

fn config() -> RfsConfig {
    RfsConfig {
        leaf_limit: 0,
        ladder: Some(LadderSpec::parse("none").unwrap()),
        split_rule: SplitRule::VanillaMs,
        ..RfsConfig::default()
    }
}

fn pilot_solo(f: Formula, script: &str) -> String {
    let mut buf = Vec::new();
    run_pilot_io(
        f,
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(script.as_bytes()),
        &mut buf,
    );
    let log = String::from_utf8(buf).unwrap();
    assert!(
        !log.contains(r#""event":"error""#),
        "unexpected pilot error:\n{log}"
    );
    log
}

fn extract_u64(row: &str, key: &str) -> u64 {
    row.split_once(&format!(r#""{key}":"#))
        .unwrap_or_else(|| panic!("missing key {key} in {row}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn complete_unsat_cnf(vars: usize) -> Formula {
    let clauses = 1usize << vars;
    let mut text = format!("p cnf {vars} {clauses}\n");
    for bits in 0..clauses {
        for v in 1..=vars {
            let l = if bits & (1 << (vars - v)) == 0 {
                v as i32
            } else {
                -(v as i32)
            };
            text.push_str(&format!("{l} "));
        }
        text.push_str("0\n");
    }
    parse(&text)
}

/// Invariant 1: Determinism — repeated 1T and multi-thread runs produce identical `ticks` on UNSAT.
#[test]
fn fuel_v2_determinism_serial_and_parallel_unsat() {
    assert_eq!(ACCOUNTING_VERSION, "fuel-v2");
    let f = complete_unsat_cnf(7);
    for rule in [SplitRule::VanillaMs, SplitRule::SpCube4] {
        let cfg = RfsConfig {
            split_rule: rule,
            ..config()
        };
        let (out1, s1, _) = solve_rfs(&f, cfg);
        let (out2, s2, _) = solve_rfs(&f, cfg);
        assert!(matches!(out1, SolveOutcome::Unsat));
        assert!(matches!(out2, SolveOutcome::Unsat));
        assert!(s1.splits > 1 && s1.work.ticks > 0);
        assert_eq!(s1.work.ticks, s2.work.ticks);
        for threads in [2, 4] {
            let (out, st, _) = solve_rfs_parallel(&f, cfg, threads);
            assert!(matches!(out, SolveOutcome::Unsat));
            assert_eq!((st.nodes, st.splits), (s1.nodes, s1.splits));
            assert_eq!(st.work.ticks, s1.work.ticks);
            assert_eq!(st.space_closed, 1.0);
        }
    }
}

/// Invariant 2: Exact cutoff boundaries (`ticks < limit`, `ticks == limit`, `ticks > limit`).
#[test]
fn fuel_v2_exact_cutoff_boundaries() {
    let f = complete_unsat_cnf(5);
    let cmd = "eval-seq solve-leaf\n";
    let full_log = pilot_solo(f.clone(), cmd);
    let full = full_log
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    assert!(full.contains(r#""accounting_version":"fuel-v2""#), "{full}");
    assert!(full.contains(r#""complete":true"#), "{full}");
    let total = extract_u64(full, "total_cost");
    assert!(total > 1);

    // limit = total - 1 -> CUTOFF (ticks > limit)
    let below_log = pilot_solo(f.clone(), &format!("cutoff-cost {}\n{cmd}", total - 1));
    let below = below_log
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    assert!(below.contains(r#""complete":false"#), "{below}");
    assert!(below.contains(r#""verdict":"CUTOFF""#), "{below}");

    // limit = total -> complete (ticks == limit)
    let exact_log = pilot_solo(f.clone(), &format!("cutoff-cost {total}\n{cmd}"));
    let exact = exact_log
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    assert!(exact.contains(r#""complete":true"#), "{exact}");
    assert!(exact.contains(r#""verdict":"UNSAT""#), "{exact}");
    assert_eq!(extract_u64(exact, "total_cost"), total);

    // limit = total + 1 -> complete (ticks < limit)
    let above_log = pilot_solo(f, &format!("cutoff-cost {}\n{cmd}", total + 1));
    let above = above_log
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    assert!(above.contains(r#""complete":true"#), "{above}");
    assert!(above.contains(r#""verdict":"UNSAT""#), "{above}");
    assert_eq!(extract_u64(above, "total_cost"), total);
}

/// Invariant 3: Checkpoint & replay conservation (`prefix + suffix == unsplit`).
#[test]
fn fuel_v2_checkpoint_and_replay_conservation() {
    let f = complete_unsat_cnf(5);
    let policy = "macro leaf = solve-leaf\nmacro go = split 1 recurse leaf\n";
    let unsplit_log = pilot_solo(f.clone(), &format!("{policy}eval-seq go\naudit-work\n"));
    let unsplit = unsplit_log
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    let audit = unsplit_log
        .lines()
        .find(|l| l.contains(r#""event":"audit_work""#))
        .unwrap();
    assert!(audit.contains(r#""consistent":true"#), "{audit}");
    let unsplit_cost = extract_u64(unsplit, "total_cost");
    assert!(unsplit_cost > 10);

    let cp = std::env::temp_dir().join(format!("fuel-v2-acc-{}.pilotcp", std::process::id()));
    let cut_limit = unsplit_cost / 2;
    let prefix_log = pilot_solo(
        f.clone(),
        &format!(
            "{policy}cutoff-cost {cut_limit}\neval-seq go\ncheckpoint c\nsave-checkpoint c {}\n",
            cp.display()
        ),
    );
    let prefix = prefix_log
        .lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap();
    assert!(prefix.contains(r#""verdict":"CUTOFF""#), "{prefix}");
    let prefix_cost = extract_u64(prefix, "total_cost");
    assert!(prefix_cost > 0 && prefix_cost < unsplit_cost);

    let bytes = std::fs::read(&cp).unwrap();
    assert!(
        bytes.starts_with(b"Pilot-v48-fuel-v2\n"),
        "unexpected checkpoint header"
    );

    let resume_log = pilot_solo(
        f,
        &format!(
            "load-checkpoint c {}\nresume c 1000000\naudit-work\n",
            cp.display()
        ),
    );
    let _ = std::fs::remove_file(&cp);
    let resumed = resume_log
        .lines()
        .find(|l| l.contains(r#""event":"resume""#))
        .unwrap();
    let resumed_audit = resume_log
        .lines()
        .find(|l| l.contains(r#""event":"audit_work""#))
        .unwrap();
    assert!(
        resumed_audit.contains(r#""consistent":true"#),
        "{resumed_audit}"
    );
    assert!(resumed.contains(r#""verdict":"UNSAT""#), "{resumed}");
    assert_eq!(extract_u64(resumed, "total_cost"), unsplit_cost);
    assert_eq!(extract_u64(resumed, "logical_cost"), unsplit_cost);
    let replay = extract_u64(resumed, "replay_cost");
    assert_eq!(
        extract_u64(resumed, "physical_total_cost"),
        unsplit_cost + replay
    );
}

#[test]
fn fuel_v2_interruption_ownership_and_checkpoint_migration() {
    let status = std::process::Command::new("python3")
        .args(["tests/v48/verify.py", env!("CARGO_BIN_EXE_blackboard_sat")])
        .status()
        .unwrap();
    assert!(status.success());
}

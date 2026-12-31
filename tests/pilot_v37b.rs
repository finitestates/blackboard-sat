//! Reproduce the Schur coloring session, keeping the original clause order.
use blackboard_sat::{
    lit::Formula,
    pilot::{run_pilot_io, PilotConfig},
};
use std::io::Cursor;

fn schur(n: usize) -> Formula {
    let mut clauses = Vec::new();
    let var = |i: usize, c: usize| (i - 1) * 3 + c;
    for a in 1..=n {
        clauses.push(format!("{} {} {} 0", var(a, 1), var(a, 2), var(a, 3)));
        for (i, j) in [(1, 2), (1, 3), (2, 3)] {
            clauses.push(format!("-{} -{} 0", var(a, i), var(a, j)));
        }
        for b in a..=n - a {
            for c in 1..=3 {
                let mut xs = vec![a, b, a + b];
                xs.dedup();
                clauses.push(
                    xs.iter()
                        .map(|&i| format!("-{} ", var(i, c)))
                        .collect::<String>()
                        + "0",
                );
            }
        }
    }
    Formula::parse_dimacs(&format!(
        "p cnf {} {}\n{}\n",
        3 * n,
        clauses.len(),
        clauses.join("\n")
    ))
    .unwrap()
}

fn run(f: Formula, cmds: &str) -> String {
    let mut log = vec![];
    run_pilot_io(
        f,
        PilotConfig {
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(cmds),
        &mut log,
    );
    String::from_utf8(log).unwrap()
}

#[test]
fn ranks_match_displayed_prefix_after_reduction() {
    for (cmd, sel, key) in [
        ("wave", "@top-wave", "lit"),
        ("wave-vars", "@top-wave-var", "var"),
    ] {
        let log = run(schur(13), &format!("seq assume 1 ; pass t0\n{cmd} 6\n{cmd} 12\neval-seq assume {sel}#8 {sel}#9 {sel}#10\n"));
        let marker = format!("\"{key}\":");
        let rows: Vec<Vec<_>> = log
            .lines()
            .filter(|s| s.contains(&marker))
            .map(|s| {
                s.split(&marker)
                    .skip(1)
                    .map(|v| v.split(',').next().unwrap())
                    .collect()
            })
            .collect();
        assert_eq!(rows[0], rows[1][..6]);
        assert!(
            log.contains(&format!("assume[{}]", rows[1][7..10].join(", "))),
            "{log}"
        );
    }
}

#[test]
fn inactive_assumptions_fail_without_committing_a_partial_macro() {
    // The binary forces variable 2 false once 1 is set.
    let f = Formula::parse_dimacs("p cnf 5 3\n-1 -2 0\n3 4 5 0\n-3 -4 -5 0\n").unwrap();
    let log=run(f,"seq assume 1 ; pass t0 ; assume 2\neval-seq assume 1 ; pass t0 ; assume 2\nstatus\nseq assume 1 ; pass t0\nassume 2\neval-assume -2\nprobe 2\nexplain assume 2\n");
    assert_eq!(log.matches("Variable 2 is inactive").count(), 6, "{log}");
    assert_eq!(
        log.matches("\"event\":\"status\",\"step\":0").count(),
        2,
        "{log}"
    );
    assert!(!log.contains("\"verdict\""));
}

#[test]
fn repeated_schur_autopilot_cost_is_stable() {
    let log = run(schur(14), &"auto\n".repeat(40));
    let cost: Vec<_> = log
        .lines()
        .filter(|l| l.contains("\"event\":\"autopilot\""))
        .map(|l| {
            assert!(l.contains("\"verdict\":\"UNSAT\""));
            l.split("\"solver_cost\":")
                .nth(1)
                .unwrap()
                .split(',')
                .next()
                .unwrap()
                .parse::<u64>()
                .unwrap()
        })
        .collect();
    assert_eq!(cost.len(), 40);
    assert!(
        cost[0] > 0 && cost.iter().all(|&t| t == cost[0]),
        "{cost:?}"
    );
}

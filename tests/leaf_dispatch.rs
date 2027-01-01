//! Leaf counters and dispatch from the native solver root.
use blackboard_sat::{
    lit::Formula,
    rfs::{measured_leaf, solve_rfs, solve_rfs_parallel, LeafStats, RfsConfig},
    scheduler::SolveOutcome,
};

fn fixed(n: usize) -> Formula {
    let units: String = (1..=n).map(|i| format!("{i} 0\n")).collect();
    Formula::parse_dimacs(&format!("p cnf {n} {n}\n{units}")).unwrap()
}

#[test]
fn all_three_tiers_prune_fixed_assignments_and_merge_raw_work() {
    let mut total = LeafStats::default();
    for n in [1, 7, 8, 14, 15, 21, 22] {
        let (model, s) = measured_leaf(&fixed(n));
        assert!(model.is_some());
        let possible = 1u64 << n.saturating_sub(7);
        assert_eq!(s.possible_blocks, possible);
        assert_eq!(s.tested_blocks, 1);
        assert_eq!(s.sieved_blocks, possible - 1);
        assert_eq!(s.unvisited(), 0);
        assert_eq!(s.top_visited, u64::from(n > 14));
        assert_eq!(s.mid_survivors, u64::from(n > 7));
        assert!(s.work.ticks >= 2 * n as u64);
        total.merge(&s);
    }
    assert_eq!(total.calls, 7);
    assert_eq!(total.sat, 7);
    assert_eq!(total.tiers, [2, 2, 3]);
    assert_eq!(total.tested_blocks, 7);
    assert_eq!(total.unvisited(), 0);
}

#[test]
fn sat_short_circuit_is_distinct_from_sieving() {
    let clause = (1..=22)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(" ");
    let f = Formula::parse_dimacs(&format!("p cnf 22 1\n{clause} 0\n")).unwrap();
    let (model, s) = measured_leaf(&f);
    assert!(model.is_some());
    assert_eq!(s.tested_blocks, 1);
    assert_eq!(s.sieved_blocks, 0);
    assert_eq!(s.unvisited(), 32767);
    assert_eq!(s.partition_checks, (8..=22).sum::<u64>());
    assert_eq!(s.clause_checks, 1);
    assert!(s.work.ticks > 0);
    assert_eq!(s.legacy.cost(), 32768 + 22 + 1);
    assert!(s.work.cost() < s.legacy.cost());
}

#[test]
fn early_conflict_charges_only_visited_masks() {
    let f = Formula::parse_dimacs("p cnf 3 3\n1 0\n-1 0\n2 3 0\n").unwrap();
    let (model, s) = measured_leaf(&f);
    assert!(model.is_none());
    assert_eq!(s.early_breaks, 1);
    assert_eq!(s.intersections, 2);
    assert!(s.work.ticks > 0);
    assert_eq!(s.unvisited(), 0);
}

#[test]
fn opt_in_root_uses_measured_work_once_serial_and_parallel() {
    let f = fixed(14);
    let cfg = RfsConfig {
        leaf_limit: 14,
        root_leaf: true,
        ..Default::default()
    };
    let (_, expected) = measured_leaf(&f);
    let mut check_work = blackboard_sat::work::Work::default();
    assert_eq!(f.active_vars_metered(&mut check_work), 14);
    let mut expected_total = expected.work;
    expected_total += check_work;
    for (result, stats, _) in [solve_rfs(&f, cfg), solve_rfs_parallel(&f, cfg, 4)] {
        assert!(matches!(result, SolveOutcome::Sat(_)));
        assert_eq!(stats.leaf_calls, 1);
        assert_eq!(stats.leaf_stats, expected);
        assert_eq!(stats.work, expected_total);
    }
    for other in [
        RfsConfig {
            root_leaf: false,
            ..cfg
        },
        RfsConfig {
            leaf_limit: 0,
            ..cfg
        },
        RfsConfig {
            leaf_limit: 13,
            ..cfg
        },
    ] {
        assert_eq!(solve_rfs(&f, other).1.leaf_calls, 0);
    }
}

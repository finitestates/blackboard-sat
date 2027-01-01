//! One test in this binary keeps the process-wide allocation counter isolated.
use blackboard_sat::{
    alloc,
    lit::Formula,
    parallel::solve_parallel,
    reversible::{Board, UBoard},
    scheduler::SolveOutcome,
};
use std::fmt::Write;

#[global_allocator]
static TRACK: alloc::TrackingAlloc = alloc::TrackingAlloc;

#[test]
fn random_three_sat_matches_production_without_search_allocations() {
    let gates = Formula::parse_dimacs("p cnf 4 3\n1 2 0\n-1 3 0\n-3 4 0").unwrap();
    let mut board = UBoard::new(&gates).unwrap();
    let mut projected = [0; 5];
    let start = alloc::alloc_count();
    board.ext_def_and(2, 4).unwrap();
    board.ext_def_xor(3, 5).unwrap();
    board.bve_step_fwd(1).unwrap();
    board.subst_step_fwd(3, 5).unwrap();
    assert!(board.solve_into(&mut projected).unwrap());
    assert!(board.subst_step_bwd());
    assert!(board.bve_step_bwd());
    assert_eq!(alloc::alloc_count(), start);
    assert!(gates.verify_model(&projected));
    let mut seed = 0x6a09_e667_f3bc_c909_u64;
    let mut random = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut counts = [0; 2];
    for case in 0..128 {
        let n = 4 + case % 9;
        let m = n * [2, 4, 5, 8][case % 4];
        let mut text = format!("p cnf {n} {m}\n");
        for _ in 0..m {
            let mut used = 0u32;
            while used.count_ones() < 3 {
                let v = 1 + (random() as usize) % n;
                if used & (1 << v) != 0 {
                    continue;
                }
                used |= 1 << v;
                let sign = if random() & 1 == 0 { "" } else { "-" };
                write!(text, "{sign}{v} ").unwrap();
            }
            text.push_str("0\n");
        }
        let formula = Formula::parse_dimacs(&text).unwrap();
        let mut board = Board::new(&formula).unwrap();
        let snapshot = board.clone();
        let mut model = vec![0; formula.num_vars + 1];
        let start = alloc::alloc_count();
        let sat = board.solve_into(&mut model).unwrap();
        assert_eq!(alloc::alloc_count(), start, "case {case} allocated");
        assert_eq!(board, snapshot, "case {case} failed to unwind");
        if sat {
            assert!(formula.verify_model(&model), "case {case}");
        }
        let reference = match solve_parallel(&formula, 1).0 {
            SolveOutcome::Sat(m) => {
                assert!(formula.verify_model(&m));
                true
            }
            SolveOutcome::Unsat => false,
            SolveOutcome::Interrupted => panic!("interrupted on case {case}"),
        };
        assert_eq!(sat, reference, "case {case}: {text}");
        // The two board constructions allocate. Neither elimination,
        // search, model lifting nor rollback may allocate after setup.
        let mut bve = UBoard::with_capacity(&formula, m, 3 * m, n).unwrap();
        let original = UBoard::with_capacity(&formula, m, 3 * m, n).unwrap();
        let start = alloc::alloc_count();
        let depth = (1..=n).filter(|&v| bve.bve_step_fwd(v).is_ok()).count();
        assert_eq!(alloc::alloc_count(), start, "BVE allocated on case {case}");
        model.fill(0);
        let start = alloc::alloc_count();
        assert_eq!(bve.solve_into(&mut model), Ok(reference), "case {case}");
        if reference {
            bve.lift_model(&mut model).unwrap();
            assert!(formula.verify_model(&model), "invalid lift on case {case}");
        }
        assert!(bve.bve_steps_bwd(depth));
        assert_eq!(
            alloc::alloc_count(),
            start,
            "lift or undo allocated on case {case}"
        );
        assert_eq!(bve, original, "BVE failed to unwind on case {case}");
        counts[usize::from(sat)] += 1;
    }
    assert!(!counts.contains(&0));
    println!("{} UNSAT, {} SAT", counts[0], counts[1]);
}

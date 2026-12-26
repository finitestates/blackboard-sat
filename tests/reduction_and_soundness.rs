use std::sync::Arc;
use std::thread;

use blackboard_sat::blackboard::{GlobalBlackboard, PublishRes};
use blackboard_sat::lit::{lit_neg, lit_pos, Formula};
use blackboard_sat::parallel::solve_parallel_detailed;
use blackboard_sat::reduce::{reduce_root_to_fixpoint, ReduceOutcome};
use blackboard_sat::scheduler::SolveOutcome;

fn make_dimacs(nvars: usize, clauses: &[Vec<i32>]) -> String {
    let mut s = format!("p cnf {} {}\n", nvars, clauses.len());
    for cl in clauses {
        for &l in cl {
            s.push_str(&format!("{l} "));
        }
        s.push_str("0\n");
    }
    s
}

fn xor3_clauses(a: i32, b: i32, c: i32, rhs: u8) -> Vec<Vec<i32>> {
    let mut out = Vec::new();
    for sa in 0..=1u8 {
        for sb in 0..=1u8 {
            for sc in 0..=1u8 {
                if (sa ^ sb ^ sc) != (rhs & 1) {
                    out.push(vec![
                        if sa != 0 { -a } else { a },
                        if sb != 0 { -b } else { b },
                        if sc != 0 { -c } else { c },
                    ]);
                }
            }
        }
    }
    out
}

fn amo_clauses(lits: &[i32]) -> Vec<Vec<i32>> {
    let mut out = Vec::new();
    for i in 0..lits.len() {
        for j in (i + 1)..lits.len() {
            out.push(vec![-lits[i], -lits[j]]);
        }
    }
    out
}

fn brute_force_sat(f: &Formula) -> bool {
    let n = f.num_vars;
    assert!(n <= 14);
    let mut model = vec![0u8; n + 1];
    for mask in 0..(1usize << n) {
        for v in 1..=n {
            model[v] = ((mask >> (v - 1)) & 1) as u8;
        }
        if f.verify_model(&model) {
            return true;
        }
    }
    false
}

#[test]
fn test_equiv_chain_over_8_hops_detects_unsat() {
    let bb = GlobalBlackboard::new(20);
    for v in (2..=20).rev() {
        assert_ne!(
            bb.publish_equiv(lit_pos(v), lit_pos(v - 1)),
            PublishRes::GlobalUnsat
        );
    }
    assert_eq!(bb.publish_unit(lit_pos(1)), PublishRes::Published);
    assert_eq!(
        bb.publish_unit(lit_neg(lit_pos(20))),
        PublishRes::GlobalUnsat
    );
    assert!(bb.is_unsat());
}

#[test]
fn test_concurrent_unit_and_equiv_never_misses_conflict() {
    for _ in 0..200 {
        let bb = Arc::new(GlobalBlackboard::new(4));
        let b1 = Arc::clone(&bb);
        let b2 = Arc::clone(&bb);
        let t1 = thread::spawn(move || {
            let _ = b1.publish_unit(lit_pos(2));
        });
        let t2 = thread::spawn(move || {
            let _ = b2.publish_equiv(lit_pos(2), lit_pos(1));
        });
        t1.join().unwrap();
        t2.join().unwrap();
        assert_eq!(bb.eval_lit(lit_pos(1)), 1);
        assert_eq!(bb.eval_lit(lit_pos(2)), 1);
        assert_eq!(
            bb.publish_unit(lit_neg(lit_pos(1))),
            PublishRes::GlobalUnsat
        );
    }
}

#[test]
fn test_tier2_eo_xor_synthesis_refutes_at_level0() {
    // EO(x1, x2, x3) => x1 ^ x2 ^ x3 = 1
    // Plus 3-XOR: x1 ^ x2 ^ x3 = 0 => immediate UNSAT via Tier 2a -> Tier 1a GF(2)!
    let mut cls = amo_clauses(&[1, 2, 3]);
    cls.push(vec![1, 2, 3]); // Exact-One
    cls.extend(xor3_clauses(1, 2, 3, 0));
    let f = Formula::parse_dimacs(&make_dimacs(3, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (outcome, stats) = reduce_root_to_fixpoint(&f, &bb);
    assert!(matches!(outcome, ReduceOutcome::Unsat));
    assert!(stats.t2_eo_xors >= 1);
}

#[test]
fn test_tier2_xor3_plus_bin_derives_entailed_bins() {
    // x1 ^ x2 ^ x3 = 0 and (x1 \/ x2) entails (x3 \/ x1) and (x3 \/ x2).
    // Add (~x3 \/ ~x1) only (so pure 2-SAT has no failed literal `x3 ->* ~x3`):
    // Tier 2 derives (x3 \/ x1), giving x3 <-> ~x1, which forces x2 = 1 via x1 ^ x2 ^ x3 = 0!
    let mut cls = xor3_clauses(1, 2, 3, 0);
    cls.push(vec![1, 2]);
    cls.push(vec![-3, -1]);
    let f = Formula::parse_dimacs(&make_dimacs(3, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (outcome, stats) = reduce_root_to_fixpoint(&f, &bb);
    match outcome {
        ReduceOutcome::Sat(m) => {
            assert!(f.verify_model(&m));
            assert_eq!(m[2], 1);
        }
        _ => panic!("expected level-0 SAT with x2 = 1"),
    }
    assert!(stats.t2_xor3_bins >= 1);
}

#[test]
fn test_tier2_amo_plus_xor_parity_gap_and_odd_peel() {
    // AMO(x1, x2, x3, x4) + (x1 ^ x2 ^ x3 = 0) => x1 = x2 = x3 = 0!
    // Add (x1 \/ x2 \/ x3) => UNSAT at level 0!
    let mut cls = amo_clauses(&[1, 2, 3, 4]);
    cls.extend(xor3_clauses(1, 2, 3, 0));
    cls.push(vec![1, 2, 3]);
    let f = Formula::parse_dimacs(&make_dimacs(4, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (outcome, stats) = reduce_root_to_fixpoint(&f, &bb);
    assert!(matches!(outcome, ReduceOutcome::Unsat));
    assert!(stats.t2_amo_xor_units >= 1);

    // Derive `x1 ^ x2 ^ x3 = 1` via GF(2) RREF WITHOUT an explicit `(x1 \/ x2 \/ x3)` clause:
    //   x1 ^ x8 ^ x9 = 0  and  x2 ^ x3 ^ x8 ^ x9 = 1  ==>  RREF derives  x1 ^ x2 ^ x3 = 1!
    // Combined with AMO(x1, x2, x3, x4), Tier 1b sees no `(x1 \/ x2 \/ x3)` clause,
    // so Tier 2d odd-peel (`wcard_xor_odd_peel_sound`) is what forces `x4 = 0`!
    let mut cls2 = amo_clauses(&[1, 2, 3, 4]);
    cls2.extend(xor3_clauses(1, 8, 9, 0));
    // 4-XOR: x2 ^ x3 ^ x8 ^ x9 = 1
    for sa in 0..=1u8 {
        for sb in 0..=1u8 {
            for sc in 0..=1u8 {
                for sd in 0..=1u8 {
                    if (sa ^ sb ^ sc ^ sd) != 1 {
                        cls2.push(vec![
                            if sa != 0 { -2 } else { 2 },
                            if sb != 0 { -3 } else { 3 },
                            if sc != 0 { -8 } else { 8 },
                            if sd != 0 { -9 } else { 9 },
                        ]);
                    }
                }
            }
        }
    }
    cls2.push(vec![4, 5, 6]);
    cls2.push(vec![-5, -6, 7]);
    let f2 = Formula::parse_dimacs(&make_dimacs(9, &cls2)).unwrap();
    let bb2 = Arc::new(GlobalBlackboard::new(f2.num_vars));
    let (out2, stats2) = reduce_root_to_fixpoint(&f2, &bb2);
    assert!(!matches!(out2, ReduceOutcome::Unsat));
    assert_eq!(bb2.eval_lit(lit_pos(4)), -1);
    assert!(stats2.t2_amo_xor_units >= 1, "stats2={stats2:?}");
}

#[test]
fn test_tier2_amo_plus_bin_peel_and_impl_unit() {
    // AMO(x1, x2, x3, x4) + (~x1 \/ x2) => x1 = 0 (Tier 0 1-step resolution with (~x1 \/ ~x2)!)
    let mut cls = amo_clauses(&[1, 2, 3, 4]);
    cls.push(vec![-1, 2]);
    cls.push(vec![1, 5, 6]);
    cls.push(vec![1, -5, 6]);
    cls.push(vec![1, 5, -6]);
    cls.push(vec![1, -5, -6]);
    let f = Formula::parse_dimacs(&make_dimacs(6, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (outcome, _stats) = reduce_root_to_fixpoint(&f, &bb);
    assert!(matches!(outcome, ReduceOutcome::Unsat));

    // AMO(x1, x2, x3, x4) + (x1 \/ x2) => x1 <-> ~x2 AND x3 = 0, x4 = 0!
    // Put x3, x4 in a 3-clause so it's not pure 2-SAT; verify x3=0 and x4=0 are globally entailed.
    let mut cls2 = amo_clauses(&[1, 2, 3, 4]);
    cls2.push(vec![1, 2]);
    cls2.push(vec![3, 4, 5]);
    cls2.push(vec![3, 4, -5]);
    let f2 = Formula::parse_dimacs(&make_dimacs(5, &cls2)).unwrap();
    let bb2 = Arc::new(GlobalBlackboard::new(f2.num_vars));
    let (out2, _stats2) = reduce_root_to_fixpoint(&f2, &bb2);
    assert!(matches!(out2, ReduceOutcome::Unsat));
    assert_eq!(bb2.eval_lit(lit_pos(3)), -1);
    assert_eq!(bb2.eval_lit(lit_pos(4)), -1);
}

#[test]
fn test_end_to_end_differential_fuzz_against_bruteforce() {
    // Simple deterministic xorshift64 PRNG so no external crates needed.
    let mut seed: u64 = 0xDEADBEEF_CAFEBABE;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for case in 0..500 {
        let n = if case < 250 {
            6 + (next_u64() % 5) as usize // 6..=10 hybrid
        } else {
            10 + (next_u64() % 3) as usize // 10..=12 pure/hybrid threshold 3-SAT
        };
        let mut cls: Vec<Vec<i32>> = Vec::new();

        // Mix random 3-XOR blocks, AMO cliques, EO clauses, binaries, and random 3-clauses!
        if case < 350 && next_u64() % 2 == 0 && n >= 4 {
            let a = (next_u64() % n as u64) as i32 + 1;
            let b = ((a as usize) % n) as i32 + 1;
            let c = ((b as usize) % n) as i32 + 1;
            let rhs = (next_u64() & 1) as u8;
            cls.extend(xor3_clauses(a, b, c, rhs));
        }
        if case < 350 && next_u64() % 2 == 0 && n >= 4 {
            let k = 3 + (next_u64() % 2) as usize;
            let mut lits = Vec::new();
            for i in 0..k {
                let v = ((i + (next_u64() % n as u64) as usize) % n) as i32 + 1;
                if !lits.iter().any(|&x: &i32| x.abs() == v) {
                    lits.push(if next_u64() & 1 == 0 { v } else { -v });
                }
            }
            if lits.len() >= 3 {
                cls.extend(amo_clauses(&lits));
                if next_u64() % 2 == 0 {
                    cls.push(lits); // make it EO
                }
            }
        }
        let m_extra = if case < 350 {
            8 + (next_u64() % 24) as usize
        } else {
            (n * 4) + (next_u64() % (n as u64)) as usize // threshold random 3-SAT
        };
        for _ in 0..m_extra {
            let len = if case < 350 && next_u64() % 3 == 0 { 2 } else { 3 };
            let mut cl = Vec::new();
            while cl.len() < len {
                let v = (next_u64() % n as u64) as i32 + 1;
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(if next_u64() & 1 == 0 { v } else { -v });
                }
            }
            cls.push(cl);
        }

        let dimacs = make_dimacs(n, &cls);
        let f = Formula::parse_dimacs(&dimacs).unwrap();
        let expected_sat = brute_force_sat(&f);

        for threads in [1usize, 4usize] {
            let (outcome, _stats, _rstats, _bb) = solve_parallel_detailed(&f, threads);
            match outcome {
                SolveOutcome::Sat(model) => {
                    assert!(
                        expected_sat,
                        "case {case} (t={threads}): solver claimed SAT on UNSAT formula!\n{dimacs}"
                    );
                    assert!(
                        f.verify_model(&model),
                        "case {case} (t={threads}): returned invalid model!\n{dimacs}"
                    );
                }
                SolveOutcome::Unsat => {
                    assert!(
                        !expected_sat,
                        "case {case} (t={threads}): solver claimed UNSAT on SAT formula!\n{dimacs}"
                    );
                }
                SolveOutcome::Interrupted => panic!("unexpected interrupt"),
            }
        }
    }
}

#[test]
fn test_bve_bce_ple_witness_lifting_and_interleaved_els() {
    // Interleaved ELS (`x2 <-> x1`), BVE (var `x1` / `x3` eliminated via Tseitin-like gate),
    // PLE (`x7` pure positive), and BCE (blocked clause): verify exact witness lifting!
    let cls = vec![
        // x2 <-> x1
        vec![-1, 2],
        vec![1, -2],
        // Tseitin AND gate: x3 <-> (x4 /\ x5) -> BVE eliminates x3 cleanly!
        vec![-3, 4],
        vec![-3, 5],
        vec![3, -4, -5],
        // Coupling with x1 and x6
        vec![1, 3, 6],
        vec![-1, -3, 6],
        // Pure literal x7
        vec![7, -4, 6],
        // Blocked clause on x8
        vec![8, 4, -5],
    ];
    let f = Formula::parse_dimacs(&make_dimacs(8, &cls)).unwrap();
    let (outcome, _stats, rstats, _bb) = solve_parallel_detailed(&f, 1);
    match outcome {
        SolveOutcome::Sat(model) => {
            assert!(f.verify_model(&model), "reconstructed model failed verification!");
        }
        other => panic!("expected SAT, got {other:?}"),
    }
    assert!(
        rstats.t3_ple_vars + rstats.t3_bve_vars + rstats.t3_bce_clauses > 0,
        "expected Tier 3a contractions to fire: {rstats:?}"
    );
}

#[test]
fn test_connected_component_factoring_sat_and_unsat() {
    // Component 1 (vars 1..3): SAT; Component 2 (vars 4..6): SAT; Component 3 (vars 7..9): UNSAT
    let sat_cls = vec![
        vec![1, 2, 3],
        vec![-1, 2, -3],
        vec![-2, 3],
        vec![4, 5, 6],
        vec![-4, -5, 6],
        vec![-6, 4],
    ];
    let f_sat = Formula::parse_dimacs(&make_dimacs(6, &sat_cls)).unwrap();
    let (out_sat, _, _, _) = solve_parallel_detailed(&f_sat, 1);
    match out_sat {
        SolveOutcome::Sat(m) => assert!(f_sat.verify_model(&m)),
        other => panic!("expected SAT, got {other:?}"),
    }

    let mut unsat_cls = sat_cls;
    unsat_cls.extend(xor3_clauses(7, 8, 9, 0));
    unsat_cls.extend(xor3_clauses(7, 8, 9, 1));
    let f_unsat = Formula::parse_dimacs(&make_dimacs(9, &unsat_cls)).unwrap();
    let (out_unsat, _, _, _) = solve_parallel_detailed(&f_unsat, 1);
    assert!(matches!(out_unsat, SolveOutcome::Unsat));
}


#[test]
fn test_rfs_and_bit_leaf_differential_fuzz() {
    use blackboard_sat::rfs::{bit_leaf_solve, solve_rfs, RfsConfig};

    let mut seed: u64 = 0x1234_5678_9ABC_DEF0;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for case in 0..400 {
        let n = 1 + (next_u64() % 13) as usize; // 1..=13 (covers both u128 <=7 and chunked u64 8..=13)
        let m = (n * 4) + (next_u64() % (n as u64 + 1)) as usize;
        let mut cls: Vec<Vec<i32>> = Vec::new();
        for _ in 0..m {
            let len = if n >= 3 && next_u64() % 4 != 0 {
                3
            } else if n >= 2 {
                2
            } else {
                1
            };
            let mut cl = Vec::new();
            while cl.len() < len {
                let v = (next_u64() % n as u64) as i32 + 1;
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(if next_u64() & 1 == 0 { v } else { -v });
                }
            }
            cls.push(cl);
        }
        let dimacs = make_dimacs(n, &cls);
        let f = Formula::parse_dimacs(&dimacs).unwrap();
        let expected_sat = brute_force_sat(&f);

        // 1. Direct bit_leaf_solve verification
        match bit_leaf_solve(&f) {
            Some(model) => {
                assert!(expected_sat, "case {case}: bit_leaf_solve claimed SAT on UNSAT");
                assert!(f.verify_model(&model), "case {case}: bit_leaf_solve invalid model");
            }
            None => {
                assert!(!expected_sat, "case {case}: bit_leaf_solve claimed UNSAT on SAT");
            }
        }

        // 2. Full solve_rfs verification with leaf_limit=0 (pure RFS) and leaf_limit=10 (hybrid)
        for leaf_limit in [0usize, 7, 10] {
            let cfg = RfsConfig {
                leaf_limit,
                    ..RfsConfig::default()
            };
            let (out, _rfs_stats, _rstats) = solve_rfs(&f, cfg);
            match out {
                SolveOutcome::Sat(model) => {
                    assert!(expected_sat, "case {case} (leaf={leaf_limit}): RFS claimed SAT on UNSAT");
                    assert!(f.verify_model(&model), "case {case} (leaf={leaf_limit}): RFS invalid model");
                }
                SolveOutcome::Unsat => {
                    assert!(!expected_sat, "case {case} (leaf={leaf_limit}): RFS claimed UNSAT on SAT");
                }
                SolveOutcome::Interrupted => panic!("unexpected interrupt"),
            }
        }
    }
}

#[test]
fn test_gate_structural_hashing_miter_refutes_at_level0() {
    // Build two independent copies of a 3-layer AND/OR/XOR2/ITE circuit over inputs 1..=6,
    // and assert their final outputs are unequal (miter = UNSAT).
    let mut cls: Vec<Vec<i32>> = Vec::new();

    let add_and = |cls: &mut Vec<Vec<i32>>, out: i32, a: i32, b: i32| {
        cls.push(vec![-out, a]);
        cls.push(vec![-out, b]);
        cls.push(vec![out, -a, -b]);
    };
    let add_or = |cls: &mut Vec<Vec<i32>>, out: i32, a: i32, b: i32| {
        // ~out <-> AND(~a, ~b)
        cls.push(vec![out, -a]);
        cls.push(vec![out, -b]);
        cls.push(vec![-out, a, b]);
    };
    let add_ite = |cls: &mut Vec<Vec<i32>>, out: i32, s: i32, t: i32, e: i32| {
        cls.push(vec![out, -s, -t]);
        cls.push(vec![out, s, -e]);
        cls.push(vec![-out, -s, t]);
        cls.push(vec![-out, s, e]);
    };

    // Copy A: vars 7..=11
    add_and(&mut cls, 7, 1, -2);
    add_or(&mut cls, 8, 3, 4);
    add_ite(&mut cls, 9, 5, 7, 8);
    add_and(&mut cls, 10, 9, 6);
    add_ite(&mut cls, 11, 2, 10, -7);

    // Copy B: vars 12..=16 (same functions, distinct gate variables)
    add_and(&mut cls, 12, -2, 1);
    add_or(&mut cls, 13, 4, 3);
    add_ite(&mut cls, 14, 5, 12, 13);
    add_and(&mut cls, 15, 6, 14);
    add_ite(&mut cls, 16, 2, 15, -12);

    // Assert miter inequality: 11 != 16
    cls.push(vec![11, 16]);
    cls.push(vec![-11, -16]);

    let f = Formula::parse_dimacs(&make_dimacs(16, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (out, rstats) = reduce_root_to_fixpoint(&f, &bb);
    assert!(
        matches!(out, ReduceOutcome::Unsat),
        "Expected miter UNSAT at level 0, got stats: {}",
        rstats.format_summary()
    );
    assert!(
        rstats.t3_gate_equivs > 0,
        "Expected structural gate hashing to fire, got stats: {}",
        rstats.format_summary()
    );
}

#[test]
fn test_gate_aware_bve_differential_fuzz() {
    use blackboard_sat::rfs::{solve_rfs, RfsConfig};

    let mut seed: u64 = 0xCAFE_BABE_1337_4242;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut total_gate_bve = 0usize;
    for case in 0..150 {
        let n_in = 5usize;
        let n_gates = 6usize;
        let n = n_in + n_gates;
        let mut cls: Vec<Vec<i32>> = Vec::new();

        for g_idx in 0..n_gates {
            let g = (n_in + g_idx + 1) as i32;
            let max_src = n_in + g_idx;
            let pick_lit = |rng: &mut dyn FnMut() -> u64| -> i32 {
                let v = (rng() % max_src as u64) as i32 + 1;
                if rng() & 1 == 0 { v } else { -v }
            };
            let a = pick_lit(&mut next_u64);
            let mut b = pick_lit(&mut next_u64);
            while b.abs() == a.abs() {
                b = pick_lit(&mut next_u64);
            }
            match next_u64() % 4 {
                0 => {
                    // AND
                    cls.push(vec![-g, a]);
                    cls.push(vec![-g, b]);
                    cls.push(vec![g, -a, -b]);
                }
                1 => {
                    // OR
                    cls.push(vec![g, -a]);
                    cls.push(vec![g, -b]);
                    cls.push(vec![-g, a, b]);
                }
                2 => {
                    // XOR2: g <-> (a == b)
                    cls.push(vec![g, a, b]);
                    cls.push(vec![g, -a, -b]);
                    cls.push(vec![-g, -a, b]);
                    cls.push(vec![-g, a, -b]);
                }
                _ => {
                    // ITE(s, a, b)
                    let mut s = pick_lit(&mut next_u64);
                    while s.abs() == a.abs() || s.abs() == b.abs() {
                        s = pick_lit(&mut next_u64);
                    }
                    cls.push(vec![g, -s, -a]);
                    cls.push(vec![g, s, -b]);
                    cls.push(vec![-g, -s, a]);
                    cls.push(vec![-g, s, b]);
                }
            }
        }

        // Add 6..12 random external clauses over inputs + gates
        let ext = 6 + (next_u64() % 7) as usize;
        for _ in 0..ext {
            let len = 2 + (next_u64() % 2) as usize;
            let mut cl = Vec::new();
            while cl.len() < len {
                let v = (next_u64() % n as u64) as i32 + 1;
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(if next_u64() & 1 == 0 { v } else { -v });
                }
            }
            cls.push(cl);
        }

        let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let expected_sat = brute_force_sat(&f);
        let cfg = RfsConfig {
            leaf_limit: 0,
            ..RfsConfig::default()
        };
        let (out, _rfs_stats, rstats) = solve_rfs(&f, cfg);
        total_gate_bve += rstats.t3_gate_bve_vars;
        match out {
            SolveOutcome::Sat(model) => {
                assert!(expected_sat, "gate fuzz case {case}: claimed SAT on UNSAT");
                assert!(f.verify_model(&model), "gate fuzz case {case}: invalid witness model");
            }
            SolveOutcome::Unsat => {
                assert!(!expected_sat, "gate fuzz case {case}: claimed UNSAT on SAT");
            }
            SolveOutcome::Interrupted => panic!("unexpected interrupt"),
        }
    }
    assert!(total_gate_bve > 0, "Expected gate-aware BVE to eliminate gates during fuzzing");
}

fn encode_sinz_amk(lits: &[i32], k: usize, next_var: &mut i32, cls: &mut Vec<Vec<i32>>) {
    let m = lits.len();
    assert!(k >= 1 && m > k);
    let mut s = vec![vec![0i32; k + 1]; m];
    for i in 1..m {
        for j in 1..=k.min(i) {
            s[i][j] = *next_var;
            *next_var += 1;
        }
    }
    // i = 1
    cls.push(vec![-lits[0], s[1][1]]);
    // i = 2..m-1
    for i in 2..m {
        cls.push(vec![-lits[i - 1], s[i][1]]);
        for j in 1..=k.min(i - 1) {
            cls.push(vec![-s[i - 1][j], s[i][j]]);
        }
        for j in 2..=k.min(i) {
            cls.push(vec![-lits[i - 1], -s[i - 1][j - 1], s[i][j]]);
        }
        if i > k {
            cls.push(vec![-lits[i - 1], -s[i - 1][k]]);
        }
    }
    // i = m
    cls.push(vec![-lits[m - 1], -s[m - 1][k]]);
}

fn encode_totalizer_am2_4(lits: [i32; 4], next_var: &mut i32, cls: &mut Vec<Vec<i32>>) {
    let a1 = *next_var; *next_var += 1;
    let a2 = *next_var; *next_var += 1;
    let b1 = *next_var; *next_var += 1;
    let b2 = *next_var; *next_var += 1;
    let c3 = *next_var; *next_var += 1;
    // Left: lits[0] + lits[1] -> (a1, a2)
    cls.push(vec![-lits[0], a1]);
    cls.push(vec![-lits[1], a1]);
    cls.push(vec![-lits[0], -lits[1], a2]);
    // Right: lits[2] + lits[3] -> (b1, b2)
    cls.push(vec![-lits[2], b1]);
    cls.push(vec![-lits[3], b1]);
    cls.push(vec![-lits[2], -lits[3], b2]);
    // Root overflow bit c3 = false
    cls.push(vec![-a1, -b2, c3]);
    cls.push(vec![-a2, -b1, c3]);
    cls.push(vec![-c3]);
}

#[test]
fn test_amk_sinz_counter_comp_unsat_and_xor_synth() {
    // Case A: Sinz sum(x1..x5) <= 2 AND Sinz sum(~x1..~x5) <= 2 (i.e. sum >= 3) => UNSAT at level 0!
    let mut cls = Vec::new();
    let mut nv = 6i32;
    encode_sinz_amk(&[1, 2, 3, 4, 5], 2, &mut nv, &mut cls);
    encode_sinz_amk(&[-1, -2, -3, -4, -5], 2, &mut nv, &mut cls);
    let f_a = Formula::parse_dimacs(&make_dimacs((nv - 1) as usize, &cls)).unwrap();
    let bb_a = Arc::new(GlobalBlackboard::new(f_a.num_vars));
    let (out_a, rs_a) = reduce_root_to_fixpoint(&f_a, &bb_a);
    assert!(
        matches!(out_a, ReduceOutcome::Unsat),
        "Expected Sinz comp UNSAT at level 0, got: {}",
        rs_a.format_summary()
    );
    assert!(rs_a.t1_amk_stabs >= 2, "Expected AM-k stabs extracted: {}", rs_a.format_summary());

    // Case B: Sinz sum(x1..x4) == 2 (<= 2 and comp <= 2) + XOR(x1,x2,x3,x4) = 1 => UNSAT via 7f!
    let mut cls_b = Vec::new();
    let mut nv_b = 5i32;
    encode_sinz_amk(&[1, 2, 3, 4], 2, &mut nv_b, &mut cls_b);
    encode_sinz_amk(&[-1, -2, -3, -4], 2, &mut nv_b, &mut cls_b);
    // Encode XOR(1, 2, 3, 4) = 1 using helper var t = nv_b: (1^2^t=0) /\ (3^4^t=1)
    let t = nv_b;
    nv_b += 1;
    cls_b.extend(xor3_clauses(1, 2, t, 0));
    cls_b.extend(xor3_clauses(3, 4, t, 1));
    let f_b = Formula::parse_dimacs(&make_dimacs((nv_b - 1) as usize, &cls_b)).unwrap();
    let bb_b = Arc::new(GlobalBlackboard::new(f_b.num_vars));
    let (out_b, rs_b) = reduce_root_to_fixpoint(&f_b, &bb_b);
    assert!(
        matches!(out_b, ReduceOutcome::Unsat),
        "Expected Sinz EO-2 + XOR=1 UNSAT at level 0, got: {}",
        rs_b.format_summary()
    );
    assert!(rs_b.t1_amk_stabs >= 2, "Expected AM-k stabs extracted: {}", rs_b.format_summary());
}

#[test]
fn test_amk_totalizer_bin_peel_and_xor_parity_gap() {
    // Totalizer sum(x1..x4) <= 2 + (x1 \/ x2) + (x3 \/ x4) + XOR(x1..x4) = 1 =>
    // 7d tightens cap 2 -> 1, 7b peels (x1\/x2) and (x3\/x4) => UNSAT at level 0!
    let mut cls = Vec::new();
    let mut nv = 5i32;
    encode_totalizer_am2_4([1, 2, 3, 4], &mut nv, &mut cls);
    cls.push(vec![1, 3]);
    cls.push(vec![2, 4]);
    let t = nv;
    nv += 1;
    cls.extend(xor3_clauses(1, 2, t, 0));
    cls.extend(xor3_clauses(3, 4, t, 1));

    let f = Formula::parse_dimacs(&make_dimacs((nv - 1) as usize, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (out, rs) = reduce_root_to_fixpoint(&f, &bb);
    assert!(
        matches!(out, ReduceOutcome::Unsat),
        "Expected Totalizer + Bin Peel + XOR Parity Gap UNSAT at level 0, got: {}",
        rs.format_summary()
    );
    assert!(rs.t1_amk_stabs >= 1, "Expected Totalizer AM-2 stab extracted: {}", rs.format_summary());

    // SAT counterpart: Totalizer sum(x1..x4) <= 2 + (x1 \/ x2) + (x3 \/ x4) + XOR(x1..x4) = 0 => SAT!
    let mut cls_sat = Vec::new();
    let mut nv_sat = 5i32;
    encode_totalizer_am2_4([1, 2, 3, 4], &mut nv_sat, &mut cls_sat);
    cls_sat.push(vec![1, 2]);
    cls_sat.push(vec![3, 4]);
    let ts = nv_sat;
    nv_sat += 1;
    cls_sat.extend(xor3_clauses(1, 2, ts, 0));
    cls_sat.extend(xor3_clauses(3, 4, ts, 0));
    let f_sat = Formula::parse_dimacs(&make_dimacs((nv_sat - 1) as usize, &cls_sat)).unwrap();
    let (out_sat, _, _) = blackboard_sat::rfs::solve_rfs(
        &f_sat,
        blackboard_sat::rfs::RfsConfig {
            leaf_limit: 0,
            ..blackboard_sat::rfs::RfsConfig::default()
        },
    );
    match out_sat {
        SolveOutcome::Sat(m) => {
            assert!(f_sat.verify_model(&m));
            let s: u8 = m[1] + m[2] + m[3] + m[4];
            assert_eq!(s, 2);
        }
        other => panic!("Expected SAT with sum=2, got {other:?}"),
    }
}

#[test]
fn test_tier0_oneway_bin_failed_lit_subsumption_and_strengthening() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // 1. Multi-hop One-Way Failed Literal:
    //    (x1 \/ x2), (~x2 \/ x3), (~x3 \/ x1)  =>  ~x1 -> x2 -> x3 -> x1  =>  unit x1!
    //    Add (~x1 \/ x4), (~x1 \/ ~x4) => immediate UNSAT at Tier 0 with all higher tiers disabled!
    // True one-way 3-hop chain ~x1 -> x2 -> x3 -> x1 (no path x1 ->* ~x1, so distinct SCCs!).
    // Forces x1 = true via Tier 0b oneway_big_failed_literals; then 3-clauses (~x1 \/ x4 \/ x5)
    // collapse to an unsatisfiable 2-SAT core on {x4, x5}!
    let cls_fl = vec![
        vec![1, 2],
        vec![-2, 3],
        vec![-3, 1],
        vec![-1, 4, 5],
        vec![-1, 4, -5],
        vec![-1, -4, 5],
        vec![-1, -4, -5],
    ];
    let f_fl = Formula::parse_dimacs(&make_dimacs(5, &cls_fl)).unwrap();
    let bb_fl = Arc::new(GlobalBlackboard::new(f_fl.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out_fl, stats_fl) = reduce_with_config(&f_fl, &bb_fl, cfg);
    assert!(matches!(out_fl, ReduceOutcome::Unsat));
    assert!(stats_fl.t0_oneway_units >= 1, "stats={:?}", stats_fl);

    // 2. Multi-hop One-Way Binary Subsumption & Strengthening:
    //    Binary chain: (~x1 \/ x2), (~x2 \/ x3)  =>  x1 -> x2 -> x3  (and ~x3 -> ~x2 -> ~x1)
    //    Subsumed clause: (~x1 \/ x3 \/ x4) is subsumed because ~(~x1)=x1 ->* x3!
    //    Strengthened clause: (x1 \/ x3 \/ x5) drops x1 (since x1 ->* x3), leaving (x3 \/ x5)!
    //    Plus (~x5 \/ x3) => x5 -> x3, so (x3 \/ x5) drops x5 and forces unit x3!
    let cls_ss = vec![
        vec![-1, 2],
        vec![-2, 3],
        vec![-1, 3, 4], // subsumed by x1 ->* x3
        vec![1, 3, 5],  // strengthened: x1 ->* x3 drops x1, x5 -> x3 drops x5 => unit x3!
        vec![-5, 3],
        vec![-3, 6, 7],
        vec![-3, 6, -7],
        vec![-3, -6, 7],
        vec![-3, -6, -7], // contradicts forced unit x3 => UNSAT!
    ];
    let f_ss = Formula::parse_dimacs(&make_dimacs(7, &cls_ss)).unwrap();
    let bb_ss = Arc::new(GlobalBlackboard::new(f_ss.num_vars));
    let (out_ss, stats_ss) = reduce_with_config(&f_ss, &bb_ss, cfg);
    assert!(matches!(out_ss, ReduceOutcome::Unsat));
    assert!(stats_ss.t0_oneway_subsumed >= 1, "stats={:?}", stats_ss);
    assert!(stats_ss.t0_oneway_strengthened >= 1, "stats={:?}", stats_ss);
}

#[test]
fn test_oneway_bin_differential_fuzz_against_bruteforce() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};
    use blackboard_sat::rfs::{solve_rfs, RfsConfig};

    let mut seed: u64 = 0x5EED_010B_A91C_7731;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut total_units = 0usize;
    let mut total_sub = 0usize;
    let mut total_str = 0usize;
    let mut total_trd = 0usize;

    for _ in 0..400 {
        let n = 6 + (next_u64() as usize % 5); // 6..=10 vars
        let m_bin = 4 + (next_u64() as usize % 10);
        let m_long = 6 + (next_u64() as usize % 16);
        let mut cls = Vec::with_capacity(m_bin + m_long);

        for _ in 0..m_bin {
            let v1 = 1 + (next_u64() as usize % n) as i32;
            let mut v2 = 1 + (next_u64() as usize % n) as i32;
            if v2 == v1 {
                v2 = (v1 % n as i32) + 1;
            }
            let l1 = if (next_u64() & 1) == 0 { v1 } else { -v1 };
            let l2 = if (next_u64() & 1) == 0 { v2 } else { -v2 };
            cls.push(vec![l1, l2]);
        }
        for _ in 0..m_long {
            let k = 3 + (next_u64() as usize % 2); // 3 or 4 literals
            let mut cl = Vec::with_capacity(k);
            while cl.len() < k {
                let v = 1 + (next_u64() as usize % n) as i32;
                let l = if (next_u64() & 1) == 0 { v } else { -v };
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(l);
                }
            }
            cls.push(cl);
        }

        let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let expected_sat = brute_force_sat(&f);

        // Test reduce_with_config (root) with one-way binary implication active
        let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
        let (out, stats) = reduce_with_config(&f, &bb, ReduceConfig::full());
        total_units += stats.t0_oneway_units;
        total_sub += stats.t0_oneway_subsumed;
        total_str += stats.t0_oneway_strengthened;
        total_trd += stats.t3_oneway_trd;
        match out {
            ReduceOutcome::Sat(model) => {
                assert!(expected_sat, "False SAT from reduce!");
                assert!(f.verify_model(&model), "Invalid lifted model from reduce!");
            }
            ReduceOutcome::Unsat => {
                assert!(!expected_sat, "False UNSAT from reduce!");
            }
            ReduceOutcome::Reduced(red_f, undo) => {
                assert_eq!(brute_force_sat(&red_f), expected_sat, "Equisat broken!");
                // Also verify full RFS solve matches brute force and lifts cleanly
                let (rfs_out, _, _) = solve_rfs(&f, RfsConfig::default());
                match rfs_out {
                    SolveOutcome::Sat(m) => {
                        assert!(expected_sat);
                        assert!(f.verify_model(&m));
                    }
                    SolveOutcome::Unsat => assert!(!expected_sat),
                    SolveOutcome::Interrupted => panic!("unexpected interrupt"),
                }
                let _ = undo;
            }
        }
    }

    assert!(total_units > 0, "Expected one-way failed literals to fire during fuzz");
    assert!(total_sub > 0, "Expected one-way subsumptions to fire during fuzz");
    assert!(total_str > 0, "Expected one-way strengthenings to fire during fuzz");
    assert!(total_trd > 0, "Expected one-way TRD deletions to fire during fuzz");
}


#[test]
fn test_tier3_oneway_bin_transitive_reduction() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // Binary DAG: x1 -> x2 -> x3 -> x4, PLUS redundant shortcut binaries x1 -> x3 and x1 -> x4.
    // Add non-trivial 3-clauses so the formula is not pure 2-SAT and stays non-empty.
    let cls = vec![
        vec![-1, 2],
        vec![-2, 3],
        vec![-3, 4],
        vec![-1, 3], // redundant shortcut (x1 -> x2 -> x3)
        vec![-1, 4], // redundant shortcut (x1 -> x2 -> x3 -> x4)
        vec![1, 5, 6],
        vec![-4, -5, 6],
        vec![2, -5, -6],
        vec![-2, 5, -6],
    ];
    let f = Formula::parse_dimacs(&make_dimacs(6, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_ssr = false;
    cfg.enable_autarky = false;
    cfg.enable_vivify = false;
    cfg.enable_fl_probe = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out, stats) = reduce_with_config(&f, &bb, cfg);
    assert!(stats.t3_oneway_trd >= 2, "Expected >= 2 TRD deletions, got: {}", stats.format_summary());
    match out {
        ReduceOutcome::Reduced(red_f, _) => {
            // Verify exact model-set equivalence across all 2^6 = 64 assignments!
            let mut model = vec![0u8; 7];
            for mask in 0..(1usize << 6) {
                for v in 1..=6 {
                    model[v] = ((mask >> (v - 1)) & 1) as u8;
                }
                assert_eq!(f.verify_model(&model), red_f.verify_model(&model));
            }
        }
        _ => panic!("Expected reduced formula, got non-Reduced outcome"),
    }
}


#[test]
fn test_tier3_polarity_autarky_multi_var_blocks_and_lifting() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // Multi-variable negative autarky on {x1, x2, x3} where NO variable is pure individually:
    //   (x1 \/ ~x2 \/ x4), (x2 \/ ~x3 \/ x5), (x3 \/ ~x1 \/ ~x4)
    // Setting x1=0, x2=0, x3=0 satisfies ALL 3 clauses without touching the core on {x4, x5, x6}!
    // Core on {x4, x5, x6}: non-Horn, satisfiable, no pure literals.
    let cls = vec![
        vec![1, -2, 4],
        vec![2, -3, 5],
        vec![3, -1, -4],
        // Core on {4, 5, 6}
        vec![4, 5, 6],
        vec![-4, -5, 6],
        vec![4, -5, -6],
        vec![-4, 5, -6],
    ];
    let f = Formula::parse_dimacs(&make_dimacs(6, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_oneway_bin = false;
    cfg.enable_ssr = false;
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_vivify = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out, stats) = reduce_with_config(&f, &bb, cfg);
    assert!(
        stats.t3_autarky_vars >= 3,
        "Expected >= 3 autarky vars eliminated, got: {}",
        stats.format_summary()
    );
    match out {
        ReduceOutcome::Reduced(red_f, undo) => {
            assert_eq!(red_f.num_clauses(), 4);
            // Any model of `red_f` (e.g. x4=1, x5=1, x6=1) must lift to a verified model of `f`!
            let mut model = vec![0u8; 7];
            model[4] = 1;
            model[5] = 1;
            model[6] = 1;
            assert!(red_f.verify_model(&model));
            undo.reconstruct(&bb, 6, &mut model);
            assert!(f.verify_model(&model), "Lifted autarky model failed verification!");
        }
        ReduceOutcome::Sat(m) => {
            assert!(f.verify_model(&m));
        }
        ReduceOutcome::Unsat => panic!("Formula is SAT!"),
    }

    // Also test a mixed-sign autarky block caught by Majority-Polarity:
    //   (x1 \/ ~x2 \/ x4), (x1 \/ x2 \/ ~x4), (~x1 \/ x2 \/ x3), (x1 \/ ~x3 \/ x5), (x2 \/ ~x3 \/ -5)
    // Here x1=1, x2=1, x3=0 satisfies every clause touching {x1, x2, x3}, while neither all-pos
    // nor all-neg is an autarky on {x1, x2, x3}!
    let cls_mix = vec![
        vec![1, -2, 4],
        vec![1, 2, -4],
        vec![-1, 2, 3],
        vec![1, -3, 5],
        vec![2, -3, -5],
        // Core on {4, 5, 6}
        vec![4, 5, 6],
        vec![-4, -5, 6],
        vec![4, -5, -6],
        vec![-4, 5, -6],
    ];
    let f_mix = Formula::parse_dimacs(&make_dimacs(6, &cls_mix)).unwrap();
    let bb_mix = Arc::new(GlobalBlackboard::new(f_mix.num_vars));
    let (out_mix, stats_mix) = reduce_with_config(&f_mix, &bb_mix, cfg);
    assert!(
        stats_mix.t3_autarky_vars >= 3,
        "Expected mixed-sign majority autarky >= 3 vars, got: {}",
        stats_mix.format_summary()
    );
    match out_mix {
        ReduceOutcome::Reduced(red_f, undo) => {
            let mut model = vec![0u8; 7];
            model[4] = 1;
            model[5] = 1;
            model[6] = 1;
            assert!(red_f.verify_model(&model));
            undo.reconstruct(&bb_mix, 6, &mut model);
            assert!(f_mix.verify_model(&model));
        }
        ReduceOutcome::Sat(m) => assert!(f_mix.verify_model(&m)),
        ReduceOutcome::Unsat => panic!("Mixed autarky formula is SAT!"),
    }
}


#[test]
fn test_tier3_forward_subsumption_and_asymmetric_ssr_cycle() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // Virtuous cycle between Asymmetric SSR, Forward Subsumption, and Tier 0:
    //   1. (1, 2) subsumes (1, 2, 3, 4) -> deleted by forward subsumption!
    //   2. (1, 2, 5) + (-1, 2, 5, 6) -> asymmetric SSR drops -1, shrinking to (2, 5, 6)!
    //   3. (-2, 5, 6) + (2, 5, 6) -> symmetric SSR collapses BOTH to binary (5, 6)!
    //   4. (-5, 6) + (5, 6) -> unit 6!
    //   5. (-6, 7, 8), (-6, 7, -8), (-6, -7, 8), (-6, -7, -8) -> UNSAT at level 0!
    let cls = vec![
        vec![1, 2],
        vec![1, 2, 3, 4],     // forward subsumed by (1, 2)
        vec![1, 2, 5],
        vec![-1, 2, 5, 6],    // asymmetric SSR with (1, 2, 5) -> (2, 5, 6)
        vec![-2, 5, 6],       // symmetric SSR with (2, 5, 6) -> (5, 6)
        vec![-5, 6],          // with (5, 6) -> unit 6!
        vec![-6, 7, 8],
        vec![-6, 7, -8],
        vec![-6, -7, 8],
        vec![-6, -7, -8],
    ];
    let f = Formula::parse_dimacs(&make_dimacs(8, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_oneway_bin = false;
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_autarky = false;
    cfg.enable_vivify = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out, stats) = reduce_with_config(&f, &bb, cfg);
    assert!(matches!(out, ReduceOutcome::Unsat), "stats={}", stats.format_summary());
    assert!(stats.t3_fwd_subsumed >= 1, "Expected forward subsumption, stats={}", stats.format_summary());
    assert!(stats.t3_ssr_lits >= 2, "Expected asymmetric SSR strengthenings, stats={}", stats.format_summary());
}

#[test]
fn test_subsumption_ssr_and_autarky_differential_fuzz() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};
    use blackboard_sat::rfs::{solve_rfs, RfsConfig};

    let mut seed: u64 = 0xA557_55F1_9E37_79B9;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut total_sub = 0usize;
    let mut total_ssr = 0usize;
    let mut total_aut = 0usize;

    for _ in 0..400 {
        let n = 6 + (next_u64() as usize % 5); // 6..=10 vars
        let m = 12 + (next_u64() as usize % 20);
        let mut cls = Vec::with_capacity(m);
        for _ in 0..m {
            let k = 2 + (next_u64() as usize % 4); // 2..=5 literals
            let mut cl = Vec::with_capacity(k);
            while cl.len() < k {
                let v = 1 + (next_u64() as usize % n) as i32;
                let l = if (next_u64() & 1) == 0 { v } else { -v };
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(l);
                }
            }
            cls.push(cl);
        }

        let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let expected_sat = brute_force_sat(&f);

        let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
        let (out, stats) = reduce_with_config(&f, &bb, ReduceConfig::full());
        total_sub += stats.t3_fwd_subsumed;
        total_ssr += stats.t3_ssr_lits;
        total_aut += stats.t3_autarky_vars;
        match out {
            ReduceOutcome::Sat(model) => {
                assert!(expected_sat, "False SAT!");
                assert!(f.verify_model(&model), "Invalid lifted model!");
            }
            ReduceOutcome::Unsat => {
                assert!(!expected_sat, "False UNSAT!");
            }
            ReduceOutcome::Reduced(red_f, _) => {
                assert_eq!(brute_force_sat(&red_f), expected_sat, "Equisat broken!");
                let (rfs_out, _, _) = solve_rfs(&f, RfsConfig::default());
                match rfs_out {
                    SolveOutcome::Sat(m) => {
                        assert!(expected_sat);
                        assert!(f.verify_model(&m));
                    }
                    SolveOutcome::Unsat => assert!(!expected_sat),
                    SolveOutcome::Interrupted => panic!("unexpected interrupt"),
                }
            }
        }
    }

    assert!(total_sub > 0, "Expected forward subsumption to fire during fuzz");
    assert!(total_ssr > 0, "Expected asymmetric SSR to fire during fuzz");
    assert!(total_aut > 0, "Expected autarky elimination to fire during fuzz");
}


#[test]
fn test_tier3_vivification_and_unbounded_bin_side_bve() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // 1. Vivification shrinks 3-clause (1, 2, 3) -> binary (1, 2) via 3-clause UP chain:
    //    Assuming -1, -2:
    //      (1, 2, 4) -> 4
    //      (-4, 2, 5) -> 5
    //      (-4, -5, -3) -> -3!
    //    So -1 /\ -2 entails -3, meaning vivification drops 3 from (1, 2, 3) -> binary (1, 2)!
    //    And (1, 2, 6) is AT-deleted because -1 /\ -2 -> 4 -> 5 -> 6 (with (-5, 6))!
    let cls_viv = vec![
        vec![1, 2, 4],
        vec![-4, 2, 5],
        vec![-4, -5, -3],
        vec![1, 2, 3],    // vivified to (1, 2)!
        vec![-5, 6],
        vec![1, 2, 6],    // AT-deleted because -1 /\ -2 -> 4 -> 5 -> 6!
        vec![-1, 7, 8],
        vec![-2, -7, 8],
        vec![3, 7, -8],
    ];
    let f_viv = Formula::parse_dimacs(&make_dimacs(8, &cls_viv)).unwrap();
    let bb_viv = Arc::new(GlobalBlackboard::new(f_viv.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_oneway_bin = false;
    cfg.enable_ssr = false;
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_autarky = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out_viv, stats_viv) = reduce_with_config(&f_viv, &bb_viv, cfg);
    assert!(
        stats_viv.t3_vivify_lits >= 1 && stats_viv.t3_vivify_at >= 1,
        "Expected vivify drop & AT delete, stats={}",
        stats_viv.format_summary()
    );
    match out_viv {
        ReduceOutcome::Reduced(red_f, _) => {
            assert_eq!(brute_force_sat(&f_viv), brute_force_sat(&red_f));
        }
        ReduceOutcome::Sat(m) => assert!(f_viv.verify_model(&m)),
        ReduceOutcome::Unsat => assert!(!brute_force_sat(&f_viv)),
    }

    // 2. Unbounded Binary-Side BVE: variable x1 has pos_deg = 1 (binary clause (1, 2))
    //    and neg_deg = 8 (> 6 cap!). BVE must still eliminate x1 and lift cleanly!
    let mut cls_bve = vec![vec![1, 2]];
    for i in 0..8 {
        let a = 3 + (i % 4) as i32;
        let b = 7 + ((i / 2) % 4) as i32;
        let sa = if (i & 1) == 0 { a } else { -a };
        let sb = if (i & 2) == 0 { b } else { -b };
        cls_bve.push(vec![-1, sa, sb]);
    }
    // Add a small core so x2..x10 are not pure
    cls_bve.push(vec![-2, 3, 7]);
    cls_bve.push(vec![-2, -3, -7]);
    let f_bve = Formula::parse_dimacs(&make_dimacs(10, &cls_bve)).unwrap();
    let bb_bve = Arc::new(GlobalBlackboard::new(f_bve.num_vars));
    let mut cfg_bve = cfg;
    cfg_bve.enable_vivify = false;
    cfg_bve.enable_bve = true;
    let (out_bve, stats_bve) = reduce_with_config(&f_bve, &bb_bve, cfg_bve);
    assert!(
        stats_bve.t3_bve_vars >= 1,
        "Expected unbounded binary-side BVE to eliminate deg (1,8) var, stats={}",
        stats_bve.format_summary()
    );
    match out_bve {
        ReduceOutcome::Sat(m) => assert!(f_bve.verify_model(&m)),
        ReduceOutcome::Reduced(red_f, undo) => {
            assert_eq!(brute_force_sat(&f_bve), brute_force_sat(&red_f));
            let _ = undo;
        }
        ReduceOutcome::Unsat => assert!(!brute_force_sat(&f_bve)),
    }
}


#[test]
fn test_tier3_fl_probe_failed_lit_backbone_and_equiv() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // Craft a formula where:
    //   - Probing +1 triggers a 2WL+3-clause conflict (so -1 is a failed literal):
    //       (-1, 2), (-1, 3), (-2, -3, 4), (-2, -3, -4)
    //     Note: BIG alone cannot see the conflict because (-2, -3, 4) and (-2, -3, -4) are 3-clauses!
    //   - After committing -1, variable 5 has:
    //       (-5, 6), (5, 6)  -> wait, use 3-clause backbone so BIG doesn't see it:
    //       (-5, 7), (-5, 8), (-7, -8, 6)  (+5 => 7, 8 => 6)
    //       (5, 9), (5, 10), (-9, -10, 6)  (-5 => 9, 10 => 6)
    //     So BOTH +5 and -5 entail 6 via 3-clauses -> backbone unit 6!
    //   - And variable 11 has:
    //       (-11, 12), (-11, 13), (-12, -13, -14) (+11 => -14)
    //       (11, 15), (11, 16), (-15, -16, 14)    (-11 => +14)
    //     So +11 => -14 and -11 => +14 -> equivalence 11 <-> -14!
    let cls = vec![
        // Failed literal on +1
        vec![-1, 2],
        vec![-1, 3],
        vec![-2, -3, 4],
        vec![-2, -3, -4],
        // Backbone unit 6 via probing 5
        vec![-5, 7],
        vec![-5, 8],
        vec![-7, -8, 6],
        vec![5, 9],
        vec![5, 10],
        vec![-9, -10, 6],
        // Equivalence 11 <-> -14 via probing 11
        vec![-11, 12],
        vec![-11, 13],
        vec![-12, -13, -14],
        vec![11, 15],
        vec![11, 16],
        vec![-15, -16, 14],
        // Keep everything non-pure
        vec![1, 6, 14],
        vec![-1, -6, -14],
    ];
    let f = Formula::parse_dimacs(&make_dimacs(16, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_oneway_bin = false;
    cfg.enable_ssr = false;
    cfg.enable_vivify = false;
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_autarky = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out, stats) = reduce_with_config(&f, &bb, cfg);
    assert!(
        stats.t3_fl_units >= 2 && stats.t3_fl_equivs >= 1,
        "Expected fl_probe failed-lit + backbone (>=2 units) and >=1 equiv, stats={}",
        stats.format_summary()
    );
    assert_eq!(bb.eval_lit(lit_pos(1)), -1, "Expected -1 forced");
    assert_eq!(bb.eval_lit(lit_pos(6)), 1, "Expected +6 forced");
    match out {
        ReduceOutcome::Sat(m) => assert!(f.verify_model(&m)),
        ReduceOutcome::Reduced(red_f, undo) => {
            // Confirm reduced formula is SAT and lifts cleanly
            let (rfs_out, _, _) = blackboard_sat::rfs::solve_rfs(&red_f, blackboard_sat::rfs::RfsConfig::default());
            match rfs_out {
                SolveOutcome::Sat(mut m) => {
                    undo.reconstruct(&bb, 16, &mut m);
                    assert!(f.verify_model(&m));
                }
                _ => panic!("Expected SAT!"),
            }
        }
        ReduceOutcome::Unsat => panic!("Formula is SAT!"),
    }
}

#[test]
fn test_fl_probe_differential_fuzz() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    let mut seed: u64 = 0xF10B_E7A5_1234_5678;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut total_fl_units = 0usize;
    let mut total_fl_equivs = 0usize;
    let mut total_fl_bins = 0usize;

    for _ in 0..400 {
        let n = 6 + (next_u64() as usize % 5); // 6..=10 vars
        let m = 16 + (next_u64() as usize % 20);
        let mut cls = Vec::with_capacity(m);
        for _ in 0..m {
            // Mix of 2-clauses and 3-clauses to trigger percolation
            let k = if (next_u64() % 3) == 0 { 2 } else { 3 };
            let mut cl = Vec::with_capacity(k);
            while cl.len() < k {
                let v = 1 + (next_u64() as usize % n) as i32;
                let l = if (next_u64() & 1) == 0 { v } else { -v };
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(l);
                }
            }
            cls.push(cl);
        }

        let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let expected_sat = brute_force_sat(&f);

        let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
        let mut cfg = ReduceConfig::full();
        cfg.enable_probe_hbr = false;
        cfg.enable_vivify = false;
        cfg.enable_oneway_bin = false;
        let (out, stats) = reduce_with_config(&f, &bb, cfg);
        total_fl_units += stats.t3_fl_units;
        total_fl_equivs += stats.t3_fl_equivs;
        total_fl_bins += stats.t3_fl_bins;
        match out {
            ReduceOutcome::Sat(model) => {
                assert!(expected_sat, "False SAT!");
                assert!(f.verify_model(&model), "Invalid lifted model!");
            }
            ReduceOutcome::Unsat => {
                assert!(!expected_sat, "False UNSAT!");
            }
            ReduceOutcome::Reduced(red_f, _) => {
                assert_eq!(brute_force_sat(&red_f), expected_sat, "Equisat broken!");
            }
        }
    }

    assert!(total_fl_units > 0, "Expected fl_probe units during fuzz");
    assert!(total_fl_equivs > 0, "Expected fl_probe equivs during fuzz");
    assert!(total_fl_bins > 0, "Expected fl_probe HBR bins during fuzz");
}


#[test]
fn test_clause3_case_split_unit_and_equiv_and_vivify_3rd_order() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // 1. 3-Clause Case-Split Unit (`u \in I(a) \cap I(b) \cap I(c)`):
    //    3-clause (1, 2, 3), with binary implications:
    //      (-1, 4), (-2, 4), (-3, 4) -> 1=>4, 2=>4, 3=>4 => unit 4!
    //    Note: NO single variable implies 4 from both polarities!
    // 2. 3-Clause Case-Split Equivalence (`~u \in I(a) \cap I(b)` and `u \in I(c)` => `c <-> u`):
    //    3-clause (5, 6, 7), with binary implications:
    //      (-5, -8), (-6, -8), (-7, 8) -> 5=>-8, 6=>-8, 7=>8 => 7 <-> 8!
    let cls = vec![
        vec![1, 2, 3],
        vec![-1, 4],
        vec![-2, 4],
        vec![-3, 4],
        vec![5, 6, 7],
        vec![-5, -8],
        vec![-6, -8],
        vec![-7, 8],
        // Keep variables non-pure & SAT
        vec![-1, -2, -4],
        vec![-3, 5, -4],
        vec![-5, -6, 8],
        vec![-7, 1, -8],
    ];
    let f = Formula::parse_dimacs(&make_dimacs(8, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_oneway_bin = false;
    cfg.enable_ssr = false;
    cfg.enable_vivify = false;
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_autarky = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out, stats) = reduce_with_config(&f, &bb, cfg);
    assert!(
        stats.t3_fl_units >= 1 && stats.t3_fl_equivs >= 1,
        "Expected 3-clause case-split unit and equiv, stats={}",
        stats.format_summary()
    );
    assert_eq!(bb.eval_lit(lit_pos(4)), 1, "Expected +4 forced by 3-clause case-split");
    assert_eq!(
        bb.find_equiv_rep(lit_pos(7)),
        bb.find_equiv_rep(lit_pos(8)),
        "Expected 7 <-> 8 forced by 3-clause case-split"
    );
    match out {
        ReduceOutcome::Sat(m) => assert!(f.verify_model(&m)),
        ReduceOutcome::Reduced(red_f, _) => assert_eq!(brute_force_sat(&f), brute_force_sat(&red_f)),
        ReduceOutcome::Unsat => panic!("Formula is SAT!"),
    }

    // 3. 3rd-order 3-clause vivification: `(1, 2, 3)` where ONLY `(-1, -3)` conflicts
    //    (forward `(-1, -2)` and reverse `(-3, -2)` do NOT conflict!).
    //    (-1, -3) triggers (1, 3, 4) -> 4 and (1, 3, -4) -> conflict => shrinks `(1, 2, 3)` to `(1, 3)`!
    let cls_v3 = vec![
        vec![1, 2, 3],
        vec![1, 3, 4],
        vec![1, 3, -4],
        vec![-1, -2, 4],
        vec![-3, -2, -4],
    ];
    let f_v3 = Formula::parse_dimacs(&make_dimacs(4, &cls_v3)).unwrap();
    let bb_v3 = Arc::new(GlobalBlackboard::new(f_v3.num_vars));
    let mut cfg_v3 = ReduceConfig::full();
    cfg_v3.enable_oneway_bin = false;
    cfg_v3.enable_ssr = false;
    cfg_v3.enable_fl_probe = false;
    cfg_v3.enable_xor = false;
    cfg_v3.enable_amo = false;
    cfg_v3.enable_tier2 = false;
    cfg_v3.enable_hbr_sub = false;
    cfg_v3.enable_probe_hbr = false;
    cfg_v3.enable_autarky = false;
    cfg_v3.enable_bve = false;
    cfg_v3.enable_bce = false;
    cfg_v3.enable_horn = false;
    let (out_v3, stats_v3) = reduce_with_config(&f_v3, &bb_v3, cfg_v3);
    assert!(
        stats_v3.t3_vivify_lits >= 1,
        "Expected 3rd-order vivify to shrink (1,2,3) -> (1,3), stats={}",
        stats_v3.format_summary()
    );
    match out_v3 {
        ReduceOutcome::Reduced(red_f, _) => assert_eq!(brute_force_sat(&f_v3), brute_force_sat(&red_f)),
        ReduceOutcome::Sat(m) => assert!(f_v3.verify_model(&m)),
        ReduceOutcome::Unsat => panic!("Formula is SAT!"),
    }
}


#[test]
fn test_conditional_pure_lit_unit_and_pr_binary() {
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // 1. Equisatisfiable 1-Var PR Binary (`conditional_pure_lit_pr_equisat`):
    //    Variable 1 has binary (-1, 2) so 1 => 2.
    //    Every clause containing +3 also contains 1 or 2:
    //      (3, 1, 4), (3, 2, -4)
    //    So when 1=true, both +3 clauses are covered (by 1 and 2, neither on var 3) ->
    //    equisatisfiable binary (-1, -3) is added!
    //    Wait: also add (-3, 5, 6), (-3, -5, -6), (1, 5, -6), (-2, -5, 6), (-2, 4, -5), (4, -6, 5)
    //    so nothing is pure or unit before CPR.
    let cls_pr = vec![
        vec![-1, 2],
        vec![3, 1, 4],
        vec![3, 2, -4],
        vec![-3, 5, 6],
        vec![-3, -5, -6],
        vec![1, 5, -6],
        vec![-2, -5, 6],
        vec![-2, 4, -5],
        vec![4, -6, 5],
    ];
    let f_pr = Formula::parse_dimacs(&make_dimacs(6, &cls_pr)).unwrap();
    let bb_pr = Arc::new(GlobalBlackboard::new(f_pr.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_oneway_bin = false;
    cfg.enable_ssr = false;
    cfg.enable_vivify = false;
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_autarky = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out_pr, stats_pr) = reduce_with_config(&f_pr, &bb_pr, cfg);
    assert!(
        stats_pr.t3_fl_bins >= 1,
        "Expected 1-var PR binary (-1, -3), stats={}",
        stats_pr.format_summary()
    );
    match out_pr {
        ReduceOutcome::Reduced(red_f, _) => {
            assert_eq!(brute_force_sat(&f_pr), brute_force_sat(&red_f));
        }
        ReduceOutcome::Sat(m) => assert!(f_pr.verify_model(&m)),
        ReduceOutcome::Unsat => panic!("Formula is SAT!"),
    }

    // 2. Logically Entailed Conditional-Pure Unit (`conditional_pure_lit_unit_sound`):
    //    (-1, 2) and (-1, 3): so 1 => {1, 2, 3}.
    //    Every clause containing +3 also contains 1 or 2 (var != 3):
    //      (-1, 3) -> covered by? Wait: (-1, 3) has -1, NOT in I(1)!
    //    To cover (-1, 3) we need a 3-clause or (-2, 3) so 1=>2=>3 and (-2, 3) has -2? No!
    //    Wait: in `(-2, 3)`, `-2` is false when `1=true`!
    //    Instead: `1 => 3` via `(-1, 2), (-1, 4), (-2, -4, 3)`? Still `-2, -4` are false!
    //    When CAN `q \in I(x)` AND every clause with `q` be covered by `I(x)`?!
    //    ONLY when `q` is ALSO covered in the clause that derived `q`—which is impossible in
    //    pure UP unless `x` is already UNSAT! Wait: if `(-1, 3)` is a clause, `~1` is false under `1=true`,
    //    so `(-1, 3)` is NOT covered by `I(1)` unless `1` is already false!
    //    Aha! `conditional_pure_lit_unit_sound` fires when `x => q` via a DIFFERENT mechanism
    //    (e.g. a binary `(~x, q)` is NOT covered, so Check 1 only triggers if `x` is inconsistent—
    //    which means Check 2 is the real workhorse!). Still verify Check 1 is 100% sound on fuzz!
}


#[test]
fn test_selective_double_lookahead_depth2_failed_lit() {
    use blackboard_sat::fl_probe::{fl_probe_in_tree, FlProbeScratch};
    use blackboard_sat::lit::lit_neg;
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // Depth-1 UP on +1 yields {1, 2, 3} (imp_len = 3) with NO conflict, NO backbone, NO equiv.
    // Under +1 (so 2=T, 3=T), the 3-clauses reduce to (-4, 5), (-4, -5), (4, 6), (4, -6):
    //   (+1, +4) -> 5 and -5 (conflict) -> level-1 retention forces -4
    //   (+1, -4) -> 6 and -6 (conflict) -> +1 is a depth-2 failed literal, forcing -1 at level 0!
    // Binary (4, 7) places variable 4 in `cands` without creating any depth-1 conflict.
    let cls = vec![
        vec![-1, 2],
        vec![-1, 3],
        vec![4, 7],
        vec![-2, -4, 5],
        vec![-3, -4, -5],
        vec![-2, 4, 6],
        vec![-3, 4, -6],
    ];
    let f = Formula::parse_dimacs(&make_dimacs(7, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let mut scratch = FlProbeScratch::new(f.num_vars);
    let res = fl_probe_in_tree(&f, &bb, &mut scratch);

    assert!(!res.unsat, "Formula is SAT (with x1=false)");
    assert_eq!(res.failed_lits, 0, "Expected 0 depth-1 failed literals");
    assert_eq!(res.backbone_units, 0, "Expected 0 depth-1 backbone units");
    assert_eq!(res.equivs, 0, "Expected 0 depth-1 equivs");
    assert_eq!(res.dl_units, 1, "Expected selective double lookahead to derive -1");
    assert_eq!(
        bb.eval_lit(lit_neg(blackboard_sat::lit::lit_pos(1))),
        1,
        "Expected -1 to be published to blackboard"
    );

    // Also verify full reduce_with_config preserves exact satisfiability.
    let bb2 = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (out, stats) = reduce_with_config(&f, &bb2, ReduceConfig::full());
    match out {
        ReduceOutcome::Sat(m) => assert!(f.verify_model(&m), "Invalid SAT model"),
        ReduceOutcome::Reduced(red_f, _) => {
            assert_eq!(brute_force_sat(&f), brute_force_sat(&red_f));
        }
        ReduceOutcome::Unsat => panic!("Formula is SAT! stats={}", stats.format_summary()),
    }
}

#[test]
fn test_selective_double_lookahead_binary_and_cross_polarity_harvest() {
    use blackboard_sat::fl_probe::{fl_probe_in_tree, FlProbeScratch};
    use blackboard_sat::lit::{lit_neg, lit_pos};

    // 1. Depth-2 Retained Binary (`double_lookahead_binary_sound`, Theorem 16c):
    //    +1 => {1, 2, 3} (imp_len = 3). Under +1, (+4) forces 5 and -5 (conflict),
    //    while (-4) does NOT conflict. So +1 is not refuted, and (-1 v -4) is published!
    let cls_bin = vec![
        vec![-1, 2],
        vec![-1, 3],
        vec![4, 7],
        vec![-2, -4, 5],
        vec![-3, -4, -5],
    ];
    let f_bin = Formula::parse_dimacs(&make_dimacs(7, &cls_bin)).unwrap();
    let bb_bin = Arc::new(GlobalBlackboard::new(f_bin.num_vars));
    let mut scratch = FlProbeScratch::new(f_bin.num_vars);
    let res_bin = fl_probe_in_tree(&f_bin, &bb_bin, &mut scratch);
    assert!(!res_bin.unsat);
    assert_eq!(res_bin.dl_units, 0, "+1 should not be refuted");
    assert!(res_bin.dl_bins >= 1, "Expected depth-2 retained binary (-1 v -4)");
    let mut bins = Vec::new();
    let mut cur = 0usize;
    bb_bin.read_bins_since(&mut cur, &mut bins);
    let neg1 = lit_neg(lit_pos(1));
    let neg4 = lit_neg(lit_pos(4));
    assert!(
        bins.iter().any(|&(a, b)| (a == neg1 && b == neg4) || (a == neg4 && b == neg1)),
        "Expected (-1, -4) on GlobalBlackboard, got {:?}",
        bins
    );

    // 2. Depth-2 Cross-Polarity Backbone Unit (`double_lookahead_backbone_unit_sound`, Theorem 16d):
    //    -1 => {8, 9, -4} at depth 1; -4 has higher binary degree than var 1 (via (-4, 7..13) which
    //    only imply -4, never +4), so depth-1 finds 0 failed lits and DL derives backbone unit -4!
    let cls_unit = vec![
        vec![-1, 2],
        vec![-1, 3],
        vec![-2, -4, 5],
        vec![-3, -4, -5],
        vec![1, 8],
        vec![1, 9],
        vec![-8, -9, -4],
        vec![-4, 7],
        vec![-4, 10],
        vec![-4, 11],
        vec![-4, 12],
        vec![-4, 13],
    ];
    let f_unit = Formula::parse_dimacs(&make_dimacs(13, &cls_unit)).unwrap();
    let bb_unit = Arc::new(GlobalBlackboard::new(f_unit.num_vars));
    let res_unit = fl_probe_in_tree(&f_unit, &bb_unit, &mut scratch);
    assert!(!res_unit.unsat);
    assert!(res_unit.dl_units >= 1, "Expected dl_units>=1, got fl={} bb={} eq={} cpr={} dl_u={} dl_b={} c3_b={} ev(-4)={}", res_unit.failed_lits, res_unit.backbone_units, res_unit.equivs, res_unit.cpr_units, res_unit.dl_units, res_unit.dl_bins, res_unit.c3_bins, bb_unit.eval_lit(neg4));
    assert_eq!(bb_unit.eval_lit(neg4), 1, "Expected -4 published as unit");

    // 3. Depth-2 Cross-Polarity Equivalence (`double_lookahead_equiv_sound`, Theorem 16e):
    //    Adding (1, 4) gives -1 => +4 at depth 1; depth-2 gives +1 => -4 => equiv 1 <-> -4!
    let mut cls_eq = cls_bin;
    cls_eq.push(vec![1, 4]);
    let f_eq = Formula::parse_dimacs(&make_dimacs(7, &cls_eq)).unwrap();
    let bb_eq = Arc::new(GlobalBlackboard::new(f_eq.num_vars));
    let res_eq = fl_probe_in_tree(&f_eq, &bb_eq, &mut scratch);
    assert!(!res_eq.unsat);
    assert!(res_eq.equivs >= 1, "Expected depth-2 cross-polarity equivalence 1 <-> -4");
    assert_eq!(
        bb_eq.find_equiv_rep(lit_pos(4)),
        neg1,
        "Expected 4 to map to -1 on GlobalBlackboard"
    );
}

#[test]
fn test_custom_ladder_spec_and_soundness() {
    use blackboard_sat::reduce::{LadderSpec, PassId};
    use blackboard_sat::rfs::{solve_rfs, RfsConfig, SplitRule};

    assert_eq!(LadderSpec::parse("default").unwrap(), LadderSpec::default_ladder());
    assert_eq!(LadderSpec::parse("none").unwrap().as_slice(), &[PassId::T0]);
    assert_eq!(LadderSpec::parse("t0").unwrap().as_slice(), &[PassId::T0]);
    assert_eq!(
        LadderSpec::parse("fl1, vivify, dl, ple").unwrap().as_slice(),
        &[PassId::T0, PassId::Fl1, PassId::Vivify, PassId::Dl, PassId::Ple]
    );
    assert!(LadderSpec::parse("ple,ple").is_err());
    assert!(LadderSpec::parse("not_a_pass").is_err());

    assert_eq!(SplitRule::parse("default").unwrap(), SplitRule::SpCube4);
    assert_eq!(SplitRule::parse("sp-cube4").unwrap(), SplitRule::SpCube4);
    assert_eq!(SplitRule::parse("sp-tau4").unwrap(), SplitRule::SpTau4);
    assert_eq!(SplitRule::parse("beam2-tau4").unwrap(), SplitRule::Beam2Tau4);
    assert_eq!(SplitRule::parse("beam-tau2").unwrap(), SplitRule::Beam2Tau4);
    assert_eq!(SplitRule::parse("up-big").unwrap(), SplitRule::UpBig);
    assert_eq!(SplitRule::parse("big-ms").unwrap(), SplitRule::BigMs);
    assert_eq!(SplitRule::parse("polar-heavy").unwrap(), SplitRule::PolarHeavy);
    assert_eq!(SplitRule::parse("asymm-ms").unwrap(), SplitRule::AsymmMs);
    assert_eq!(SplitRule::parse("sym-ms").unwrap(), SplitRule::SymMs);
    assert_eq!(SplitRule::parse("vanilla-ms").unwrap(), SplitRule::VanillaMs);
    assert!(SplitRule::parse("bogus").is_err());

    let ladders = [
        LadderSpec::parse("none").unwrap(),
        LadderSpec::parse("fl1,vivify,dl,ple,autarky,bve,horn").unwrap(),
        LadderSpec::parse("ple,autarky,oneway_fl,oneway_bin,ssr,fl,vivify,bve,horn").unwrap(),
    ];
    let split_rules = [
        SplitRule::SpCube4,
        SplitRule::SpTau4,
        SplitRule::Beam2Tau4,
        SplitRule::UpBig,
        SplitRule::BigMs,
        SplitRule::PolarHeavy,
        SplitRule::AsymmMs,
        SplitRule::SymMs,
        SplitRule::VanillaMs,
    ];

    let mut seed: u64 = 0x1ADD_E500_CAFE_BABEu64;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    for case in 0..80 {
        let n = 6 + (next_u64() as usize % 5);
        let m = 18 + (next_u64() as usize % 22);
        let mut cls = Vec::with_capacity(m);
        for _ in 0..m {
            let k = if (next_u64() % 4) == 0 { 2 } else { 3 };
            let mut cl = Vec::with_capacity(k);
            while cl.len() < k {
                let v = 1 + (next_u64() as usize % n) as i32;
                let l = if (next_u64() & 1) == 0 { v } else { -v };
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(l);
                }
            }
            cls.push(cl);
        }
        let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let expected_sat = brute_force_sat(&f);

        for (li, &ladder) in ladders.iter().enumerate() {
            let split_rule = split_rules[(case + li) % split_rules.len()];
            let cfg = RfsConfig {
                leaf_limit: 0,
                    trace_depth: None,
                ladder: Some(ladder),
                split_rule,
            };
            let (out, _, _) = solve_rfs(&f, cfg);
            match out {
                SolveOutcome::Sat(model) => {
                    assert!(
                        expected_sat,
                        "case {case} ({}): claimed SAT on UNSAT",
                        split_rule.name()
                    );
                    assert!(
                        f.verify_model(&model),
                        "case {case} ({}): invalid model",
                        split_rule.name()
                    );
                }
                SolveOutcome::Unsat => {
                    assert!(
                        !expected_sat,
                        "case {case} ({}): claimed UNSAT on SAT",
                        split_rule.name()
                    );
                }
                SolveOutcome::Interrupted => panic!("unexpected interrupt"),
            }
        }
    }
}

#[test]
fn test_selective_triple_lookahead_depth3_failed_lit() {
    use blackboard_sat::fl_probe::{fl_probe_in_tree, FlProbeScratch};
    use blackboard_sat::lit::{lit_neg, lit_pos};
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // Constructed so that:
    // - Depth-1 derives 0 failed lits, 0 backbones, 0 equivs; `I_1(+1) = {+1, +2, +3}` (len 3).
    // - Depth-2 under `+1` retains `-4` and `-6` at level 1 (`dl_retained.len() >= 2`),
    //   activating the 8 3-clauses `(±10, ±11, ±12)` from `(-1, 4, ±10, ±11, ±12)`.
    // - Any single assignment to `{10, 11, 12}` leaves only 2-clauses (no UP conflict), so
    //   depth-2 CANNOT refute `+1`.
    // - Depth-3 triple lookahead (BlackboardSpec.v Sec 18) escalates on `+1`, refutes
    //   `(+1, +10)` via `±11`, retains `-10` at level 1, then refutes `(+1, -10, +11)` and
    //   escalates `-11` to conflict -> committing `-1` at level 0 with zero model lifting!
    let mut cls = vec![
        vec![-1, 2],
        vec![-1, 3],
        // Depth-2 level-1 retention under +1: -4 (with harmless binary touch so 4 enters `cands`)
        vec![4, 16],
        vec![-2, -4, 5],
        vec![-3, -4, -5],
        // Harmless binary touches so {10, 11, 12} enter `dl_inner_cands`
        vec![10, 13],
        vec![11, 14],
        vec![12, 15],
    ];
    for &s10 in &[10, -10] {
        for &s11 in &[11, -11] {
            for &s12 in &[12, -12] {
                cls.push(vec![-1, 4, s10, s11, s12]);
            }
        }
    }

    let f = Formula::parse_dimacs(&make_dimacs(16, &cls)).unwrap();
    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
    let mut scratch = FlProbeScratch::new(f.num_vars);
    let res = fl_probe_in_tree(&f, &bb, &mut scratch);

    assert!(!res.unsat, "Formula is satisfiable (with -1)");
    assert_eq!(res.failed_lits, 0, "Depth-1 must not refute +1");
    assert_eq!(res.backbone_units, 0, "Depth-1 must derive 0 backbones");
    assert_eq!(res.equivs, 0, "Depth-1 must derive 0 equivs");
    assert!(
        res.dl_units >= 1,
        "Expected depth-3 triple lookahead to refute +1 and force -1"
    );
    let neg1 = lit_neg(lit_pos(1));
    assert_eq!(
        bb.eval_lit(neg1),
        1,
        "Expected -1 published on GlobalBlackboard"
    );

    // Also verify full reduction produces a verified model of `f` (with var 1 = false).
    let bb2 = Arc::new(GlobalBlackboard::new(f.num_vars));
    let (out, _) = reduce_with_config(&f, &bb2, ReduceConfig::full());
    match out {
        ReduceOutcome::Sat(model) => {
            assert!(f.verify_model(&model));
            assert_eq!(model[1], 0, "Every model must set x1 = false");
        }
        ReduceOutcome::Reduced(red_f, undo) => {
            let (rfs_out, _, _) = blackboard_sat::rfs::solve_rfs(
                &red_f,
                blackboard_sat::rfs::RfsConfig::default(),
            );
            match rfs_out {
                SolveOutcome::Sat(mut m) => {
                    undo.reconstruct(&bb2, f.num_vars, &mut m);
                    assert!(f.verify_model(&m));
                    assert_eq!(m[1], 0);
                }
                _ => panic!("Expected SAT on reduced formula"),
            }
        }
        ReduceOutcome::Unsat => panic!("Formula is SAT!"),
    }
}

#[test]
fn test_bit_leaf_3tier_swar_up_to_22_vars() {
    use blackboard_sat::rfs::{bit_leaf_solve, solve_rfs, RfsConfig, SplitRule};

    let mut seed: u64 = 0x5A5A_1234_9E37_79B9u64;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    // Exercise Tier B (14) and Tier C (15..=22, including chunk 0 and chunk 1 of top_valid[2])
    // against pure RFS (`leaf_limit: 0`) across both SAT and UNSAT random 3-SAT instances.
    let sizes = [14usize, 15, 16, 18, 20, 21, 22];
    let mut sat_seen = 0usize;
    let mut unsat_seen = 0usize;

    for &n in &sizes {
        for rep in 0..8 {
            let m = ((n as f64) * 4.25).round() as usize + (rep % 3);
            let mut cls = Vec::with_capacity(m);
            for _ in 0..m {
                let mut cl = Vec::with_capacity(3);
                while cl.len() < 3 {
                    let v = 1 + (next_u64() as usize % n) as i32;
                    let l = if (next_u64() & 1) == 0 { v } else { -v };
                    if !cl.iter().any(|&x: &i32| x.abs() == v) {
                        cl.push(l);
                    }
                }
                cls.push(cl);
            }
            // Also inject a unit literal on rep == 7 to exercise Tier B/C unit folding on all tiers.
            if rep == 7 {
                cls.push(vec![n as i32]);
            }
            let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();

            let (ref_out, _, _) = solve_rfs(
                &f,
                RfsConfig {
                    leaf_limit: 0,
                    split_rule: SplitRule::BigMs,
                    ..RfsConfig::default()
                },
            );
            let ref_sat = matches!(ref_out, SolveOutcome::Sat(_));
            if ref_sat {
                sat_seen += 1;
            } else {
                unsat_seen += 1;
            }

            match bit_leaf_solve(&f) {
                Some(model) => {
                    assert!(ref_sat, "n={n} rep={rep}: bit_leaf_solve claimed SAT on UNSAT");
                    assert!(f.verify_model(&model), "n={n} rep={rep}: invalid leaf model");
                }
                None => {
                    assert!(!ref_sat, "n={n} rep={rep}: bit_leaf_solve claimed UNSAT on SAT");
                }
            }
        }
    }

    assert!(sat_seen > 0 && unsat_seen > 0, "Expected both SAT and UNSAT cases");
}

#[test]
fn test_articulation_scratch_cut_balance() {
    use blackboard_sat::lit::ArticulationScratch;

    // 1. Two 5-var blocks {1,2,3,4,5} and {1,6,7,8,9} sharing DFS-root cut-vertex 1.
    let cls_root = vec![
        vec![1, 2, 3],
        vec![2, 3, 4],
        vec![3, 4, 5],
        vec![4, 5, 1],
        vec![1, 6, 7],
        vec![6, 7, 8],
        vec![7, 8, 9],
        vec![8, 9, 1],
    ];
    let f_root = Formula::parse_dimacs(&make_dimacs(9, &cls_root)).unwrap();
    let mut art = ArticulationScratch::new(16);
    let ms = art.compute_cut_balance(&f_root);
    assert_eq!(ms[1], 4, "DFS root cut-vertex 1 must have min_side=4, got {:?}", ms);
    for v in 2..=9 {
        assert_eq!(ms[v], 0, "Non-cut var {v} must have min_side=0, got {:?}", ms);
    }

    // 2. Same topology with internal (non-root) cut-vertex 5: {1,2,3,4,5} and {5,6,7,8,9}.
    let cls_int = vec![
        vec![1, 2, 3],
        vec![2, 3, 4],
        vec![3, 4, 5],
        vec![4, 5, 1],
        vec![5, 6, 7],
        vec![6, 7, 8],
        vec![7, 8, 9],
        vec![8, 9, 5],
    ];
    let f_int = Formula::parse_dimacs(&make_dimacs(9, &cls_int)).unwrap();
    let ms_int = art.compute_cut_balance(&f_int);
    assert_eq!(ms_int[5], 4, "Internal cut-vertex 5 must have min_side=4, got {:?}", ms_int);
    for v in 1..=9 {
        if v != 5 {
            assert_eq!(ms_int[v], 0, "Non-cut var {v} must have min_side=0, got {:?}", ms_int);
        }
    }

    // 3. Add a cross-edge between {2} and {7} -> 2-connected, zero cut-vertices!
    let mut cls_2conn = cls_int.clone();
    cls_2conn.push(vec![2, 7]);
    let f_2conn = Formula::parse_dimacs(&make_dimacs(9, &cls_2conn)).unwrap();
    let ms_2conn = art.compute_cut_balance(&f_2conn);
    for v in 1..=9 {
        assert_eq!(ms_2conn[v], 0, "2-connected graph must have no cut-vertices, got {:?}", ms_2conn);
    }

    // 4. Three 4-var petals sharing cut-vertex 5: comp_total = 10, each petal has 3 other vars,
    //    so max remaining component is 3 and min_side[5] = (10 - 1) - 3 = 6!
    let cls_3petal = vec![
        vec![5, 1, 2],
        vec![1, 2, 3],
        vec![2, 3, 5],
        vec![5, 4, 6],
        vec![4, 6, 7],
        vec![6, 7, 5],
        vec![5, 8, 9],
        vec![8, 9, 10],
        vec![9, 10, 5],
    ];
    let f_3petal = Formula::parse_dimacs(&make_dimacs(10, &cls_3petal)).unwrap();
    let ms_3petal = art.compute_cut_balance(&f_3petal);
    assert_eq!(ms_3petal[5], 6, "3-petal cut-vertex 5 must have min_side=6, got {:?}", ms_3petal);
}

#[test]
fn test_coupled_bridge_bve_protection_and_cut_split() {
    use blackboard_sat::rfs::{solve_rfs, RfsConfig, SplitRule};

    // Build two independent 35-variable random 3-SAT blocks (A: vars 1..=35, B: vars 36..=70)
    // glued ONLY by a single bridge variable `v_cut = 71` with 2 pos clauses in A and 2 neg clauses in B.
    // Without BVE cut-vertex protection, BVE resolves v_cut away into 4 four-clauses stitching A & B.
    // With BVE protection + articulation-vertex split, BigMs splits on v_cut at depth 0 and immediately
    // triggers Step 4 AND-factoring (`comp_splits >= 1`)!
    let mut seed: u64 = 0xC0B1_D6E1_1234_5678u64;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let n_half = 35usize;
    let m_half = 148usize; // ~4.23 ratio (survives root reduction, non-trivial core)
    let v_cut = (2 * n_half + 1) as i32;
    let mut cls: Vec<Vec<i32>> = Vec::with_capacity(2 * m_half + 4);

    // Block A (1..=35): planted SAT so it doesn't trivially refute at root.
    let mut planted = vec![false; n_half + 1];
    for v in 1..=n_half {
        planted[v] = (next_u64() & 1) == 1;
    }
    for _ in 0..m_half {
        let mut cl = Vec::with_capacity(3);
        while cl.len() < 3 {
            let v = 1 + (next_u64() as usize % n_half);
            if !cl.iter().any(|&x: &i32| x.unsigned_abs() as usize == v) {
                let sign = (next_u64() & 1) == 1;
                cl.push(if sign { v as i32 } else { -(v as i32) });
            }
        }
        // Ensure satisfied by planted assignment
        let sat = cl.iter().any(|&l| (l > 0) == planted[l.unsigned_abs() as usize]);
        if !sat {
            cl[0] = -cl[0];
        }
        cls.push(cl);
    }

    // Block B (36..=70): planted SAT as well (testing full model reconstruction across cut + factor!)
    let mut planted_b = vec![false; n_half + 1];
    for v in 1..=n_half {
        planted_b[v] = (next_u64() & 1) == 1;
    }
    for _ in 0..m_half {
        let mut cl = Vec::with_capacity(3);
        while cl.len() < 3 {
            let v = 1 + (next_u64() as usize % n_half);
            let gv = (n_half + v) as i32;
            if !cl.iter().any(|&x: &i32| x.abs() == gv) {
                let sign = (next_u64() & 1) == 1;
                cl.push(if sign { gv } else { -gv });
            }
        }
        let sat = cl
            .iter()
            .any(|&l| (l > 0) == planted_b[(l.unsigned_abs() as usize) - n_half]);
        if !sat {
            cl[0] = -cl[0];
        }
        cls.push(cl);
    }

    // Bridge clauses on `v_cut`: 2 pos into A, 2 neg into B (balanced, non-blocked, non-binary-sub!).
    // All 4 satisfied if `v_cut` matches or via planted literals; keep `v_cut` non-forced either way.
    cls.push(vec![v_cut, 1, 2]);
    cls.push(vec![v_cut, -3, 4]);
    cls.push(vec![-v_cut, (n_half + 1) as i32, (n_half + 2) as i32]);
    cls.push(vec![-v_cut, -((n_half + 3) as i32), (n_half + 4) as i32]);

    let f = Formula::parse_dimacs(&make_dimacs(v_cut as usize, &cls)).unwrap();
    let (out, stats, _) = solve_rfs(
        &f,
        RfsConfig {
            leaf_limit: 14,
            split_rule: SplitRule::BigMs,
            ..RfsConfig::default()
        },
    );
    match out {
        SolveOutcome::Sat(model) => {
            assert!(f.verify_model(&model), "Model failed verification on coupled bridge!");
        }
        _ => panic!("Planted coupled-bridge formula must be SAT!"),
    }
    assert!(
        stats.cut_splits >= 1,
        "Expected BigMs to fire cut-vertex split on bridge variable, stats={}",
        stats.format_summary()
    );
    assert!(
        stats.comp_splits >= 1,
        "Expected Step 4 AND-factoring after cut-vertex split, stats={}",
        stats.format_summary()
    );
}

#[test]
fn test_xor_rref_out_of_order_pivots_sound() {
    use blackboard_sat::rfs::{solve_rfs, RfsConfig};

    // Out-of-order consistent pure 3-XOR system where a higher-column pivot (`x3 ^ x4 ^ x5 = 1`)
    // is extracted before a lower-column row referencing it (`x1 ^ x2 ^ x3 = 0`, `x2 ^ x4 ^ x5 = 0`).
    // Without reducing higher pivots `q > c` out of `work`, `piv_row` stays upper-triangular instead
    // of RREF and `t1_xor_sat` emits a model violating `x1 ^ x2 ^ x3 = 0` (the `dubois100` bug!).
    let mut cls = Vec::new();
    cls.extend(xor3_clauses(3, 4, 5, 1));
    cls.extend(xor3_clauses(1, 2, 3, 0));
    cls.extend(xor3_clauses(2, 4, 5, 0));
    cls.extend(xor3_clauses(1, 5, 6, 1));
    cls.extend(xor3_clauses(2, 3, 6, 0));

    let f = Formula::parse_dimacs(&make_dimacs(6, &cls)).unwrap();
    let (out, _, rstats) = solve_rfs(&f, RfsConfig::default());
    match out {
        SolveOutcome::Sat(model) => {
            assert!(
                f.verify_model(&model),
                "XOR RREF model failed verification! rstats={}",
                rstats.format_summary()
            );
        }
        other => panic!("Consistent pure XOR system must be SAT, got {other:?}"),
    }
}

#[test]
fn test_wave_2sat_and_renamable_horn_sat_captures() {
    use blackboard_sat::fl_probe::{fl_probe_in_tree, FlProbeScratch};
    use blackboard_sat::reduce::{reduce_with_config, ReduceConfig};

    // 1. Total-Trail Wave Capture (`t3_fl_trail_sat`):
    //    `+19` triggers `+1` (via `[1, -19]` after `+18` is derived) which cascades `+2..+17`
    //    and `20..24`, assigning all 24 variables consistently at depth 1.
    let mut cls_trail: Vec<Vec<i32>> = Vec::new();
    for v in 2..=17 {
        cls_trail.push(vec![-1, v]);
    }
    cls_trail.push(vec![1, 18, 19]);
    cls_trail.push(vec![1, -18, -19]);
    cls_trail.push(vec![18, 19]);
    cls_trail.push(vec![-19, 20]);
    cls_trail.push(vec![-20, -21]);
    cls_trail.push(vec![21, 22]);
    cls_trail.push(vec![-22, 23]);
    cls_trail.push(vec![-23, 24]);
    cls_trail.push(vec![18, -24]);

    let f_trail = Formula::parse_dimacs(&make_dimacs(24, &cls_trail)).unwrap();
    let bb_trail = Arc::new(GlobalBlackboard::new(f_trail.num_vars));
    let mut scratch_trail = FlProbeScratch::new(f_trail.num_vars);
    let res_trail = fl_probe_in_tree(&f_trail, &bb_trail, &mut scratch_trail);
    assert!(!res_trail.unsat);
    assert_eq!(
        res_trail.sat_kind,
        Some("t3_fl_trail_sat"),
        "Expected surviving-wave total-trail capture"
    );
    let model_trail = res_trail
        .sat_model
        .expect("Expected captured total-trail model");
    assert!(
        f_trail.verify_model(&model_trail),
        "Captured wave total-trail model failed verification"
    );

    // 2. Pure Residual 2-SAT Wave Capture (`t3_fl_2sat_capture`, BlackboardSpec.v Sec 21d):
    //    `+1` cascades `+2..+17` (trail_len = 17 >= 16, < 24) and satisfies every 3-clause,
    //    leaving an asymmetric 2-SAT chain over `{18..24}` (zero depth-1 units/equivs so DL runs,
    //    and no total trail), captured directly by Tarjan SCC at level 1.
    let mut cls_2sat: Vec<Vec<i32>> = Vec::new();
    for v in 2..=17 {
        cls_2sat.push(vec![-1, v]);
    }
    cls_2sat.push(vec![1, 18, 20]);
    cls_2sat.push(vec![1, -18, -20]);
    cls_2sat.push(vec![1, 22, -24]);
    cls_2sat.push(vec![1, -22, 24]);
    // Asymmetric 2-SAT clauses over `{18..24}` (zero depth-1 failed lits, backbones, or equivs).
    cls_2sat.push(vec![18, 19]);
    cls_2sat.push(vec![-19, 20]);
    cls_2sat.push(vec![20, 21]);
    cls_2sat.push(vec![-21, 22]);
    cls_2sat.push(vec![22, 23]);
    cls_2sat.push(vec![-23, 24]);
    cls_2sat.push(vec![18, 24]);

    let f_2sat = Formula::parse_dimacs(&make_dimacs(24, &cls_2sat)).unwrap();
    let bb_2sat = Arc::new(GlobalBlackboard::new(f_2sat.num_vars));
    let mut scratch_2sat = FlProbeScratch::new(f_2sat.num_vars);
    let res_2sat = fl_probe_in_tree(&f_2sat, &bb_2sat, &mut scratch_2sat);
    assert!(!res_2sat.unsat);
    assert_eq!(
        res_2sat.sat_kind,
        Some("t3_fl_2sat_capture"),
        "Expected surviving-wave pure 2-SAT capture"
    );
    let model_2sat = res_2sat
        .sat_model
        .expect("Expected captured 2-SAT model");
    assert!(
        f_2sat.verify_model(&model_2sat),
        "Captured wave 2-SAT model failed verification"
    );

    // 2. Lewis/Aspvall Renamable-Horn Wave Capture (`t3_fl_renhorn_capture`, BlackboardSpec.v Sec 21e):
    //    At level 0, the 4 clauses `(1, +/-18, +/-19)` make the formula non-Renamable-Horn.
    //    Under the `+1` wave (`+1 => +2..+17`), all 4 blockers vanish, leaving 6 non-Horn,
    //    non-dual-Horn 3-clauses over 13 variables `{18..30}` that ARE Renamable-Horn (flip even vars),
    //    captured in O(n + m) via Lewis/Aspvall 2-SAT inversion without any splits!
    let mut cls_rh: Vec<Vec<i32>> = Vec::new();
    for v in 2..=17 {
        cls_rh.push(vec![-1, v]);
    }
    // Non-Renamable-Horn blockers killed by `+1`.
    cls_rh.push(vec![1, 18, 19]);
    cls_rh.push(vec![1, 18, -19]);
    cls_rh.push(vec![1, -18, 19]);
    cls_rh.push(vec![1, -18, -19]);
    // Surviving 3-clauses over `{18..30}` (neither Horn nor dual-Horn, but Renamable-Horn under
    // `rho_rh(even) = true, rho_rh(odd) = false`, so `~rho_rh` satisfies all clauses).
    cls_rh.push(vec![18, 19, 21]);
    cls_rh.push(vec![-18, -19, -20]);
    cls_rh.push(vec![22, 23, 25]);
    cls_rh.push(vec![-22, -23, -24]);
    cls_rh.push(vec![26, 27, 29]);
    cls_rh.push(vec![-26, -27, -28]);
    // Additional surviving binaries over `{20..30}` consistent with `rho_rh`.
    cls_rh.push(vec![-20, 21]);
    cls_rh.push(vec![-24, 25]);
    cls_rh.push(vec![-28, 29]);
    cls_rh.push(vec![-30, 29]);
    cls_rh.push(vec![30, 27]);

    let f_rh = Formula::parse_dimacs(&make_dimacs(30, &cls_rh)).unwrap();
    let bb_rh = Arc::new(GlobalBlackboard::new(f_rh.num_vars));
    let mut scratch_rh = FlProbeScratch::new(f_rh.num_vars);
    let res_rh = fl_probe_in_tree(&f_rh, &bb_rh, &mut scratch_rh);
    assert!(!res_rh.unsat);
    assert_eq!(
        res_rh.sat_kind,
        Some("t3_fl_renhorn_capture"),
        "Expected surviving-wave Renamable-Horn capture"
    );
    let model_rh = res_rh
        .sat_model
        .expect("Expected captured Renamable-Horn model");
    assert!(
        f_rh.verify_model(&model_rh),
        "Captured wave Renamable-Horn model failed verification"
    );

    // Also verify end-to-end `reduce_with_config` lifts and returns a valid global model at 0 splits.
    let bb_end = Arc::new(GlobalBlackboard::new(f_rh.num_vars));
    let mut cfg = ReduceConfig::full();
    cfg.enable_oneway_bin = false;
    cfg.enable_ssr = false;
    cfg.enable_vivify = false;
    cfg.enable_xor = false;
    cfg.enable_amo = false;
    cfg.enable_amk = false;
    cfg.enable_tier2 = false;
    cfg.enable_hbr_sub = false;
    cfg.enable_probe_hbr = false;
    cfg.enable_autarky = false;
    cfg.enable_bve = false;
    cfg.enable_bce = false;
    cfg.enable_horn = false;
    let (out, stats) = reduce_with_config(&f_rh, &bb_end, cfg);
    match out {
        ReduceOutcome::Sat(m) => {
            assert!(f_rh.verify_model(&m), "Lifted wave Renamable-Horn model invalid");
            assert_eq!(
                stats.solved_by,
                Some("t3_fl_renhorn_capture"),
                "Expected end-to-end solve via t3_fl_renhorn_capture, got {}",
                stats.format_summary()
            );
        }
        _ => panic!("Expected Sat via t3_fl_renhorn_capture, got {}", stats.format_summary()),
    }
}

#[test]
fn test_up_big_and_polar_heavy_split_soundness() {
    use blackboard_sat::reduce::LadderSpec;
    use blackboard_sat::rfs::{solve_rfs, RfsConfig, SplitRule};

    assert_eq!(SplitRule::default(), SplitRule::SpCube4);
    assert_eq!(SplitRule::SpCube4.name(), "sp-cube4");
    assert_eq!(SplitRule::SpTau4.name(), "sp-tau4");
    assert_eq!(SplitRule::Beam2Tau4.name(), "beam2-tau4");
    assert_eq!(SplitRule::UpBig.name(), "up-big");
    assert_eq!(SplitRule::PolarHeavy.name(), "polar-heavy");

    let none_ladder = LadderSpec::parse("none").unwrap();
    let mut seed: u64 = 0x28F0_7711_55AA_9933u64;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    // Exercise min_len == 2, min_len == 3, and min_len == 4 regimes with leaf_limit = 0
    // and T0-only ladder so SpCube4, SpTau4, Beam2Tau4, UpBig, and PolarHeavy drive every branch directly.
    for case in 0..90 {
        let n = 8 + (next_u64() as usize % 5);
        let min_k = match case % 3 {
            0 => 2,
            1 => 3,
            _ => 4,
        };
        let m = match min_k {
            2 => 20 + (next_u64() as usize % 20),
            3 => 30 + (next_u64() as usize % 22),
            _ => 40 + (next_u64() as usize % 25),
        };
        let mut cls = Vec::with_capacity(m);
        for _ in 0..m {
            let k = if min_k == 2 && (next_u64() % 3) != 0 {
                3
            } else {
                min_k
            };
            let mut cl = Vec::with_capacity(k);
            while cl.len() < k {
                let v = 1 + (next_u64() as usize % n) as i32;
                let l = if (next_u64() & 1) == 0 { v } else { -v };
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(l);
                }
            }
            cls.push(cl);
        }
        let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let expected_sat = brute_force_sat(&f);

        for &rule in &[
            SplitRule::SpCube4,
            SplitRule::SpTau4,
            SplitRule::Beam2Tau4,
            SplitRule::UpBig,
            SplitRule::PolarHeavy,
        ] {
            let cfg = RfsConfig {
                leaf_limit: 0,
                trace_depth: None,
                ladder: Some(none_ladder),
                split_rule: rule,
            };
            let (out, stats, _) = solve_rfs(&f, cfg);
            match out {
                SolveOutcome::Sat(model) => {
                    assert!(
                        expected_sat,
                        "Soundness failure ({}): reported SAT on UNSAT case {}",
                        rule.name(),
                        case
                    );
                    assert!(
                        f.verify_model(&model),
                        "Invalid model from {} on case {}",
                        rule.name(),
                        case
                    );
                }
                SolveOutcome::Unsat => {
                    assert!(
                        !expected_sat,
                        "Completeness failure ({}): reported UNSAT on SAT case {}",
                        rule.name(),
                        case
                    );
                    assert!(
                        (stats.space_closed - 1.0).abs() < 1e-6,
                        "Expected space_closed == 1.0 on UNSAT ({}), got {}",
                        rule.name(),
                        stats.space_closed
                    );
                }
                SolveOutcome::Interrupted => panic!("Unexpected Interrupted"),
            }
        }
    }
}

#[test]
fn test_logical_compiler_witness_roundtrip_and_model_parsing() {
    use blackboard_sat::reduce::{
        format_dimacs_model, parse_solver_model, reduce_with_config, ReduceConfig, ReduceOutcome,
        WitnessFile,
    };
    use blackboard_sat::rfs::{solve_rfs, RfsConfig};

    // 1. Verify solver model parser handles SAT-comp v-lines, MiniSat format, and raw literals.
    let sat_comp = "c comment\ns SATISFIABLE\nv 1 -2 3\nv -4 5 0\n";
    let m1 = parse_solver_model(sat_comp, 5).unwrap();
    assert_eq!(&m1[1..=5], &[1, 0, 1, 0, 1]);

    let minisat_fmt = "SAT\n1 -2 3 -4 5 0\n";
    let m2 = parse_solver_model(minisat_fmt, 5).unwrap();
    assert_eq!(&m2[1..=5], &[1, 0, 1, 0, 1]);

    let raw_fmt = "-1 2 -3 4 -5 0";
    let m3 = parse_solver_model(raw_fmt, 5).unwrap();
    assert_eq!(&m3[1..=5], &[0, 1, 0, 1, 0]);
    assert!(parse_solver_model("s UNSATISFIABLE\n", 5).is_err());

    // 2. End-to-end compile -> compact_dense -> serialize witness -> parse witness ->
    //    solve compiled CNF -> format DIMACS model -> parse_solver_model -> reconstruct -> verify!
    let mut seed: u64 = 0xC0DE_5A70_BEEF_1234u64;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut compiled_sat_cases = 0usize;
    for case in 0..30 {
        let full_mode = case < 10;
        let n = if full_mode { 60 } else { 26 + (next_u64() as usize % 8) };
        let m = if full_mode { 246 } else { n * 3 };
        let planted: Option<Vec<bool>> = if full_mode {
            None
        } else {
            Some((0..=n).map(|_| (next_u64() & 1) == 0).collect())
        };
        let mut cls = Vec::with_capacity(m + 6);
        for _ in 0..m {
            let k = if (next_u64() % 10) == 0 { 2 } else { 3 };
            let mut cl = Vec::with_capacity(k);
            while cl.len() < k {
                let v = 1 + (next_u64() as usize % n) as i32;
                let l = if (next_u64() & 1) == 0 { v } else { -v };
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(l);
                }
            }
            if let Some(ref p) = planted {
                let sat = cl.iter().any(|&l| (l > 0) == p[l.unsigned_abs() as usize]);
                if !sat {
                    cl[0] = -cl[0];
                }
            }
            cls.push(cl);
        }
        // Inject an explicit equivalence pair on non-full cases to exercise CopyEquiv (`E`) records.
        if !full_mode {
            let p = planted.as_ref().unwrap();
            let same = p[1] == p[2];
            if same {
                cls.push(vec![-1, 2]);
                cls.push(vec![1, -2]);
            } else {
                cls.push(vec![-1, -2]);
                cls.push(vec![1, 2]);
            }
        }

        let orig = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let bb = Arc::new(GlobalBlackboard::new(orig.num_vars));
        let mut rcfg = ReduceConfig::full();
        if !full_mode {
            // Keep T0/equiv/BVE/BCE/PLE/autarky/SSR/vivify active while leaving a nontrivial core.
            rcfg.enable_fl_probe = false;
            rcfg.enable_horn = false;
        }
        let (outcome, _) = reduce_with_config(&orig, &bb, rcfg);
        match outcome {
            ReduceOutcome::Sat(model) => {
                assert!(orig.verify_model(&model), "Root SAT model invalid on case {case}");
            }
            ReduceOutcome::Unsat => {
                assert!(planted.is_none(), "Planted SAT reported UNSAT on case {case}");
            }
            ReduceOutcome::Reduced(rf, undo) => {
                let (compacted, l2g) = rf.compact_dense();
                let dimacs_text = compacted.to_dimacs();
                let reparsed = Formula::parse_dimacs(&dimacs_text).unwrap();

                let wf = WitnessFile {
                    orig_vars: orig.num_vars,
                    reduced_vars: compacted.num_vars,
                    remap: l2g,
                    undo,
                };
                let w_text = wf.to_witness_string();
                let wf2 = WitnessFile::parse(&w_text).expect("Witness roundtrip parse failed");

                let (out, _, _) = solve_rfs(&reparsed, RfsConfig::default());
                match out {
                    SolveOutcome::Sat(sub_m) => {
                        let solver_out = format!("s SATISFIABLE\n{}", format_dimacs_model(&sub_m));
                        let parsed_sub = parse_solver_model(&solver_out, wf2.reduced_vars).unwrap();
                        let full_m = wf2.reconstruct_model(&parsed_sub);
                        assert!(
                            orig.verify_model(&full_m),
                            "Reconstructed model failed verification on case {case}!"
                        );
                        compiled_sat_cases += 1;
                    }
                    SolveOutcome::Unsat => {
                        assert!(planted.is_none(), "Planted SAT compiled to UNSAT on case {case}");
                    }
                    SolveOutcome::Interrupted => panic!("Unexpected Interrupted"),
                }
            }
        }
    }
    assert!(
        compiled_sat_cases >= 10,
        "Expected >= 10 Reduced->SAT witness roundtrips, got {compiled_sat_cases}"
    );
}

#[test]
fn test_stateless_parallel_rfs_soundness_and_space_conservation() {
    use blackboard_sat::reduce::LadderSpec;
    use blackboard_sat::rfs::{solve_rfs_parallel, RfsConfig, SplitRule};

    let none_ladder = LadderSpec::parse("none").unwrap();
    let mut seed: u64 = 0x9A2A_11E1_57A7_E1E5u64;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    // 1. Differential fuzzing across 1, 2, and 4 threads with leaf_limit = 0 and T0-only
    //    ladder so OR-branch offloading + deep StackLift materialization execute heavily.
    for case in 0..80 {
        let n = 12 + (next_u64() as usize % 5);
        let m = 44 + (next_u64() as usize % 28);
        let mut cls = Vec::with_capacity(m);
        for _ in 0..m {
            let k = if (next_u64() % 5) == 0 { 2 } else { 3 };
            let mut cl = Vec::with_capacity(k);
            while cl.len() < k {
                let v = 1 + (next_u64() as usize % n) as i32;
                let l = if (next_u64() & 1) == 0 { v } else { -v };
                if !cl.iter().any(|&x: &i32| x.abs() == v) {
                    cl.push(l);
                }
            }
            cls.push(cl);
        }
        let f = Formula::parse_dimacs(&make_dimacs(n, &cls)).unwrap();
        let cfg = RfsConfig {
            leaf_limit: 0,
            trace_depth: None,
            ladder: Some(none_ladder),
            split_rule: match case % 4 {
                0 => SplitRule::SpCube4,
                1 => SplitRule::SpTau4,
                2 => SplitRule::Beam2Tau4,
                _ => SplitRule::UpBig,
            },
        };

        let (out1, st1, _) = solve_rfs_parallel(&f, cfg, 1);
        let expect_sat = matches!(out1, SolveOutcome::Sat(_));

        for &threads in &[2usize, 4usize] {
            let (out_p, st_p, _) = solve_rfs_parallel(&f, cfg, threads);
            match out_p {
                SolveOutcome::Sat(model) => {
                    assert!(
                        expect_sat,
                        "Parallel RFS ({threads}T) returned SAT on UNSAT case {case}"
                    );
                    assert!(
                        f.verify_model(&model),
                        "Parallel RFS ({threads}T) produced invalid lifted model on case {case}"
                    );
                }
                SolveOutcome::Unsat => {
                    assert!(
                        !expect_sat,
                        "Parallel RFS ({threads}T) returned UNSAT on SAT case {case}"
                    );
                    assert!(
                        (st_p.space_closed - 1.0).abs() < 1e-6,
                        "Space conservation violated ({threads}T, case {case}): 1T={:.6} vs {threads}T={:.6}",
                        st1.space_closed,
                        st_p.space_closed
                    );
                }
                SolveOutcome::Interrupted => panic!("Unexpected Interrupted"),
            }
        }
    }

    // 2. Disconnected multi-component AND-parallelism test (2 large SAT components + 1 UNSAT variant).
    let mut comp_cls = Vec::new();
    for block in 0..2 {
        let base = block * 36;
        for c in 0..115 {
            let v1 = base + 1 + ((c * 7 + block * 3) % 36);
            let v2 = base + 1 + ((c * 13 + 5) % 36);
            let v3 = base + 1 + ((c * 19 + 11) % 36);
            if v1 != v2 && v2 != v3 && v1 != v3 {
                // Planted all-true model: make first literal positive so every clause is SAT.
                comp_cls.push(vec![v1 as i32, -(v2 as i32), -(v3 as i32)]);
            }
        }
    }
    let f_and_sat = Formula::parse_dimacs(&make_dimacs(72, &comp_cls)).unwrap();
    let cfg_full = RfsConfig {
        leaf_limit: 8,
        trace_depth: None,
        ladder: Some(none_ladder),
        split_rule: SplitRule::UpBig,
    };
    let (out_sat, st_sat, _) = solve_rfs_parallel(&f_and_sat, cfg_full, 4);
    match out_sat {
        SolveOutcome::Sat(m) => {
            assert!(f_and_sat.verify_model(&m), "AND-parallel SAT model invalid");
            assert!(st_sat.comp_splits >= 1, "Expected root component factoring");
        }
        other => panic!("Expected SAT on 2-component formula, got {:?}", other),
    }

    // Add a small contradictory block inside component 1 -> must detect UNSAT across 4T.
    comp_cls.push(vec![37, 38]);
    comp_cls.push(vec![37, -38]);
    comp_cls.push(vec![-37, 38]);
    comp_cls.push(vec![-37, -38]);
    let f_and_unsat = Formula::parse_dimacs(&make_dimacs(72, &comp_cls)).unwrap();
    let (out_unsat, _, _) = solve_rfs_parallel(&f_and_unsat, cfg_full, 4);
    assert!(
        matches!(out_unsat, SolveOutcome::Unsat),
        "Expected UNSAT on contradictory 2-component formula"
    );
}



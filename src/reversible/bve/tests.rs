use super::*;
use crate::{lit::Formula, reversible::BoardView};
use std::fmt::Write;

fn assert_rejected(b: &mut UBoard, x: usize, reason: BveRejection) {
    let before = b.clone();
    assert_eq!(b.bve_step_fwd(x), Err(reason));
    assert_eq!(*b, before);
}

#[test]
fn admission_is_atomic_at_all_four_limits() {
    use BveRejection::*;
    let f = Formula::parse_dimacs("p cnf 4 3\n1 2 0\n-1 3 0\n-1 4 0").unwrap();
    for (c, l, k, reason) in [
        (2, 4, 0, NoFrame),
        (1, 4, 1, ClauseBudget),
        (2, 3, 1, LiteralBudget),
    ] {
        assert_rejected(&mut UBoard::with_capacity(&f, c, l, k).unwrap(), 1, reason);
    }
    let mut b = UBoard::with_capacity(&f, 2, 4, 1).unwrap();
    assert_rejected(&mut b, 0, InvalidVariable);
    assert_rejected(&mut b, 5, InvalidVariable);
    b.bve_step_fwd(1).unwrap();
    assert_eq!((b.free_cl, b.free_lits, b.free_frames), (0, 0, 0));
    assert_rejected(&mut b, 2, NoFrame);
    let growing = Formula::parse_dimacs("p cnf 6 5\n1 2 0\n1 3 0\n-1 4 0\n-1 5 0\n-1 6 0").unwrap();
    assert_rejected(
        &mut UBoard::with_capacity(&growing, 6, 12, 1).unwrap(),
        1,
        ClauseGrowth,
    );
}

#[test]
fn tautologies_are_free_and_mixed_polarity_parents_hide_once() {
    // Nine raw pairs exceed the six hidden clauses. Every pair is tautological.
    let mut f =
        Formula::parse_dimacs(&format!("p cnf 2 6\n{}", "1 2 0\n-1 -2 0\n".repeat(3))).unwrap();
    // The parser normally drops this clause, so inject it in the raw slab.
    f.lit_slab.extend([lit_pos(1), lit_neg(lit_pos(1))]);
    f.clause_offs.push(f.lit_slab.len() as u32);
    let mut b = UBoard::with_capacity(&f, 0, 0, 1).unwrap();
    let initial = b.clone();
    b.bve_step_fwd(1).unwrap();
    assert_eq!(b.trail.len(), 7);
    assert_eq!(b.active_cnf().count(), 0);
    for y in [0, 1] {
        let mut model = [0, y, y];
        b.lift_model(&mut model).unwrap();
        assert!(f.verify_model(&model));
    }
    assert!(b.bve_step_bwd());
    assert_eq!(b, initial);
}

#[test]
fn hidden_derivations_hold_their_budget_and_witnesses() {
    // Eliminating 1 produces (2, 2). Eliminating 2 then needs another
    // header, even though the first derived clause will become hidden.
    let f = Formula::parse_dimacs("p cnf 3 3\n1 2 0\n-1 2 0\n-2 3 0").unwrap();
    let mut small = UBoard::with_capacity(&f, 1, 3, 2).unwrap();
    small.bve_step_fwd(1).unwrap();
    assert_rejected(&mut small, 2, BveRejection::ClauseBudget);
    let mut b = UBoard::with_capacity(&f, 2, 3, 2).unwrap();
    let initial = b.clone();
    b.bve_step_fwd(1).unwrap();
    b.bve_step_fwd(2).unwrap();
    assert_eq!(b.der.len() - b.der_sparse.active, 1);
    assert_eq!(b.active_cnf().collect::<Vec<_>>(), vec![&[lit_pos(3)][..]]);
    let mut model = [0; 4];
    assert!(b.solve_into(&mut model).unwrap());
    b.lift_model(&mut model).unwrap();
    assert_eq!(model, [0, 0, 1, 1]);
    assert!(f.verify_model(&model));
    let after = b.clone();
    assert!(!b.bve_steps_bwd(3));
    assert_eq!(b, after);
    assert!(b.bve_steps_bwd(2));
    assert_eq!(b, initial);
    assert!(!b.bve_step_bwd());
}

#[test]
fn conflicting_units_produce_an_empty_resolvent() {
    let f = Formula::parse_dimacs("p cnf 1 2\n1 0\n-1 0").unwrap();
    let mut b = UBoard::with_capacity(&f, 1, 0, 1).unwrap();
    let before = b.clone();
    b.bve_step_fwd(1).unwrap();
    assert_eq!(b.active_cnf().next(), Some(&[][..]));
    assert!(!b.solve_into(&mut [0; 2]).unwrap());
    assert!(b.bve_step_bwd());
    assert_eq!(b, before);
}

fn assignment(n: usize, bits: usize) -> Vec<u8> {
    let mut model = vec![0; n + 1];
    for (i, v) in model[1..].iter_mut().enumerate() {
        *v = ((bits >> i) & 1) as u8;
    }
    model
}

// Enumerate every model of each small residual, including arbitrary values
// for eliminated variables. The search engine supplies only one such model.
fn check_models(f: &Formula, b: &mut UBoard, expected: bool) {
    let mut answer = vec![0; f.num_vars + 1];
    let before = b.clone();
    let sat = b.solve_into(&mut answer).unwrap();
    assert_eq!(*b, before);
    assert_eq!(sat, expected);
    if sat {
        b.lift_model(&mut answer).unwrap();
        assert!(f.verify_model(&answer));
    }
    let mut any = false;
    for bits in 0..1 << f.num_vars {
        let mut model = assignment(f.num_vars, bits);
        if b.active_cnf()
            .all(|c| c.iter().any(|&l| (model[lit_var(l)] != 0) != lit_is_neg(l)))
        {
            any = true;
            b.lift_model(&mut model).unwrap();
            assert!(f.verify_model(&model));
        }
    }
    assert_eq!(any, expected);
}

#[test]
fn generated_prefixes_preserve_models_and_all_four_totals() {
    let mut seed = 0x51d8_f903_7ac2_469b_u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize
    };
    let mut verdicts = [0; 2];
    let mut steps = 0;
    let mut multi = 0;
    for case in 0..256 {
        let n = 3 + case % 4;
        let m = 1 + next() % (4 * n);
        let mut text = format!("p cnf {n} {m}\n");
        for _ in 0..m {
            for _ in 0..1 + next() % 4 {
                let v = 1 + next() % n;
                let sign = if next() % 2 == 0 { "" } else { "-" };
                write!(text, "{sign}{v} ").unwrap();
            }
            text.push_str("0\n");
        }
        let f = Formula::parse_dimacs(&text).unwrap();
        let sat = (0..1 << n).any(|bits| f.verify_model(&assignment(n, bits)));
        verdicts[usize::from(sat)] += 1;
        let mut order: Vec<_> = (1..=n).collect();
        for i in 1..n {
            order.swap(i, next() % (i + 1));
        }
        let mut b = UBoard::with_capacity(&f, m, 4 * m, n).unwrap();
        let initial = b.clone();
        let mass = initial.mass();
        let mut states = vec![initial.clone()];
        for &x in &order {
            if b.bve_step_fwd(x).is_err() {
                assert_eq!(&b, states.last().unwrap());
                continue;
            }
            steps += 1;
            assert!(b.active_cnf().count() <= states.last().unwrap().active_cnf().count());
            assert_eq!(b.mass(), mass);
            check_models(&f, &mut b, sat);
            states.push(b.clone());
        }
        let depth = states.len() - 1;
        multi += usize::from(depth >= 2);
        let k = next() % (depth + 1);
        assert!(b.bve_steps_bwd(k));
        assert_eq!(b, states[depth - k]);
        assert_eq!(b.mass(), mass);
        for target in states[..depth - k].iter().rev() {
            assert!(b.bve_step_bwd());
            assert_eq!(b.mass(), mass);
            assert_eq!(&b, target);
        }
        assert_eq!(b, initial);
    }
    assert!(!verdicts.contains(&0) && multi > 0);
    println!(
        "{} UNSAT, {} SAT, {steps} accepted steps, {multi} multi-step traces",
        verdicts[0], verdicts[1]
    );
}

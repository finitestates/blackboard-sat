//! Independent raw counts, projection and execution contracts.
use blackboard_sat::{
    lit::{lit_from_dimacs, Formula, MeteredFormula},
    pilot_ops::{check_clause_rup, RupStatus},
    work::{CostModel, Work},
};

#[test]
fn projected_cost_survives_every_chunk_boundary() {
    let pieces = [1, 7, 33, 23, 40, 40, 63, 64, 65].map(|bytes_copied| Work {
        bytes_copied,
        word_ops: 2,
        ..Work::default()
    });
    for model in [
        CostModel::Uniform,
        CostModel::MemCost,
        CostModel::BusTraffic,
    ] {
        let mut total = Work::default();
        for w in pieces {
            total += w
        }
        for i in 0..=pieces.len() {
            let mut carry = 0;
            let a: u64 = pieces[..i]
                .iter()
                .map(|w| w.stream_cost(model, &mut carry))
                .sum();
            let mut restored = carry;
            let b: u64 = pieces[i..]
                .iter()
                .map(|w| w.stream_cost(model, &mut restored))
                .sum();
            assert_eq!(a + b, total.cost(model));
        }
    }
}

#[test]
fn verification_and_iterator_only_charge_consumed_prefixes() {
    for n in [1, 1000] {
        let f = Formula::parse_dimacs(&format!("p cnf 3 {n}\n{}", "1 2 3 0\n".repeat(n))).unwrap();
        let mut w = Work::default();
        assert!(!MeteredFormula::new(&f, &mut w).verify(&[0; 4]));
        assert_eq!((w.clause_visits, w.literal_reads), (1, 3));
        let mut w = Work::default();
        assert!(MeteredFormula::new(&f, &mut w).verify(&[1; 4]));
        assert_eq!((w.clause_visits, w.literal_reads), (n as u64, n as u64));
        let mut w = Work::default();
        assert_eq!(
            MeteredFormula::new(&f, &mut w)
                .clause(0)
                .iter()
                .take(2)
                .count(),
            2
        );
        assert_eq!((w.clause_visits, w.literal_reads), (1, 2));
    }
}

#[test]
fn rup_charges_watch_visits_and_tautology_validation() {
    let f = Formula::parse_dimacs("p cnf 5 5\n1 0\n-1 2 0\n-2 3 0\n-3 4 0\n-4 5 0\n").unwrap();
    let r = check_clause_rup(&f, &[lit_from_dimacs(5)]);
    assert_eq!(r.status, RupStatus::Rup);
    assert!(r.work.watch_visits > 0);
    let taut = check_clause_rup(&f, &[lit_from_dimacs(1), lit_from_dimacs(-1)]);
    assert_eq!(taut.work.literal_reads, 2);
    assert!(taut.cost > 0);
}

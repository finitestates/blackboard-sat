use super::UBoard;
use crate::lit::{Formula, Lit};

/// Borrowed clauses, including units and the empty clause on load failure.
/// Indexed access preserves Pilot's existing numbering: Formula stores
/// units separately, while UBoard includes them in its active prefix.
pub trait BoardView {
    fn num_vars(&self) -> usize;
    fn separate_units(&self) -> &[Lit] {
        &[]
    }
    fn indexed_count(&self) -> usize;
    fn indexed_clause(&self, i: usize) -> &[Lit];
    fn active_cnf(&self) -> impl Iterator<Item = &[Lit]> + Clone
    where
        Self: Sized;
    fn input_formula(&self) -> Option<&Formula> {
        None
    }
    fn active_clause_count(&self) -> usize;
    fn active_lit_count(&self) -> usize {
        (0..self.indexed_count())
            .map(|i| self.indexed_clause(i).len())
            .sum::<usize>()
            + self.separate_units().len()
    }
    fn lit_occ_count(&self, lit: Lit) -> usize;
}

impl BoardView for Formula {
    fn input_formula(&self) -> Option<&Formula> {
        Some(self)
    }
    fn lit_occ_count(&self, lit: Lit) -> usize {
        self.active_cnf().flatten().filter(|&&l| l == lit).count()
    }
    fn separate_units(&self) -> &[Lit] {
        &self.unit_lits
    }
    fn num_vars(&self) -> usize {
        self.num_vars
    }
    fn indexed_count(&self) -> usize {
        self.num_clauses()
    }
    fn indexed_clause(&self, i: usize) -> &[Lit] {
        self.clause(i)
    }
    fn active_clause_count(&self) -> usize {
        self.num_clauses() + self.unit_lits.len() + usize::from(self.unsat_on_load)
    }
    fn active_lit_count(&self) -> usize {
        self.input_lits()
    }
    fn active_cnf(&self) -> impl Iterator<Item = &[Lit]> + Clone {
        self.unsat_on_load
            .then_some(&[][..])
            .into_iter()
            .chain(self.unit_lits.iter().map(std::slice::from_ref))
            .chain((0..self.num_clauses()).map(|id| self.clause(id)))
    }
}

impl UBoard {
    pub(super) fn headers(&self) -> impl Iterator<Item = super::board::ClauseSlice> + Clone + '_ {
        self.sparse.ids[..self.sparse.active]
            .iter()
            .map(|&id| self.clauses[id])
            .chain(
                self.der_sparse.ids[..self.der_sparse.active]
                    .iter()
                    .map(|&id| self.der[id]),
            )
    }
}

impl BoardView for UBoard {
    fn num_vars(&self) -> usize {
        self.var_top as usize
    }
    fn indexed_count(&self) -> usize {
        self.active_clause_count()
    }
    fn indexed_clause(&self, i: usize) -> &[Lit] {
        if i < self.sparse.active {
            self.clauses[self.sparse.ids[i]]
        } else {
            self.der[self.der_sparse.ids[i - self.sparse.active]]
        }
        .read(&self.lits)
    }
    fn active_clause_count(&self) -> usize {
        self.sparse.active + self.der_sparse.active
    }
    fn active_cnf(&self) -> impl Iterator<Item = &[Lit]> + Clone {
        self.headers().map(|c| c.read(&self.lits))
    }
    fn lit_occ_count(&self, lit: Lit) -> usize {
        let v = crate::lit::lit_var(lit);
        if !(1..=self.num_vars()).contains(&v) || self.assign[v - 1].is_some() {
            return 0;
        }
        let orig = self.occ.entries[self.occ.range(lit)]
            .iter()
            .filter(|&&id| self.sparse.contains(id))
            .count();
        orig + self
            .derived_occ(lit)
            .filter(|&id| self.der_sparse.contains(id))
            .count()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        lit::{lit_neg, lit_pos, MeteredFormula},
        work::Work,
    };
    fn check(b: &UBoard, f: &Formula) {
        assert_eq!(b.num_vars(), f.num_vars());
        assert_eq!(b.active_clause_count(), f.active_clause_count());
        assert_eq!(b.active_lit_count(), f.active_lit_count());
        assert_eq!(
            b.active_cnf().map(<[Lit]>::len).min(),
            f.active_cnf().map(<[Lit]>::len).min()
        );
        for i in 1..=f.num_vars {
            for l in [lit_pos(i), lit_neg(lit_pos(i))] {
                assert_eq!(b.lit_occ_count(l), f.lit_occ_count(l));
            }
        }
        let mut work = Work::ZERO;
        let mut view = MeteredFormula::new(b, &mut work);
        for (i, c) in b.active_cnf().enumerate() {
            assert_eq!(view.clause_len(i), c.len());
            assert!(view.scan_clause(i).iter().eq(c.iter().copied()));
        }
        assert_eq!(
            work.ticks,
            (2 * b.active_clause_count() + b.active_lit_count()) as u64
        );
    }

    #[test]
    fn view_tracks_sparse_swaps_derived_units_and_nested_rollback() {
        let f = Formula::parse_dimacs("p cnf 4 3\n1 2 0\n-1 3 0\n-2 4 0").unwrap();
        let mut b = UBoard::with_capacity(&f, 1, 2, 1).unwrap();
        check(&b, &f);
        b.mark(None);
        assert!(b.assume(lit_pos(1), &mut Default::default()));
        check(
            &b,
            &Formula::parse_dimacs("p cnf 4 2\n3 0\n-2 4 0").unwrap(),
        );
        b.unwind_to_mark();
        check(&b, &f);
        b.bve_step_fwd(1).unwrap();
        let residual = Formula::parse_dimacs("p cnf 4 2\n2 3 0\n-2 4 0").unwrap();
        check(&b, &residual);
        let prefix = b.clone();
        b.mark(None);
        assert!(b.assume(lit_neg(lit_pos(2)), &mut Default::default()));
        check(&b, &Formula::parse_dimacs("p cnf 4 1\n3 0").unwrap());
        b.unwind_to_mark();
        check(&b, &residual);
        assert!(b.solve_into(&mut [0; 5]).unwrap());
        assert_eq!(b, prefix);
        assert!(b.bve_step_bwd());
        check(&b, &f);
    }
}

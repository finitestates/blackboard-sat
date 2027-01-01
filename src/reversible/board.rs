use crate::lit::{lit_var, Formula, Lit};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ClauseSlice {
    pub lits: Vec<Lit>,
    pub active: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub(super) enum UndoOp {
    // Reset both payload words too, so an unwound entry retains no data.
    Vacant(usize, usize),
    Shorten(usize, usize),
    Hide(usize),
    Assign(usize),
    // The literal to try on failure, or None for a final branch or root.
    Mark(Option<Lit>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Board {
    pub(super) clauses: Vec<ClauseSlice>,
    pub(super) active_clauses: usize,
    pub(super) assign: Vec<Option<bool>>,
    pub(super) free_marks: usize,
    pub(super) trail: Vec<UndoOp>,
    pub(super) top: usize,
}

impl Board {
    pub fn new(formula: &Formula) -> Result<Self, String> {
        let n = formula.num_vars;
        // Repository literals are one-based. Assignment slots are zero-based.
        if n > i32::MAX as usize
            || formula
                .lit_slab
                .iter()
                .chain(&formula.unit_lits)
                .any(|&l| !(1..=n).contains(&lit_var(l)))
        {
            return Err("Invalid variable in reversible board".into());
        }
        let empty = formula.unsat_on_load.then_some(&[][..]);
        let units = formula.unit_lits.iter().map(std::slice::from_ref);
        let rest = (0..formula.num_clauses()).map(|cid| formula.clause(cid));
        Self::from_validated(n, empty.into_iter().chain(units).chain(rest))
    }

    // Both the DIMACS input and BVE residual use the same fixed search layout.
    pub(super) fn from_validated<'a>(
        n: usize,
        input: impl Iterator<Item = &'a [Lit]>,
    ) -> Result<Self, String> {
        let clauses: Vec<_> = input
            .map(|lits| ClauseSlice {
                lits: lits.to_vec(),
                active: lits.len(),
            })
            .collect();
        let m = clauses.len();
        let literals: usize = clauses.iter().map(|c| c.active).sum();
        // Each clause and literal crosses its boundary at most once per
        // live path. At most n assignments and n + 1 marks coexist.
        let bound = m + literals + 2 * n + 1;
        let mut trail = Vec::new();
        trail
            .try_reserve_exact(bound)
            .map_err(|_| "Cannot allocate reversible trail")?;
        trail.resize(bound, UndoOp::Vacant(0, 0));
        Ok(Self {
            clauses,
            active_clauses: m,
            assign: vec![None; n],
            free_marks: n + 1,
            trail,
            top: 0,
        })
    }

    pub(super) fn record(&mut self, op: UndoOp) {
        debug_assert_eq!(self.trail[self.top], UndoOp::Vacant(0, 0));
        self.trail[self.top] = op;
        self.top += 1;
    }

    pub(super) fn shorten(&mut self, cid: usize, index: usize) {
        self.record(UndoOp::Shorten(cid, index));
        let c = &mut self.clauses[cid];
        c.active -= 1;
        c.lits.swap(index, c.active);
    }

    pub(super) fn hide_clause(&mut self, cid: usize) {
        self.record(UndoOp::Hide(cid));
        self.active_clauses -= 1;
        self.clauses.swap(cid, self.active_clauses);
    }

    pub(super) fn step_bwd(&mut self) -> UndoOp {
        self.top -= 1;
        let op = std::mem::replace(&mut self.trail[self.top], UndoOp::Vacant(0, 0));
        match op {
            UndoOp::Shorten(cid, index) => {
                let c = &mut self.clauses[cid];
                c.lits.swap(index, c.active);
                c.active += 1;
            }
            UndoOp::Hide(cid) => {
                self.clauses.swap(cid, self.active_clauses);
                self.active_clauses += 1;
            }
            UndoOp::Assign(v) => self.assign[v] = None,
            UndoOp::Mark(_) => self.free_marks += 1,
            UndoOp::Vacant(..) => unreachable!("missing undo entry"),
        }
        op
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Compare addresses and capacities separately from the complete value
    // snapshot. Equality alone would also accept a newly allocated copy.
    fn buffers(board: &Board) -> Vec<(usize, usize)> {
        fn buffer<T>(v: &Vec<T>) -> (usize, usize) {
            (v.as_ptr() as usize, v.capacity())
        }
        let mut out = vec![
            buffer(&board.clauses),
            buffer(&board.assign),
            buffer(&board.trail),
        ];
        out.extend(board.clauses.iter().map(|c| buffer(&c.lits)));
        out
    }

    #[test]
    fn swaps_and_both_verdicts_restore_every_buffer() {
        for (text, expected) in [
            ("p cnf 0 0", true),
            ("p cnf 0 1\n0", false),
            ("p cnf 1 2\n1 0\n-1 0", false),
            ("p cnf 3 3\n1 2 0\n-1 3 0\n-1 -3 0", true),
            ("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0", false),
        ] {
            let f = Formula::parse_dimacs(text).unwrap();
            let mut b = Board::new(&f).unwrap();
            let initial = b.clone();
            let storage = buffers(&b);
            assert!(b.solve_into(&mut []).is_err());
            if b.active_clauses > 1 {
                b.shorten(0, 0);
                b.hide_clause(0);
                b.step_bwd();
                b.step_bwd();
                assert_eq!(b, initial);
            }
            for _ in 0..2 {
                let mut model = vec![9; f.num_vars + 1];
                assert_eq!(b.solve_into(&mut model), Ok(expected));
                if expected {
                    assert!(f.verify_model(&model));
                } else {
                    assert!(model.iter().all(|&v| v == 9));
                }
                assert_eq!(b, initial);
                assert_eq!(buffers(&b), storage);
            }
        }
    }

    #[test]
    fn malformed_variables_are_rejected_before_search() {
        let mut f = Formula::parse_dimacs("p cnf 2 1\n1 2 0").unwrap();
        f.num_vars = 1;
        assert!(Board::new(&f).is_err());
        f.num_vars = 2;
        f.unit_lits.push(0);
        assert!(Board::new(&f).is_err());
    }
}

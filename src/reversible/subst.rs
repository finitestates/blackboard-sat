//! Signed substitution and conservative extension gates (ReversibleSubstExt.v).
use super::{
    bve::{hidden_id, LiftFrame},
    UBoard,
};
use crate::lit::{lit_neg, lit_pos, lit_var, Lit};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CapacityErr;

#[derive(Debug, PartialEq, Eq)]
pub struct SubstResult {
    pub added: usize,
    pub conflict: bool,
}

// Reuse the same traversal for admission and publication. No scratch space
// proportional to the widest parent is required.
fn rewrite(c: &[Lit], x: usize, rep: Lit, mut emit: impl FnMut(Lit)) -> Option<usize> {
    let replace = |l| if lit_var(l) == x { rep ^ (l & 1) } else { l };
    let mut size = 0;
    for (i, &lit) in c.iter().enumerate() {
        let l = replace(lit);
        let mut prev = c[..i].iter().copied().map(replace);
        if prev.clone().any(|p| p == lit_neg(l)) {
            return None;
        }
        if !prev.any(|p| p == l) {
            emit(l);
            size += 1;
        }
    }
    Some(size)
}

impl UBoard {
    /// Restrict x to the given signed DIMACS literal. Equisatisfiability
    /// requires an equivalence proof or exploring the opposite branch too.
    pub fn subst_step_fwd(&mut self, var: u32, rep_lit: i32) -> Result<SubstResult, CapacityErr> {
        let x = var as usize;
        let y = rep_lit.unsigned_abs() as usize;
        if self.free_frames == 0
            || x == y
            || !self.available(x)
            || !self.available(y)
            || self.assign[x - 1].is_some()
            || self.assign[y - 1].is_some()
        {
            return Err(CapacityErr);
        }
        let rep = crate::lit::lit_from_dimacs(rep_lit);
        let mut added = 0;
        let mut cost = 0;
        for c in self.parents(x) {
            if let Some(size) = rewrite(c, x, rep, |_| {}) {
                added += 1;
                cost += size;
                if added > self.free_cl || cost > self.free_lits {
                    return Err(CapacityErr);
                }
            }
        }
        let trail_start = self.trail.len();
        let (orig, der) = self.hide_parents(x);
        let split = self.lits.len() - self.free_lits;
        let (old, new) = self.lits.split_at_mut(split);
        let originals = self.sparse.ids[orig]
            .iter()
            .map(|&id| self.clauses[id].read(old));
        let derived = self.trail[der]
            .iter()
            .map(|op| self.der[hidden_id(op)].read(old));
        let mut written = 0;
        for c in originals.chain(derived) {
            // Never write even a prefix of a tautology past the admitted bound.
            if rewrite(c, x, rep, |_| {}).is_some() {
                let len = rewrite(c, x, rep, |l| {
                    new[written] = l;
                    written += 1;
                })
                .unwrap();
                self.pending.push(len as u32);
            }
        }
        debug_assert_eq!(written, cost);
        for i in 0..added {
            self.add_der(self.pending[i]);
        }
        self.pending.clear();
        self.lift_trail.push(LiftFrame::Subst {
            var: x,
            rep,
            trail_start,
            top: self.var_top,
        });
        self.free_frames -= 1;
        let conflict = !self.propagate(None, &mut Default::default());
        Ok(SubstResult { added, conflict })
    }

    pub(super) fn restore_top(&mut self, top: u32) {
        debug_assert!(self.assign[top as usize..self.var_top as usize]
            .iter()
            .all(Option::is_none));
        debug_assert!(self.heads[2 * top as usize..2 * self.var_top as usize]
            .iter()
            .all(|&h| h == u32::MAX));
        self.var_top = top;
    }

    pub fn ext_def_and(&mut self, a: i32, b: i32) -> Result<u32, CapacityErr> {
        self.extend_gate(a, b, false)
    }
    pub fn ext_def_xor(&mut self, a: i32, b: i32) -> Result<u32, CapacityErr> {
        self.extend_gate(a, b, true)
    }
    fn extend_gate(&mut self, a: i32, b: i32, xor: bool) -> Result<u32, CapacityErr> {
        let (c, l) = if xor { (4, 12) } else { (3, 7) };
        if self.var_top == self.max_vars
            || self.free_cl < c
            || self.free_lits < l
            || ![a, b]
                .iter()
                .all(|v| self.available(v.unsigned_abs() as usize))
        {
            return Err(CapacityErr);
        }
        let start = self.trail.len();
        self.var_top += 1;
        let x = lit_pos(self.var_top as usize);
        let [a, b] = [a, b].map(crate::lit::lit_from_dimacs);
        let [nx, na, nb] = [x, a, b].map(lit_neg);
        if xor {
            for row in [[nx, a, b], [nx, na, nb], [x, na, b], [x, a, nb]] {
                self.gate_clause(&row);
            }
        } else {
            self.gate_clause(&[nx, a]);
            self.gate_clause(&[nx, b]);
            self.gate_clause(&[x, na, nb]);
        }
        if !self.propagate(None, &mut Default::default()) {
            while self.trail.len() > start {
                self.step_bwd();
            }
            self.restore_top(self.var_top - 1);
            return Err(CapacityErr);
        }
        Ok(self.var_top)
    }

    fn gate_clause(&mut self, row: &[Lit]) {
        let mut buf = [0; 3];
        let mut len = 0;
        for &l in row {
            match self.assigned(l) {
                Some(true) => return,
                Some(false) => continue,
                None => {}
            }
            if buf[..len].contains(&lit_neg(l)) {
                return;
            }
            if !buf[..len].contains(&l) {
                buf[len] = l;
                len += 1;
            }
        }
        let start = self.lits.len() - self.free_lits;
        self.lits[start..start + len].copy_from_slice(&buf[..len]);
        self.add_der(len as u32);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lit::Formula;
    #[test]
    fn capacity_and_invalid_pivots_are_atomic() {
        let f = Formula::parse_dimacs("p cnf 3 2\n1 2 0\n-1 2 0").unwrap();
        for (c, l, k) in [(1, 4, 1), (2, 3, 1), (2, 4, 0)] {
            let mut b = UBoard::with_capacity(&f, c, l, k).unwrap();
            let root = b.clone();
            assert_eq!(b.subst_step_fwd(1, -3), Err(CapacityErr));
            assert_eq!(b, root);
        }
        let mut b = UBoard::with_limits(&f, 4, 12, 3, 10, 1).unwrap();
        let root = b.clone();
        let mark = b.enter_scope().unwrap();
        b.ext_def_xor(1, 2).unwrap();
        let before = b.clone();
        assert!(b.ext_def_and(1, 2).is_err());
        for v in [0, 1, -1, i32::MIN, 5, 3] {
            assert!(b.subst_step_fwd(1, v).is_err());
            assert_eq!(b, before);
        }
        b.leave_scope(mark);
        assert_eq!(b, root);
    }

    #[test]
    fn mixed_lifts_and_nested_watermarks() {
        let f = Formula::parse_dimacs("p cnf 4 3\n1 2 0\n-1 3 0\n-3 4 0").unwrap();
        let mut b = UBoard::new(&f).unwrap();
        let root = b.clone();
        let mark = b.enter_scope().unwrap();
        assert_eq!(b.ext_def_and(2, 4), Ok(5));
        let outer = b.clone();
        let nested = b.enter_scope().unwrap();
        assert_eq!(b.ext_def_xor(3, 5), Ok(6));
        b.bve_step_fwd(1).unwrap();
        assert!(!b.subst_step_fwd(3, 5).unwrap().conflict);
        assert!(b.subst_step_fwd(3, 2).is_err());
        assert!(!b.bve_step_bwd());
        let mut m = [0; 5];
        assert!(b.solve_into(&mut m).unwrap());
        assert!(f.verify_model(&m));
        b.leave_scope(nested);
        assert_eq!(b, outer);
        b.leave_scope(mark);
        assert_eq!(b, root);
    }
}

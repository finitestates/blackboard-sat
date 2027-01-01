//! Reversible bounded variable elimination (spec/reversible/ReversibleBVE.v).
//! The original board trails swaps. Derived clauses are ranges into one
//! append-only literal arena. Hiding a range does not release its storage.
use super::{board::UndoOp, UBoard};
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Lit};
use std::ops::Range;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BveRejection {
    InvalidVariable,
    NoFrame,
    ClauseGrowth,
    ClauseBudget,
    LiteralBudget,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Frame {
    var: usize,
    originals: Range<usize>,
    hidden: Range<usize>,
    trail_start: usize,
}

fn hidden_id(op: &UndoOp) -> usize {
    let UndoOp::DerHide(id, _) = op else {
        unreachable!("expected derived parent")
    };
    *id as usize
}

// Both passes use exactly the same filter. A clause containing both signs
// of x is hidden once but contributes neither a constraint nor a witness.
fn pairs<'a>(
    clauses: impl Iterator<Item = &'a [Lit]> + Clone + 'a,
    x: usize,
) -> impl Iterator<Item = (&'a [Lit], &'a [Lit])> {
    let p = lit_pos(x);
    let n = lit_neg(p);
    let negatives = clauses
        .clone()
        .filter(move |c| c.contains(&n) && !c.contains(&p));
    // Do not rescan the CNF per occurrence for a pure positive variable.
    let has_negative = negatives.clone().next().is_some();
    clauses
        .filter(move |c| has_negative && c.contains(&p) && !c.contains(&n))
        .flat_map(move |pos| {
            negatives.clone().filter_map(move |neg| {
                // Canonical input and previous resolvents are non-tautological.
                // Only complements across parents can make a new tautology.
                let taut = pos.iter().any(|&l| l != p && neg.contains(&lit_neg(l)));
                (!taut).then_some((pos, neg))
            })
        })
}

fn lift_bve<'a>(x: usize, parents: impl Iterator<Item = &'a [Lit]>, model: &mut [u8]) {
    let p = lit_pos(x);
    let n = lit_neg(p);
    let mut positive = parents.filter(|c| c.contains(&p) && !c.contains(&n));
    // Set x exactly when a positive parent has no other true literal.
    model[x] = u8::from(positive.any(|c| {
        !c.iter()
            .any(|&l| l != p && (model[lit_var(l)] != 0) != lit_is_neg(l))
    }));
}

impl UBoard {
    #[cfg(test)]
    pub(super) fn remaining(&self) -> (usize, usize, usize) {
        (self.free_cl, self.free_lits, self.free_frames)
    }

    /// Lift a satisfying assignment of the current residual, newest frame first.
    pub fn lift_model(&self, model: &mut [u8]) -> Result<(), String> {
        if model.len() != self.assign.len() + 1 {
            return Err("Incorrect BVE model buffer length".into());
        }
        for f in self.bve_trail.iter().rev() {
            let orig = self.sparse.ids[f.originals.clone()]
                .iter()
                .map(|&id| self.clauses[id].read(&self.lits));
            let der = self.trail[f.hidden.clone()]
                .iter()
                .map(|op| self.der[hidden_id(op)].read(&self.lits));
            lift_bve(f.var, orig.chain(der), model);
        }
        Ok(())
    }

    // CSR buckets are ordered by permanent ID. Count a parent once
    // even for a raw input with repeated literals or both pivot signs.
    fn parents(&self, x: usize) -> impl Iterator<Item = &[Lit]> + Clone {
        let pos = lit_pos(x);
        let originals = [pos, lit_neg(pos)].into_iter().flat_map(move |l| {
            let ids = &self.occ.entries[self.occ.range(l)];
            ids.iter().enumerate().filter_map(move |(i, &id)| {
                if !self.sparse.contains(id) || (i > 0 && ids[i - 1] == id) {
                    return None;
                }
                let c = self.clauses[id].read(&self.lits);
                (l == pos || !c.contains(&pos)).then_some(c)
            })
        });
        let derived = [pos, lit_neg(pos)].into_iter().flat_map(move |l| {
            let mut last = None;
            self.derived_occ(l).filter_map(move |id| {
                if last.replace(id) == Some(id) || !self.der_sparse.contains(id) {
                    return None;
                }
                let c = self.der[id].read(&self.lits);
                (l == pos || !c.contains(&pos)).then_some(c)
            })
        });
        originals.chain(derived)
    }

    /// A reversible preprocessing session with caller-specified storage limits.
    /// Search directly on the reduced board. Lift the model
    /// before rolling back the corresponding elimination frames.
    ///
    /// ```
    /// use blackboard_sat::{lit::Formula, reversible::UBoard};
    /// let input = Formula::parse_dimacs("p cnf 3 3\n1 2 0\n-1 2 0\n-2 3 0").unwrap();
    /// let mut bve = UBoard::with_capacity(&input, 2, 3, 2).unwrap();
    /// bve.bve_step_fwd(1).unwrap();
    /// bve.bve_step_fwd(2).unwrap();
    /// let mut model = vec![0; input.num_vars + 1];
    /// assert!(bve.solve_into(&mut model).unwrap());
    /// bve.lift_model(&mut model).unwrap();
    /// assert!(input.verify_model(&model));
    /// assert!(bve.bve_steps_bwd(2));
    /// ```
    /// A rejection leaves the board and all four budgets unchanged.
    pub fn bve_step_fwd(&mut self, x: usize) -> Result<(), BveRejection> {
        use BveRejection::*;
        if x == 0 || x > self.assign.len() {
            return Err(InvalidVariable);
        }
        if self.free_frames == 0 {
            return Err(NoFrame);
        }
        let hidden = self.parents(x).count();
        let mut added = 0;
        let mut cost = 0;
        for (a, b) in pairs(self.parents(x), x) {
            if added == hidden {
                return Err(ClauseGrowth);
            }
            if added == self.free_cl {
                return Err(ClauseBudget);
            }
            added += 1;
            // Preserve repeated non-pivot literals, as in Coq's concatenation.
            let size = a.iter().chain(b).filter(|&&l| lit_var(l) != x).count();
            if size > self.free_lits - cost {
                return Err(LiteralBudget);
            }
            cost += size;
        }

        let trail_start = self.trail.len();
        let orig_end = self.sparse.active;
        let pos = lit_pos(x);
        for l in [pos, lit_neg(pos)] {
            for i in self.occ.range(l) {
                let id = self.occ.entries[i];
                if self.sparse.contains(id) {
                    self.hide_orig(id);
                }
            }
        }
        let originals = self.sparse.active..orig_end;
        let start = self.trail.len();
        self.hide_derived_occ(pos);
        self.hide_derived_occ(lit_neg(pos));
        let hidden = start..self.trail.len();
        // All costs have been admitted. Read only the hidden parents and
        // write into disjoint free space. The idle unit stack holds lengths
        // until we can publish the new headers without borrowing parents.
        debug_assert!(self.pending.is_empty());
        let split = self.lits.len() - self.free_lits;
        let (old, new) = self.lits.split_at_mut(split);
        let orig = self.sparse.ids[originals.clone()]
            .iter()
            .map(|&id| self.clauses[id].read(old));
        let der = self.trail[hidden.clone()]
            .iter()
            .map(|op| self.der[hidden_id(op)].read(old));
        let mut written = 0;
        for (a, b) in pairs(orig.chain(der), x) {
            let first = written;
            for &l in a.iter().chain(b) {
                if lit_var(l) != x {
                    new[written] = l;
                    written += 1;
                }
            }
            self.pending.push((written - first) as u32);
        }
        debug_assert_eq!(written, cost);
        debug_assert_eq!(self.pending.len(), added);
        for i in 0..added {
            self.add_der(self.pending[i]);
        }
        self.pending.clear();
        self.bve_trail.push(Frame {
            var: x,
            originals,
            hidden,
            trail_start,
        });
        self.free_frames -= 1;
        Ok(())
    }

    pub fn bve_step_bwd(&mut self) -> bool {
        let Some(f) = self.bve_trail.pop() else {
            return false;
        };
        while self.trail.len() > f.trail_start {
            self.step_bwd();
        }
        self.free_frames += 1;
        true
    }

    /// Undo exactly k steps, or do nothing if the requested prefix is too long.
    pub fn bve_steps_bwd(&mut self, k: usize) -> bool {
        if k > self.bve_trail.len() {
            return false;
        }
        for _ in 0..k {
            self.bve_step_bwd();
        }
        true
    }
}

#[cfg(test)]
mod tests;

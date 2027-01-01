//! Reversible bounded variable elimination (spec/reversible/ReversibleBVE.v).
//! The original board trails swaps. Derived clauses are ranges into one
//! append-only literal arena. Hiding a range does not release its storage.
use super::Board;
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit};
use std::ops::Range;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BveRejection {
    InvalidVariable,
    NoFrame,
    ClauseGrowth,
    ClauseBudget,
    LiteralBudget,
}

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, PartialEq, Eq)]
struct Frame {
    var: usize,
    originals: Range<usize>,
    hidden: Range<usize>,
    added: usize,
    lit_start: usize,
}

/// A reversible preprocessing session with caller-specified storage limits.
/// Eliminate variables before building the search board. Lift the model
/// before rolling back the corresponding elimination frames.
///
/// ```
/// use blackboard_sat::{lit::Formula, reversible::BveBoard};
/// let input = Formula::parse_dimacs("p cnf 3 3\n1 2 0\n-1 2 0\n-2 3 0").unwrap();
/// let mut bve = BveBoard::new(&input, 2, 3, 2).unwrap();
/// bve.bve_step_fwd(1).unwrap();
/// bve.bve_step_fwd(2).unwrap();
/// let mut model = vec![0; input.num_vars + 1];
/// let mut residual = bve.residual_board().unwrap();
/// assert!(residual.solve_into(&mut model).unwrap());
/// bve.lift_model(&mut model).unwrap();
/// assert!(input.verify_model(&model));
/// assert!(bve.bve_steps_bwd(2));
/// ```
#[cfg_attr(test, derive(Clone))]
#[derive(Debug, PartialEq, Eq)]
pub struct BveBoard {
    orig: Board,
    derived: Vec<Range<usize>>,
    der_hidden: Vec<(usize, Range<usize>)>,
    lits: Vec<Lit>,
    bve_trail: Vec<Frame>,
    free_cl: usize,
    free_lits: usize,
    free_frames: usize,
}

fn arena<T>(capacity: usize) -> Result<Vec<T>, String> {
    let mut v = Vec::new();
    v.try_reserve_exact(capacity)
        .map_err(|_| "Cannot allocate BVE arena")?;
    Ok(v)
}

fn mentions(c: &[Lit], x: usize) -> bool {
    c.iter().any(|&l| lit_var(l) == x)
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

impl BveBoard {
    #[cfg(test)]
    pub(super) fn remaining(&self) -> (usize, usize, usize) {
        (self.free_cl, self.free_lits, self.free_frames)
    }

    /// Capacities count derived clauses, derived literal occurrences and
    /// elimination frames independently. Variables use DIMACS numbering.
    pub fn new(
        formula: &Formula,
        clauses: usize,
        literals: usize,
        frames: usize,
    ) -> Result<Self, String> {
        let mut lits = arena(literals)?;
        lits.resize(literals, 0);
        Ok(Self {
            orig: Board::new(formula)?,
            derived: arena(clauses)?,
            der_hidden: arena(clauses)?,
            lits,
            bve_trail: arena(frames)?,
            free_cl: clauses,
            free_lits: literals,
            free_frames: frames,
        })
    }

    pub fn active_cnf(&self) -> impl Iterator<Item = &[Lit]> + Clone {
        self.derived.iter().map(|r| &self.lits[r.clone()]).chain(
            self.orig.clauses[..self.orig.active_clauses]
                .iter()
                .map(|c| &c.lits[..c.active]),
        )
    }

    /// Build a separate WO-4 search board. Its DFS can be reused without
    /// allocations or any access to the elimination trails.
    pub fn residual_board(&self) -> Result<Board, String> {
        Board::from_validated(self.orig.assign.len(), self.active_cnf())
    }

    /// Lift a satisfying assignment of the current residual, newest frame first.
    pub fn lift_model(&self, model: &mut [u8]) -> Result<(), String> {
        if model.len() != self.orig.assign.len() + 1 {
            return Err("Incorrect BVE model buffer length".into());
        }
        for f in self.bve_trail.iter().rev() {
            let orig = self.orig.clauses[f.originals.clone()]
                .iter()
                .map(|c| &c.lits[..c.active]);
            let der = self.der_hidden[f.hidden.clone()]
                .iter()
                .map(|(_, r)| &self.lits[r.clone()]);
            lift_bve(f.var, orig.chain(der), model);
        }
        Ok(())
    }

    // Original chalk, derived headers, derived literals, elimination frames.
    #[cfg(any(test, debug_assertions))]
    fn mass(&self) -> [usize; 4] {
        let b = &self.orig;
        let chalk = b.active_clauses
            + b.clauses.iter().map(|c| c.active).sum::<usize>()
            + b.top
            + b.free_marks;
        let lits = self
            .derived
            .iter()
            .chain(self.der_hidden.iter().map(|(_, r)| r))
            .map(|r| r.len())
            .sum::<usize>();
        [
            chalk,
            self.derived.len() + self.der_hidden.len() + self.free_cl,
            lits + self.free_lits,
            self.bve_trail.len() + self.free_frames,
        ]
    }

    /// A rejection leaves both boards and all four budgets unchanged.
    pub fn bve_step_fwd(&mut self, x: usize) -> Result<(), BveRejection> {
        use BveRejection::*;
        if x == 0 || x > self.orig.assign.len() {
            return Err(InvalidVariable);
        }
        if self.free_frames == 0 {
            return Err(NoFrame);
        }
        let hidden = self.active_cnf().filter(|c| mentions(c, x)).count();
        let mut added = 0;
        let mut cost = 0;
        for (a, b) in pairs(self.active_cnf(), x) {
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

        #[cfg(debug_assertions)]
        let before = self.mass();
        let orig_end = self.orig.active_clauses;
        let mut cid = 0;
        while cid < self.orig.active_clauses {
            if mentions(&self.orig.clauses[cid].lits, x) {
                self.orig.hide_clause(cid);
            } else {
                cid += 1;
            }
        }
        let originals = self.orig.active_clauses..orig_end;
        let start = self.der_hidden.len();
        let mut i = 0;
        while i < self.derived.len() {
            if mentions(&self.lits[self.derived[i].clone()], x) {
                self.der_hidden.push((i, self.derived.swap_remove(i)));
            } else {
                i += 1;
            }
        }
        let hidden = start..self.der_hidden.len();
        let lit_start = self.lits.len() - self.free_lits;
        let (old, new) = self.lits.split_at_mut(lit_start);
        let orig = self.orig.clauses[originals.clone()]
            .iter()
            .map(|c| &c.lits[..c.active]);
        let der = self.der_hidden[hidden.clone()]
            .iter()
            .map(|(_, r)| &old[r.clone()]);
        let mut written = 0;
        for (a, b) in pairs(orig.chain(der), x) {
            let first = written;
            for &l in a.iter().chain(b) {
                if lit_var(l) != x {
                    new[written] = l;
                    written += 1;
                }
            }
            self.derived.push(lit_start + first..lit_start + written);
        }
        debug_assert_eq!(written, cost);
        self.bve_trail.push(Frame {
            var: x,
            originals,
            hidden,
            added,
            lit_start,
        });
        self.free_cl -= added;
        self.free_lits -= cost;
        self.free_frames -= 1;
        #[cfg(debug_assertions)]
        debug_assert_eq!(self.mass(), before);
        Ok(())
    }

    pub fn bve_step_bwd(&mut self) -> bool {
        #[cfg(debug_assertions)]
        let before = self.mass();
        let Some(f) = self.bve_trail.pop() else {
            return false;
        };
        self.derived.truncate(self.derived.len() - f.added);
        let end = self.lits.len() - self.free_lits;
        self.lits[f.lit_start..end].fill(0);
        self.free_cl += f.added;
        self.free_lits += end - f.lit_start;
        self.free_frames += 1;
        for _ in f.hidden {
            let (idx, range) = self.der_hidden.pop().unwrap();
            let last = self.derived.len();
            self.derived.push(range);
            self.derived.swap(idx, last);
        }
        for _ in f.originals {
            self.orig.step_bwd();
        }
        #[cfg(debug_assertions)]
        debug_assert_eq!(self.mass(), before);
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

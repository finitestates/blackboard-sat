use super::{
    board::{ClauseSlice, UndoOp},
    BoardView, UBoard,
};
use crate::lit::{lit_is_neg, lit_neg, lit_var, Lit};

#[derive(Debug, Default)]
pub struct SearchStats {
    pub decisions: u64,
    pub propagations: u64,
    pub backtracks: u64,
    pub clause_visits: u64,
    pub lit_inspections: u64,
}

impl UBoard {
    pub(super) fn mark(&mut self, retry: Option<Lit>) {
        assert!(self.free_marks > 0);
        self.free_marks -= 1;
        self.record(UndoOp::Mark(
            retry,
            self.var_top,
            self.lift_trail.len() as u32,
        ));
    }

    pub(super) fn unwind_to_mark(&mut self) -> Option<Lit> {
        self.pending.clear();
        loop {
            if let UndoOp::Mark(retry, ..) = self.step_bwd() {
                return retry;
            }
        }
    }

    // A clause becomes unit at most once before the next rollback.
    fn enqueue(&mut self, c: ClauseSlice, stats: &mut SearchStats) -> bool {
        if c.active == 1 {
            stats.lit_inspections += 1;
            self.pending.push(self.lits[c.start]);
        }
        c.active != 0
    }

    pub(super) fn assume(&mut self, lit: Lit, stats: &mut SearchStats) -> bool {
        let v = lit_var(lit) - 1;
        debug_assert!(self.assign[v].is_none());
        self.assign[v] = Some(!lit_is_neg(lit));
        self.record(UndoOp::Assign(v as u32));
        let mut consistent = true;
        for j in self.occ.range(lit) {
            let id = self.occ.entries[j];
            stats.clause_visits += 1;
            if self.sparse.contains(id) {
                self.hide_orig(id);
            }
        }
        let neg = lit_neg(lit);
        for j in self.occ.range(neg) {
            let id = self.occ.entries[j];
            stats.clause_visits += 1;
            if self.sparse.contains(id) {
                let i = self.clauses[id]
                    .read(&self.lits)
                    .iter()
                    .position(|&l| l == neg)
                    .unwrap();
                stats.lit_inspections += i as u64 + 1;
                self.shorten_orig(id, i);
                consistent &= self.enqueue(self.clauses[id], stats);
            }
        }
        stats.clause_visits += self.hide_derived_occ(lit);
        // One node per occurrence, including duplicates in resolvents.
        let mut head = self.heads[neg as usize - 2];
        while head != u32::MAX {
            let (id, prev) = self.nodes[head as usize];
            head = prev;
            let id = id as usize;
            stats.clause_visits += 1;
            if self.der_sparse.contains(id) {
                let i = self.der[id]
                    .read(&self.lits)
                    .iter()
                    .position(|&l| l == neg)
                    .unwrap();
                stats.lit_inspections += i as u64 + 1;
                self.shorten_der(id, i);
                consistent &= self.enqueue(self.der[id], stats);
            }
        }
        consistent
    }

    pub(super) fn seed_units(&mut self, stats: &mut SearchStats) -> bool {
        let mut consistent = true;
        for i in 0..self.active_clause_count() {
            stats.clause_visits += 1;
            match self.indexed_clause(i) {
                [] => {
                    consistent = false;
                    break;
                }
                &[l] => {
                    stats.lit_inspections += 1;
                    self.pending.push(l);
                }
                _ => {}
            }
        }
        consistent
    }

    /// On either verdict restore the caller's elimination prefix. A SAT
    /// answer still needs lift_model if variables have been eliminated.
    pub fn solve_into(&mut self, model: &mut [u8]) -> Result<bool, String> {
        self.solve_with_stats(model, &mut SearchStats::default())
    }

    pub fn solve_with_stats(
        &mut self,
        model: &mut [u8],
        stats: &mut SearchStats,
    ) -> Result<bool, String> {
        let mut fuel = u64::MAX;
        // A caller with the original DIMACS buffer needs a projected
        // witness. Lift before dropping fresh variables used as representatives.
        if self.var_top > self.orig_vars && model.len() == self.orig_vars as usize + 1 {
            let mut storage = std::mem::take(&mut self.witness);
            let full = &mut storage[..=self.num_vars()];
            let result = self.solve_metered(full, stats, &mut fuel).and_then(|sat| {
                if sat {
                    self.lift_model(full)?;
                    model.copy_from_slice(&full[..model.len()]);
                }
                Ok(sat)
            });
            full.fill(0);
            self.witness = storage;
            return result;
        }
        self.solve_metered(model, stats, &mut fuel)
    }

    pub(crate) fn solve_metered(
        &mut self,
        model: &mut [u8],
        stats: &mut SearchStats,
        fuel: &mut u64,
    ) -> Result<bool, String> {
        if model.len() != self.num_vars() + 1 {
            return Err("Incorrect reversible model buffer length".into());
        }
        if self.free_marks
            <= self.assign[..self.num_vars()]
                .iter()
                .filter(|v| v.is_none())
                .count()
        {
            return Err("Insufficient marks for reversible DFS".into());
        }
        *stats = SearchStats::default();
        let base = self.trail.len();
        self.mark(None);
        let mut consistent = self.seed_units(stats);
        loop {
            if *fuel == 0 {
                self.pending.clear();
                while self.trail.len() > base {
                    self.step_bwd();
                }
                return Err("Fuel exhausted".into());
            }
            *fuel -= 1;
            if !consistent {
                while self.trail.len() > base {
                    if let Some(other) = self.unwind_to_mark() {
                        stats.backtracks += 1;
                        self.mark(None);
                        consistent = self.assume(other, stats);
                        break;
                    }
                }
                if self.trail.len() == base {
                    return Ok(false);
                }
            } else if let Some(l) = self.pending.pop() {
                if let Some(value) = self.assign[lit_var(l) - 1] {
                    consistent = value != lit_is_neg(l);
                } else {
                    stats.propagations += 1;
                    consistent = self.assume(l, stats);
                }
            } else if self.active_clause_count() == 0 {
                model[0] = 0;
                for (out, value) in model[1..].iter_mut().zip(&self.assign) {
                    *out = u8::from(value.unwrap_or(false));
                }
                while self.trail.len() > base {
                    self.step_bwd();
                }
                return Ok(true);
            } else {
                stats.decisions += 1;
                stats.clause_visits += self.active_clause_count() as u64;
                stats.lit_inspections += 1;
                let l = self.active_cnf().min_by_key(|c| c.len()).unwrap()[0];
                self.mark(Some(lit_neg(l)));
                consistent = self.assume(l, stats);
            }
        }
    }
}

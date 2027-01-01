use super::board::{Board, UndoOp};
use crate::lit::{lit_is_neg, lit_neg, lit_var, Lit};

impl Board {
    pub(super) fn mark(&mut self, retry: Option<Lit>) {
        debug_assert!(self.free_marks > 0);
        self.record(UndoOp::Mark(retry));
        self.free_marks -= 1;
    }

    pub(super) fn assume(&mut self, lit: Lit) {
        let v = lit_var(lit) - 1;
        debug_assert!(self.assign[v].is_none());
        self.record(UndoOp::Assign(v));
        self.assign[v] = Some(!lit_is_neg(lit));
        let mut cid = 0;
        // Inspect the swapped-in element before advancing either cursor.
        'clauses: while cid < self.active_clauses {
            let mut i = 0;
            while i < self.clauses[cid].active {
                let current = self.clauses[cid].lits[i];
                if current == lit {
                    self.hide_clause(cid);
                    continue 'clauses;
                }
                if current == lit_neg(lit) {
                    self.shorten(cid, i);
                } else {
                    i += 1;
                }
            }
            cid += 1;
        }
    }

    fn backtrack(&mut self) -> bool {
        while self.top > 0 {
            if let UndoOp::Mark(Some(other)) = self.step_bwd() {
                self.mark(None);
                self.assume(other);
                return true;
            }
        }
        false
    }

    /// The model uses the same layout as Formula::verify_model. On UNSAT
    /// it is left unchanged. The board is reusable after either verdict.
    pub fn solve_into(&mut self, model: &mut [u8]) -> Result<bool, String> {
        if model.len() != self.assign.len() + 1 {
            return Err("Incorrect reversible model buffer length".into());
        }
        self.mark(None);
        loop {
            debug_assert!(self.assign.iter().filter(|a| a.is_none()).count() <= self.free_marks);
            if self.active_clauses == 0 {
                model[0] = 0;
                for (out, answer) in model[1..].iter_mut().zip(&self.assign) {
                    *out = u8::from(answer.unwrap_or(false));
                }
                while self.top > 0 {
                    self.step_bwd();
                }
                return Ok(true);
            }
            // Propagate every unit before splitting. A live literal always
            // refers to an unassigned variable, including after a retry.
            let shortest = self.clauses[..self.active_clauses]
                .iter()
                .min_by_key(|c| c.active)
                .unwrap();
            match shortest.active {
                0 => {
                    if !self.backtrack() {
                        return Ok(false);
                    }
                }
                1 => self.assume(shortest.lits[0]),
                _ => {
                    let lit = shortest.lits[0];
                    self.mark(Some(lit_neg(lit)));
                    self.assume(lit);
                }
            }
        }
    }
}

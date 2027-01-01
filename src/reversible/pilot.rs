//! Board operations used by the reversible Pilot interpreter.
use super::{BoardView, SearchStats, UBoard};
use crate::lit::{lit_is_neg, lit_neg, lit_var, Lit};

impl UBoard {
    pub(crate) fn derived_count(&self) -> usize {
        self.der.len()
    }
    pub(crate) fn enter_scope(&mut self) -> Result<usize, String> {
        if self.free_marks == 0 {
            return Err("Pilot mark budget exhausted".into());
        }
        let depth = self.lift_trail.len();
        self.mark(None);
        Ok(depth)
    }

    pub(crate) fn leave_scope(&mut self, depth: usize) {
        self.unwind_to_mark();
        debug_assert_eq!(self.lift_trail.len(), depth);
    }

    pub(crate) fn assigned(&self, l: Lit) -> Option<bool> {
        self.assign[lit_var(l) - 1].map(|b| b != lit_is_neg(l))
    }

    pub(crate) fn complete_assignment(&self, model: &mut [u8]) -> Result<(), String> {
        for (dst, v) in model[1..].iter_mut().zip(&self.assign) {
            if let Some(value) = v {
                *dst = u8::from(*value);
            }
        }
        self.lift_model(model)
    }

    /// Call at the root and after changing the clause set. An assumption
    /// only needs the units discovered through its occurrence lists.
    pub(crate) fn propagate(&mut self, assumption: Option<Lit>, stats: &mut SearchStats) -> bool {
        debug_assert!(self.pending.is_empty());
        let mut ok = match assumption {
            None => self.seed_units(stats),
            Some(l) => match self.assigned(l) {
                Some(b) => b,
                None => self.assume(l, stats),
            },
        };
        while ok {
            let Some(l) = self.pending.pop() else { break };
            ok = match self.assigned(l) {
                Some(value) => value,
                None => {
                    stats.propagations += 1;
                    self.assume(l, stats)
                }
            };
        }
        self.pending.clear();
        ok
    }

    pub(crate) fn probe_conflict(
        &mut self,
        cube: &[Lit],
        stats: &mut SearchStats,
    ) -> Result<bool, String> {
        let depth = self.enter_scope()?;
        let conflict = cube.iter().any(|&l| !self.propagate(Some(l), stats));
        self.leave_scope(depth);
        Ok(conflict)
    }

    pub(crate) fn append_clauses(&mut self, rows: &[impl AsRef<[Lit]>]) -> Result<(), String> {
        if rows.len() > self.free_cl
            || rows.iter().map(|r| r.as_ref().len()).sum::<usize>() > self.free_lits
        {
            return Err("Pilot derived arena exhausted".into());
        }
        for row in rows {
            let row = row.as_ref();
            let start = self.lits.len() - self.free_lits;
            self.lits[start..start + row.len()].copy_from_slice(row);
            self.add_der(row.len() as u32);
        }
        Ok(())
    }

    pub(crate) fn hide_indexed(&mut self, id: usize) {
        if id < self.sparse.active {
            self.hide_orig(self.sparse.ids[id]);
        } else {
            self.hide_der(self.der_sparse.ids[id - self.sparse.active]);
        }
    }
    pub(crate) fn delete_rup(
        &mut self,
        id: usize,
        cube: &mut Vec<Lit>,
        stats: &mut SearchStats,
    ) -> Result<bool, String> {
        if id >= self.indexed_count() {
            return Err("Clause index out of range".into());
        }
        cube.clear();
        cube.extend(self.indexed_clause(id).iter().copied().map(lit_neg));
        self.hide_indexed(id);
        let result = self.probe_conflict(cube, stats);
        if result != Ok(true) {
            self.step_bwd();
        }
        result
    }

    /// Breadth-first traversal of the variable/clause incidence graph.
    pub(crate) fn neighborhood(
        &self,
        seeds: &[Lit],
        hops: usize,
        limit: usize,
        seen: &mut [bool],
        queue: &mut Vec<usize>,
    ) {
        seen.fill(false);
        queue.clear();
        for &l in seeds {
            let v = lit_var(l);
            if !seen[v] && queue.len() < limit {
                seen[v] = true;
                queue.push(v);
            }
        }
        let mut begin = 0;
        for _ in 0..hops {
            let end = queue.len();
            if end == begin || end == limit {
                break;
            }
            for i in begin..end {
                let p = crate::lit::lit_pos(queue[i]);
                for l in [p, lit_neg(p)] {
                    let originals = self.occ.entries[self.occ.range(l)]
                        .iter()
                        .filter(|&&id| self.sparse.contains(id))
                        .map(|&id| self.clauses[id]);
                    let derived = self
                        .derived_occ(l)
                        .filter(|&id| self.der_sparse.contains(id))
                        .map(|id| self.der[id]);
                    for c in originals.chain(derived) {
                        for &u in c.read(&self.lits) {
                            let v = lit_var(u);
                            if !seen[v] {
                                seen[v] = true;
                                queue.push(v);
                                if queue.len() == limit {
                                    return;
                                }
                            }
                        }
                    }
                }
            }
            begin = end;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lit::Formula;
    #[test]
    fn grow_among_hidden_clauses_restores_links_and_storage() {
        let f = Formula::parse_dimacs("p cnf 3 0").unwrap();
        let mut b = UBoard::with_capacity(&f, 3, 7, 0).unwrap();
        let original = b.clone();
        let storage = |b: &UBoard| {
            (
                b.der.as_ptr(),
                b.der.capacity(),
                b.der_sparse.ids.as_ptr(),
                b.der_sparse.positions.as_ptr(),
                b.nodes.as_ptr(),
                b.nodes.capacity(),
                b.heads.as_ptr(),
                b.trail.as_ptr(),
                b.trail.capacity(),
                b.lits.as_ptr(),
            )
        };
        let buffers = storage(&b);
        let depth = b.enter_scope().unwrap();
        b.append_clauses(&[vec![2, 2, 4], vec![3, 6]]).unwrap();
        b.hide_der(0);
        b.append_clauses(&[vec![2, 2]]).unwrap();
        assert_eq!(b.lit_occ_count(2), 2);
        assert!(!b.propagate(Some(3), &mut SearchStats::default()));
        b.leave_scope(depth);
        assert_eq!(b, original);
        assert_eq!(buffers, storage(&b));
    }
}

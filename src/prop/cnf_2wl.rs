#![allow(dead_code)]
use crate::lit::{lit_neg, Formula, Lit};
use crate::prop::PropResult;
use crate::trail::Trail;
use crate::work::Work;

/// Watch entry with blocker literal to skip satisfied clauses without touching `lit_slab`.
#[derive(Clone, Copy)]
struct Watch {
    blocker: Lit,
    cid: u32,
}

/// Tier 0 Propagator: 2-Watched Literals (2WL) over a fixed 1.00x literal slab.
/// - Strictly O(n + m + L) memory.
/// - Zero heap allocations during search.
/// - Zero work on backtrack (just clamps `cursor`).
pub struct Cnf2WL {
    pub lit_slab: Vec<Lit>,
    pub clause_offs: Vec<u32>,
    /// `watches[lit]` stores clauses watching `lit` (triggered when `lit` becomes FALSE, i.e., `~lit` is enqueued).
    watches: Vec<Vec<Watch>>,
    cursor: usize,
    pub propagations: u64,
    pub work: Work,
}

impl Cnf2WL {
    pub fn from_formula(f: &Formula) -> Self {
        let num_lits = (f.num_vars + 1) * 2;
        let mut watches: Vec<Vec<Watch>> = vec![Vec::new(); num_lits];
        let num_clauses = f.num_clauses();

        for cid in 0..num_clauses {
            let s = f.clause_offs[cid] as usize;
            let e = f.clause_offs[cid + 1] as usize;
            if e - s >= 2 {
                let l0 = f.lit_slab[s];
                let l1 = f.lit_slab[s + 1];
                watches[l0 as usize].push(Watch {
                    blocker: l1,
                    cid: cid as u32,
                });
                watches[l1 as usize].push(Watch {
                    blocker: l0,
                    cid: cid as u32,
                });
            }
        }

        Self {
            lit_slab: f.lit_slab.clone(),
            clause_offs: f.clause_offs.clone(),
            watches,
            cursor: 0,
            propagations: 0,
            work: Work::default(),
        }
    }

    #[inline]
    pub fn num_clauses(&self) -> usize {
        self.clause_offs.len().saturating_sub(1)
    }

    #[inline]
    pub fn clause(&self, cid: usize) -> &[Lit] {
        let s = self.clause_offs[cid] as usize;
        let e = self.clause_offs[cid + 1] as usize;
        &self.lit_slab[s..e]
    }

    #[inline]
    pub fn on_backtrack(&mut self, new_trail_len: usize) {
        if self.cursor > new_trail_len {
            self.cursor = new_trail_len;
        }
    }

    /// Propagates all pending trail assignments to fixpoint.
    pub fn propagate(&mut self, trail: &mut Trail) -> PropResult {
        let start_len = trail.len();
        while self.cursor < trail.len() {
            let assigned = trail.lits[self.cursor];
            self.cursor += 1;
            self.propagations += 1;

            // Clauses watching `false_lit = ~assigned` must find a new watch or propagate.
            let false_lit = lit_neg(assigned);
            let mut i = 0usize;
            let mut j = 0usize;
            let wlen = self.watches[false_lit as usize].len();

            while i < wlen {
                let w = self.watches[false_lit as usize][i];
                i += 1;
                self.work.tick(1);

                // Fast path: blocker literal is already true -> clause is satisfied!
                if trail.eval(w.blocker) > 0 {
                    self.watches[false_lit as usize][j] = w;
                    j += 1;
                    continue;
                }

                let cid = w.cid as usize;
                let s = self.clause_offs[cid] as usize;
                let e = self.clause_offs[cid + 1] as usize;

                // Ensure `false_lit` is in slot 1 (`lit_slab[s + 1]`).
                if self.lit_slab[s] == false_lit {
                    self.lit_slab.swap(s, s + 1);
                }
                let first = self.lit_slab[s];
                if trail.eval(first) > 0 {
                    // Clause satisfied by the other watched literal; update blocker.
                    self.watches[false_lit as usize][j] = Watch {
                        blocker: first,
                        cid: w.cid,
                    };
                    j += 1;
                    continue;
                }

                // Scan tail `s+2 .. e` for a non-false replacement watch.
                let mut found = false;
                let mut scanned = 0u64;
                for k in (s + 2)..e {
                    scanned += 1;
                    let cand = self.lit_slab[k];
                    if trail.eval(cand) >= 0 {
                        self.lit_slab.swap(s + 1, k);
                        self.watches[cand as usize].push(Watch {
                            blocker: first,
                            cid: w.cid,
                        });
                        found = true;
                        break;
                    }
                }
                self.work.tick(scanned);
                if found {
                    continue;
                }

                // No replacement watch: keep this watch and propagate/conflict on `first`.
                self.watches[false_lit as usize][j] = Watch {
                    blocker: first,
                    cid: w.cid,
                };
                j += 1;

                if trail.eval(first) < 0 {
                    // Conflict! Preserve remaining unwatched tail entries before returning.
                    while i < wlen {
                        self.watches[false_lit as usize][j] = self.watches[false_lit as usize][i];
                        j += 1;
                        i += 1;
                    }
                    self.watches[false_lit as usize].truncate(j);
                    trail.last_conflict = crate::trail::ConflictInfo::Clause(w.cid);
                    return PropResult::Conflict;
                } else {
                    // Unit propagation: `first` is entailed by the union of forcing literal dependencies.
                    let mut dep = 0u128;
                    for &fl in &self.lit_slab[(s + 1)..e] {
                        dep |= trail.deps[crate::lit::lit_var(fl)];
                    }
                    let _ = trail.enqueue_with_dep(first, crate::trail::Reason::Clause(w.cid), dep);
                }
            }
            self.watches[false_lit as usize].truncate(j);
        }

        if trail.len() > start_len {
            PropResult::Enqueued
        } else {
            PropResult::NoChange
        }
    }
}

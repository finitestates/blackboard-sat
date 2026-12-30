#![allow(dead_code)]
use std::collections::BTreeMap;

use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit, XorCut};
use crate::prop::PropResult;
use crate::trail::Trail;
use crate::work::Work;

/// A single extracted XOR equation: `vars[0] ^ vars[1] ^ ... = rhs` (mod 2).
/// Slots `vars[0]` and `vars[1]` are the two watched variables (for `vars.len() >= 2`).
#[derive(Clone, Debug)]
struct XorRow {
    vars: Vec<u32>,
    rhs: u8,
}

/// Tier 2 + Tier 3 GF(2) XOR Propagator:
/// - Extraction (root, once): detects 3-XOR (4 clauses) and 4-XOR (8 clauses) blocks.
/// - Tier 2: 2-watched-variable XOR propagation (zero backtrack work, O(1) amortized).
/// - Tier 3 (quiescence): GF(2) RREF over active unassigned XOR rows; detects UNSAT,
///   derives forced units & level-0 equivalences, and certifies pure-XOR SAT models.
pub struct WatchedXor {
    num_vars: usize,
    rows: Vec<XorRow>,
    /// `watches[var]` lists row indices watching `var`.
    watches: Vec<Vec<u32>>,
    /// Tracks which CNF clause IDs are completely represented by an extracted XOR row.
    clause_covered: Vec<bool>,
    cursor: usize,
    pub propagations: u64,
    pub gauss_calls: u64,
    /// Maximum heap bytes allowed for dense GF(2) RREF pivot rows before bailing out cleanly.
    pub max_rref_bytes: usize,
    pub gauss_budget_skips: u64,
    /// Cumulative 64-bit XOR word operations executed inside `run_gauss_exit`.
    pub rref_word_ops: u64,
    /// Cumulative metered work performed by extraction, propagation, and GF(2) RREF.
    pub work: Work,
}

/// Default memory budget for dense GF(2) RREF pivot tables (16 MiB).
pub const DEFAULT_MAX_XOR_RREF_BYTES: usize = 16 * 1024 * 1024;

impl WatchedXor {
    pub fn from_formula(f: &Formula) -> Self {
        let mut work = Work::default();
        work.tick(1);
        let num_vars = f.num_vars;
        let num_clauses = f.num_clauses();
        let mut clause_covered = vec![false; num_clauses];
        let mut rows: Vec<XorRow> = Vec::new();
        let mut watches: Vec<Vec<u32>> = vec![Vec::new(); num_vars + 1];

        // Group length-3 and length-4 clauses by sorted variable tuple to detect full XOR blocks.
        let mut groups3: BTreeMap<[u32; 3], Vec<(usize, u8)>> = BTreeMap::new();
        let mut groups4: BTreeMap<[u32; 4], Vec<(usize, u8)>> = BTreeMap::new();

        work.tick(num_clauses as u64);
        for cid in 0..num_clauses {
            let cl = f.clause(cid);
            if !matches!(cl.len(), 3 | 4) {
                continue;
            }
            work.tick(cl.len() as u64);
            if cl.len() == 3 {
                let mut vs = [
                    lit_var(cl[0]) as u32,
                    lit_var(cl[1]) as u32,
                    lit_var(cl[2]) as u32,
                ];
                vs.sort_unstable();
                if vs[0] < vs[1] && vs[1] < vs[2] {
                    // Encode which sign combination this clause forbids (bit i = 1 if vs[i] is negated in clause).
                    let mut mask = 0u8;
                    for &l in cl {
                        let v = lit_var(l) as u32;
                        let pos = if v == vs[0] {
                            0
                        } else if v == vs[1] {
                            1
                        } else {
                            2
                        };
                        if lit_is_neg(l) {
                            mask |= 1 << pos;
                        }
                    }
                    groups3.entry(vs).or_default().push((cid, mask));
                }
            } else if cl.len() == 4 {
                let mut vs = [
                    lit_var(cl[0]) as u32,
                    lit_var(cl[1]) as u32,
                    lit_var(cl[2]) as u32,
                    lit_var(cl[3]) as u32,
                ];
                vs.sort_unstable();
                if vs[0] < vs[1] && vs[1] < vs[2] && vs[2] < vs[3] {
                    let mut mask = 0u8;
                    for &l in cl {
                        let v = lit_var(l) as u32;
                        let pos = if v == vs[0] {
                            0
                        } else if v == vs[1] {
                            1
                        } else if v == vs[2] {
                            2
                        } else {
                            3
                        };
                        if lit_is_neg(l) {
                            mask |= 1 << pos;
                        }
                    }
                    groups4.entry(vs).or_default().push((cid, mask));
                }
            }
        }

        // Helper: check if a set of masks forbids all assignments of a given parity.
        // A clause with sign mask `m` forbids assignment `a = m` (where bit i = 1 means x_i = true).
        // Wait: clause `(l_0 \/ l_1 \/ l_2)` is FALSE iff every `l_i` is FALSE,
        // i.e. `x_i = 1` when `l_i` is negated (`mask` bit = 1), `x_i = 0` when `l_i` is positive (`mask` bit = 0).
        // So the forbidden assignment has parity `popcount(mask) & 1`.
        // Thus if all 4 even-parity masks are present, valid assignments have parity 1 (`rhs = 1`);
        // if all 4 odd-parity masks are present, valid assignments have parity 0 (`rhs = 0`).
        for (vs, entries) in groups3 {
            work.tick(entries.len() as u64);
            let mut even_bits = 0u8;
            let mut odd_bits = 0u8;
            for &(_, m) in &entries {
                if (m.count_ones() & 1) == 0 {
                    even_bits |= 1 << m;
                } else {
                    odd_bits |= 1 << m;
                }
            }
            if even_bits.count_ones() == 4 {
                let rid = rows.len() as u32;
                watches[vs[0] as usize].push(rid);
                watches[vs[1] as usize].push(rid);
                rows.push(XorRow {
                    vars: vs.to_vec(),
                    rhs: 1,
                });
                for &(cid, m) in &entries {
                    if (m.count_ones() & 1) == 0 {
                        clause_covered[cid] = true;
                    }
                }
            }
            if odd_bits.count_ones() == 4 {
                let rid = rows.len() as u32;
                watches[vs[0] as usize].push(rid);
                watches[vs[1] as usize].push(rid);
                rows.push(XorRow {
                    vars: vs.to_vec(),
                    rhs: 0,
                });
                for &(cid, m) in &entries {
                    if (m.count_ones() & 1) == 1 {
                        clause_covered[cid] = true;
                    }
                }
            }
        }

        for (vs, entries) in groups4 {
            work.tick(entries.len() as u64);
            let mut even_bits = 0u16;
            let mut odd_bits = 0u16;
            for &(_, m) in &entries {
                if (m.count_ones() & 1) == 0 {
                    even_bits |= 1 << m;
                } else {
                    odd_bits |= 1 << m;
                }
            }
            if even_bits.count_ones() == 8 {
                let rid = rows.len() as u32;
                watches[vs[0] as usize].push(rid);
                watches[vs[1] as usize].push(rid);
                rows.push(XorRow {
                    vars: vs.to_vec(),
                    rhs: 1,
                });
                for &(cid, m) in &entries {
                    if (m.count_ones() & 1) == 0 {
                        clause_covered[cid] = true;
                    }
                }
            }
            if odd_bits.count_ones() == 8 {
                let rid = rows.len() as u32;
                watches[vs[0] as usize].push(rid);
                watches[vs[1] as usize].push(rid);
                rows.push(XorRow {
                    vars: vs.to_vec(),
                    rhs: 0,
                });
                for &(cid, m) in &entries {
                    if (m.count_ones() & 1) == 1 {
                        clause_covered[cid] = true;
                    }
                }
            }
        }

        Self {
            num_vars,
            rows,
            watches,
            clause_covered,
            cursor: 0,
            propagations: 0,
            gauss_calls: 0,
            max_rref_bytes: DEFAULT_MAX_XOR_RREF_BYTES,
            gauss_budget_skips: 0,
            rref_word_ops: 0,
            work,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[inline]
    pub fn num_rows(&self) -> usize {
        self.rows.len()
    }

    pub fn rows_iter(&self) -> impl Iterator<Item = (&[u32], u8)> {
        self.rows.iter().map(|r| (r.vars.as_slice(), r.rhs))
    }

    #[inline]
    pub fn row_vars(&self, rid: u32) -> &[u32] {
        &self.rows[rid as usize].vars
    }

    #[inline]
    pub fn is_clause_covered(&self, cid: usize) -> bool {
        cid < self.clause_covered.len() && self.clause_covered[cid]
    }

    pub fn add_xor_cut(&mut self, cut: XorCut) {
        if cut.k < 2 {
            return;
        }
        let vars: Vec<u32> = cut.vars[..(cut.k as usize)].to_vec();
        let rid = self.rows.len() as u32;
        self.watches[vars[0] as usize].push(rid);
        self.watches[vars[1] as usize].push(rid);
        self.work.tick(vars.len() as u64);
        self.rows.push(XorRow {
            vars,
            rhs: cut.rhs & 1,
        });
    }

    #[inline]
    pub fn on_backtrack(&mut self, new_trail_len: usize) {
        if self.cursor > new_trail_len {
            self.cursor = new_trail_len;
        }
    }

    /// Tier 2: 2-watched-variable XOR propagation (zero backtrack work).
    pub fn propagate(&mut self, trail: &mut Trail) -> PropResult {
        if self.rows.is_empty() {
            self.cursor = trail.len();
            return PropResult::NoChange;
        }
        let start_len = trail.len();
        while self.cursor < trail.len() {
            let assigned_var = lit_var(trail.lits[self.cursor]) as u32;
            self.cursor += 1;

            let mut i = 0usize;
            let mut j = 0usize;
            let wlen = self.watches[assigned_var as usize].len();
            while i < wlen {
                let rid = self.watches[assigned_var as usize][i];
                i += 1;
                self.work.tick(1);
                let row = &mut self.rows[rid as usize];
                if row.vars.len() < 2 {
                    self.watches[assigned_var as usize][j] = rid;
                    j += 1;
                    continue;
                }
                if row.vars[0] == assigned_var {
                    row.vars.swap(0, 1);
                }
                // Try to find an unassigned replacement variable in `row.vars[2..]`.
                let mut found = false;
                let mut scanned = 0u64;
                for k in 2..row.vars.len() {
                    scanned += 1;
                    let cand = row.vars[k];
                    if trail.vals[cand as usize] == 0 {
                        row.vars.swap(1, k);
                        self.watches[cand as usize].push(rid);
                        found = true;
                        break;
                    }
                }
                self.work.tick(scanned);
                if found {
                    continue;
                }

                // Keep watch on `assigned_var` and evaluate parity of all assigned vars.
                self.watches[assigned_var as usize][j] = rid;
                j += 1;

                let other = row.vars[0] as usize;
                let mut parity = row.rhs;
                let mut dep = 0u128;
                self.work.tick(row.vars.len().saturating_sub(1) as u64);
                for &v in &row.vars[1..] {
                    let vu = v as usize;
                    if trail.vals[vu] > 0 {
                        parity ^= 1;
                    }
                    dep |= trail.deps[vu];
                }

                if trail.vals[other] == 0 {
                    let forced = if parity != 0 {
                        lit_pos(other)
                    } else {
                        lit_neg(lit_pos(other))
                    };
                    self.propagations += 1;
                    self.work.tick(1);
                    if trail
                        .enqueue_with_dep(forced, crate::trail::Reason::XorRow(rid), dep)
                        .is_err()
                    {
                        while i < wlen {
                            self.watches[assigned_var as usize][j] =
                                self.watches[assigned_var as usize][i];
                            j += 1;
                            i += 1;
                        }
                        self.watches[assigned_var as usize].truncate(j);
                        return PropResult::Conflict;
                    }
                } else {
                    let other_bit = if trail.vals[other] > 0 { 1 } else { 0 };
                    if other_bit != parity {
                        while i < wlen {
                            self.watches[assigned_var as usize][j] =
                                self.watches[assigned_var as usize][i];
                            j += 1;
                            i += 1;
                        }
                        self.watches[assigned_var as usize].truncate(j);
                        trail.last_conflict = crate::trail::ConflictInfo::XorRow(rid);
                        return PropResult::Conflict;
                    }
                }
            }
            self.watches[assigned_var as usize].truncate(j);
        }

        if trail.len() > start_len {
            PropResult::Enqueued
        } else {
            PropResult::NoChange
        }
    }

    /// Tier 3 (quiescence): GF(2) RREF over active unassigned XOR rows.
    /// Returns `Conflict` on `0 = 1`, `Enqueued` on forced units, or `SatModel` if all active CNF
    /// clauses are covered by the XOR system.
    pub fn run_gauss_exit(
        &mut self,
        trail: &mut Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
        bb: &GlobalBlackboard,
    ) -> PropResult {
        self.work.tick(1);
        if self.rows.is_empty() {
            return PropResult::NoChange;
        }
        self.gauss_calls += 1;

        // Collect active unassigned variables appearing in XOR rows.
        let mut var_to_col: Vec<u32> = vec![u32::MAX; self.num_vars + 1];
        let mut col_to_var: Vec<usize> = Vec::new();

        for row in &self.rows {
            self.work.tick(row.vars.len() as u64);
            for &v in &row.vars {
                let vu = v as usize;
                if trail.vals[vu] == 0 && var_to_col[vu] == u32::MAX {
                    var_to_col[vu] = col_to_var.len() as u32;
                    col_to_var.push(vu);
                }
            }
        }
        let ncols = col_to_var.len();
        if ncols == 0 {
            return PropResult::NoChange;
        }
        let words = (ncols + 63) / 64;

        // Enforce explicit memory budget on dense GF(2) pivot rows before allocating.
        let max_rank = self.rows.len().min(ncols);
        let row_bytes = words.saturating_mul(std::mem::size_of::<u64>());
        let table_header_bytes = ncols.saturating_mul(std::mem::size_of::<Vec<u64>>());
        let est_pivot_bytes = table_header_bytes.saturating_add(max_rank.saturating_mul(row_bytes));
        if est_pivot_bytes > self.max_rref_bytes {
            self.gauss_budget_skips += 1;
            return PropResult::NoChange;
        }

        // Build pivot table (dense bitset RREF; bounded by `max_rref_bytes`).
        let mut piv_row: Vec<Vec<u64>> = vec![Vec::new(); ncols];
        let mut allocated_pivot_bytes = table_header_bytes;
        let mut piv_rhs: Vec<u8> = vec![0; ncols];
        let mut has_piv: Vec<bool> = vec![false; ncols];

        let mut work = vec![0u64; words];
        let mut wops: u64 = 0;
        for row in &self.rows {
            self.work.tick(words as u64 + row.vars.len() as u64);
            for w in &mut work {
                *w = 0;
            }
            let mut rhs = row.rhs;
            for &v in &row.vars {
                let vu = v as usize;
                let tv = trail.vals[vu];
                if tv != 0 {
                    if tv > 0 {
                        rhs ^= 1;
                    }
                } else {
                    let c = var_to_col[vu] as usize;
                    work[c >> 6] ^= 1u64 << (c & 63);
                }
            }

            // Eliminate against existing pivots.
            loop {
                let mut lead = None;
                for wi in 0..words {
                    if work[wi] != 0 {
                        lead = Some((wi << 6) + work[wi].trailing_zeros() as usize);
                        break;
                    }
                }
                let Some(c) = lead else {
                    if rhs != 0 {
                        self.rref_word_ops += wops;
                        self.work.tick(wops);
                        return PropResult::Conflict;
                    }
                    break;
                };
                if has_piv[c] {
                    let pr = &piv_row[c];
                    for wi in 0..words {
                        work[wi] ^= pr[wi];
                    }
                    wops += words as u64;
                    rhs ^= piv_rhs[c];
                } else {
                    // Eliminate any higher pivot columns `q > c` already present in `work`
                    // so `piv_row[c]` has zero other pivot bits (true RREF).
                    self.work.tick(ncols as u64);
                    for q in (c + 1)..ncols {
                        if has_piv[q] && ((work[q >> 6] >> (q & 63)) & 1) != 0 {
                            let pq = &piv_row[q];
                            for wi in 0..words {
                                work[wi] ^= pq[wi];
                            }
                            wops += words as u64;
                            rhs ^= piv_rhs[q];
                        }
                    }
                    // Back-substitute into earlier pivots `p < c` to maintain true RREF.
                    for p in 0..c {
                        if has_piv[p] && ((piv_row[p][c >> 6] >> (c & 63)) & 1) != 0 {
                            for wi in 0..words {
                                piv_row[p][wi] ^= work[wi];
                            }
                            wops += words as u64;
                            piv_rhs[p] ^= rhs;
                        }
                    }
                    allocated_pivot_bytes = allocated_pivot_bytes.saturating_add(row_bytes);
                    if allocated_pivot_bytes > self.max_rref_bytes {
                        self.rref_word_ops += wops;
                        self.work.tick(wops);
                        self.gauss_budget_skips += 1;
                        return PropResult::NoChange;
                    }
                    piv_row[c] = work.clone();
                    piv_rhs[c] = rhs;
                    has_piv[c] = true;
                    break;
                }
            }
        }

        self.rref_word_ops += wops;
        self.work.tick(wops);
        // Extract forced units (weight-1), level-0 equivalences (weight-2), and weight-3 XOR cuts.
        let at_root = trail.decision_level() == 0;
        let start_len = trail.len();
        self.work.tick(ncols as u64);
        for c in 0..ncols {
            if !has_piv[c] {
                continue;
            }
            let mut pop = 0usize;
            let mut cols = [0usize; 3];
            for wi in 0..words {
                let mut w = piv_row[c][wi];
                while w != 0 {
                    if pop < 3 {
                        cols[pop] = (wi << 6) + w.trailing_zeros() as usize;
                    }
                    pop += 1;
                    if pop > 3 {
                        break;
                    }
                    w &= w - 1;
                }
                if pop > 3 {
                    break;
                }
            }
            if pop == 1 {
                let v = col_to_var[cols[0]];
                let forced = if piv_rhs[c] != 0 {
                    lit_pos(v)
                } else {
                    lit_neg(lit_pos(v))
                };
                if at_root && bb.publish_unit(forced) == crate::blackboard::PublishRes::GlobalUnsat
                {
                    return PropResult::Conflict;
                }
                self.work.tick(1);
                if trail.enqueue(forced).is_err() {
                    return PropResult::Conflict;
                }
            } else if pop == 2 && at_root {
                let va = col_to_var[cols[0]];
                let vb = col_to_var[cols[1]];
                let la = lit_pos(va);
                let lb = if piv_rhs[c] != 0 {
                    lit_neg(lit_pos(vb))
                } else {
                    lit_pos(vb)
                };
                if bb.publish_equiv(la, lb) == crate::blackboard::PublishRes::GlobalUnsat {
                    return PropResult::Conflict;
                }
            } else if pop == 3 && at_root {
                let mut vars = [0u32; 8];
                vars[0] = col_to_var[cols[0]] as u32;
                vars[1] = col_to_var[cols[1]] as u32;
                vars[2] = col_to_var[cols[2]] as u32;
                let cut = XorCut::canonical(vars, 3, piv_rhs[c]);
                self.work.tick(self.rows.len() as u64);
                let already_in_rows = self.rows.iter().any(|r| {
                    if r.vars.len() != 3 || r.rhs != cut.rhs {
                        return false;
                    }
                    let mut rv = [r.vars[0], r.vars[1], r.vars[2]];
                    rv.sort_unstable();
                    rv == [cut.vars[0], cut.vars[1], cut.vars[2]]
                });
                if !already_in_rows
                    && bb.publish_xor(cut) == crate::blackboard::PublishRes::GlobalUnsat
                {
                    return PropResult::Conflict;
                }
            }
        }

        if trail.len() > start_len {
            return PropResult::Enqueued;
        }

        // Check if EVERY unsatisfied CNF clause is covered by our XOR system -> immediate SAT!
        let num_clauses = cnf_offs.len().saturating_sub(1);
        let mut all_covered = true;
        let mut scanned = 0u64;
        for cid in 0..num_clauses {
            scanned += 1;
            if self.clause_covered[cid] {
                continue;
            }
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            let mut sat = false;
            for &l in &cnf_lit_slab[s..e] {
                scanned += 1;
                if trail.eval(l) > 0 {
                    sat = true;
                    break;
                }
            }
            if !sat {
                all_covered = false;
                break;
            }
        }
        self.work.tick(scanned);

        if all_covered {
            let mut model = trail.extract_model();
            self.work.tick(ncols as u64);
            // Free variables default to 0; pivot variables take `piv_rhs[c]` (since RREF has no other pivot bits).
            for c in 0..ncols {
                if has_piv[c] {
                    model[col_to_var[c]] = piv_rhs[c];
                }
            }
            return PropResult::SatModel(model);
        }

        PropResult::NoChange
    }
}

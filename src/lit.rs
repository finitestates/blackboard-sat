#![allow(dead_code)]
/// Literal encoding: `2 * var` for positive `+var`, `2 * var + 1` for negative `-var`.
/// Variables are 1-indexed (`1..=num_vars`); `0` is reserved as invalid/sentinel.
pub type Lit = u32;

/// Shared work-v12-a price for each inspected occurrence and first bitmap mark.
pub(crate) fn mark_active(lit: Lit, seen: &mut [bool], w: &mut crate::work::Work) -> bool {
    w.literal_reads += 1;
    w.word_ops += 2;
    let i = lit_var(lit);
    if seen[i] {
        return false;
    }
    seen[i] = true;
    w.bytes_copied += 1;
    w.word_ops += 1;
    true
}
pub const LIT_NONE: Lit = 0;

#[inline(always)]
pub fn lit_pos(var: usize) -> Lit {
    (var as u32) << 1
}

#[inline(always)]
pub fn lit_neg(lit: Lit) -> Lit {
    lit ^ 1
}

#[inline(always)]
pub fn lit_var(lit: Lit) -> usize {
    (lit >> 1) as usize
}

#[inline(always)]
pub fn lit_is_neg(lit: Lit) -> bool {
    (lit & 1) != 0
}

#[inline(always)]
pub fn lit_sign_i8(lit: Lit) -> i8 {
    if lit_is_neg(lit) {
        -1
    } else {
        1
    }
}

#[inline(always)]
pub fn lit_from_dimacs(signed: i32) -> Lit {
    debug_assert!(signed != 0);
    let v = signed.unsigned_abs() as usize;
    if signed > 0 {
        lit_pos(v)
    } else {
        lit_neg(lit_pos(v))
    }
}

#[inline(always)]
pub fn lit_to_dimacs(lit: Lit) -> i32 {
    let v = lit_var(lit) as i32;
    if lit_is_neg(lit) {
        -v
    } else {
        v
    }
}

#[inline(always)]
pub fn pack_bin(a: Lit, b: Lit) -> u64 {
    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
    ((lo as u64) << 32) | (hi as u64)
}

#[inline(always)]
pub fn unpack_bin(packed: u64) -> (Lit, Lit) {
    ((packed >> 32) as Lit, (packed & 0xFFFF_FFFF) as Lit)
}

/// Compact GF(2) XOR constraint over up to 8 variables: `x_0 ^ ... ^ x_{k-1} = rhs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct XorCut {
    pub vars: [u32; 8],
    pub k: u8,
    pub rhs: u8,
}

impl XorCut {
    pub fn canonical(mut vars: [u32; 8], mut k: usize, mut rhs: u8) -> Self {
        rhs &= 1;
        vars[..k].sort_unstable();
        // Cancel duplicate variables mod 2
        let mut out = 0usize;
        let mut i = 0usize;
        while i < k {
            if i + 1 < k && vars[i] == vars[i + 1] {
                i += 2;
            } else {
                vars[out] = vars[i];
                out += 1;
                i += 1;
            }
        }
        k = out;
        for slot in vars.iter_mut().skip(k) {
            *slot = 0;
        }
        Self {
            vars,
            k: k as u8,
            rhs,
        }
    }
}

/// Weighted cardinality stabbing plane: `sum_{(l, w)} w * [l is true] <= cap`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CardStab {
    pub terms: Vec<(Lit, u32)>,
    pub cap: u32,
}

/// Immutable parsed CNF formula stored in a flat O(L) literal slab.
#[derive(Clone, Debug)]
pub struct Formula {
    pub num_vars: usize,
    pub(crate) lit_slab: Vec<Lit>,
    pub(crate) clause_offs: Vec<u32>, // length = num_clauses + 1
    pub(crate) unit_lits: Vec<Lit>,
    pub unsat_on_load: bool,
}

impl Formula {
    pub fn num_clauses(&self) -> usize {
        self.clause_offs.len().saturating_sub(1)
    }

    pub fn input_lits(&self) -> usize {
        self.lit_slab.len() + self.unit_lits.len()
    }

    pub fn active_vars(&self) -> usize {
        let mut seen = vec![false; self.num_vars + 1];
        let mut count = 0usize;
        for &u in &self.unit_lits {
            let v = lit_var(u);
            if v < seen.len() && !seen[v] {
                seen[v] = true;
                count += 1;
            }
        }
        for &l in &self.lit_slab {
            let v = lit_var(l);
            if v < seen.len() && !seen[v] {
                seen[v] = true;
                count += 1;
            }
        }
        count
    }

    pub fn active_vars_metered(&self, w: &mut crate::work::Work) -> usize {
        let mut seen = vec![false; self.num_vars + 1];
        w.bytes_copied += seen.len() as u64;
        let mut count = 0usize;
        for &u in &self.unit_lits {
            if mark_active(u, &mut seen, w) {
                count += 1;
            }
        }
        for cid in 0..self.num_clauses() {
            w.clause_scans += 1;
            for &l in self.clause(cid) {
                if mark_active(l, &mut seen, w) {
                    count += 1;
                }
            }
        }
        count
    }

    #[inline]
    pub fn payload_bytes(&self) -> u64 {
        // Copy accounting depends on contents alone. Queue limits use allocation capacity.
        (std::mem::size_of_val(self.lit_slab.as_slice())
            + std::mem::size_of_val(self.clause_offs.as_slice())
            + std::mem::size_of_val(self.unit_lits.as_slice())) as u64
    }

    #[inline]
    pub fn approx_heap_bytes(&self) -> usize {
        self.lit_slab.capacity() * std::mem::size_of::<Lit>()
            + self.clause_offs.capacity() * std::mem::size_of::<u32>()
            + self.unit_lits.capacity() * std::mem::size_of::<Lit>()
    }

    pub fn to_dimacs(&self) -> String {
        let mut out = String::new();
        let empty_clause = usize::from(self.unsat_on_load);
        let total_clauses = self.unit_lits.len() + self.num_clauses() + empty_clause;
        out.push_str(&format!("p cnf {} {}\n", self.num_vars, total_clauses));
        if self.unsat_on_load {
            out.push_str("0\n");
        }
        for &u in &self.unit_lits {
            out.push_str(&format!("{} 0\n", lit_to_dimacs(u)));
        }
        for cid in 0..self.num_clauses() {
            for &l in self.clause(cid) {
                out.push_str(&format!("{} ", lit_to_dimacs(l)));
            }
            out.push_str("0\n");
        }
        out
    }

    /// Compacts active variables occurring in `unit_lits` or `clauses` onto dense IDs `1..=k`.
    /// Returns `(compacted_formula, local_to_global)` where `local_to_global[lv] = global_var`
    /// for `lv in 1..=k` (with `local_to_global[0] = 0`).
    pub fn compact_dense(&self) -> (Self, Vec<usize>) {
        let mut used = vec![false; self.num_vars + 1];
        for &u in &self.unit_lits {
            let v = lit_var(u);
            if v >= 1 && v <= self.num_vars {
                used[v] = true;
            }
        }
        for &l in &self.lit_slab {
            let v = lit_var(l);
            if v >= 1 && v <= self.num_vars {
                used[v] = true;
            }
        }
        let mut g2l = vec![0usize; self.num_vars + 1];
        let mut l2g = vec![0usize];
        for v in 1..=self.num_vars {
            if used[v] {
                g2l[v] = l2g.len();
                l2g.push(v);
            }
        }
        let remap_lit = |l: Lit| -> Lit {
            let lv = g2l[lit_var(l)];
            if lit_is_neg(l) {
                lit_neg(lit_pos(lv))
            } else {
                lit_pos(lv)
            }
        };
        let unit_lits: Vec<Lit> = self.unit_lits.iter().map(|&u| remap_lit(u)).collect();
        let lit_slab: Vec<Lit> = self.lit_slab.iter().map(|&l| remap_lit(l)).collect();
        let compacted = Self {
            num_vars: l2g.len() - 1,
            lit_slab,
            clause_offs: self.clause_offs.clone(),
            unit_lits,
            unsat_on_load: self.unsat_on_load,
        };
        (compacted, l2g)
    }

    #[inline]
    /// Escape hatch for serialization, diagnostics and independent test oracles.
    pub fn raw_parts(&self) -> (&[Lit], &[u32], &[Lit]) {
        (&self.lit_slab, &self.clause_offs, &self.unit_lits)
    }
    #[doc(hidden)]
    pub fn raw_reserve_for_test(&mut self, n: usize) {
        self.lit_slab.reserve_exact(n);
        self.unit_lits.reserve(n);
        self.clause_offs.reserve(n)
    }
    #[doc(hidden)]
    pub fn raw_units_for_test(&mut self, units: Vec<Lit>) {
        assert!(units
            .iter()
            .all(|&l| (1..=self.num_vars).contains(&lit_var(l))));
        self.unit_lits = units
    }
    pub fn raw_clause(&self, id: usize) -> &[Lit] {
        self.clause(id)
    }
    pub(crate) fn clause(&self, cid: usize) -> &[Lit] {
        let s = self.clause_offs[cid] as usize;
        let e = self.clause_offs[cid + 1] as usize;
        &self.lit_slab[s..e]
    }

    pub fn parse_dimacs(text: &str) -> Result<Self, String> {
        let mut num_vars = 0usize;
        let mut lit_slab: Vec<Lit> = Vec::new();
        let mut clause_offs: Vec<u32> = vec![0];
        let mut unit_lits: Vec<Lit> = Vec::new();
        let mut unsat_on_load = false;
        let mut cur: Vec<Lit> = Vec::new();

        for line in text.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('c') {
                continue;
            }
            if trimmed.starts_with('%') {
                break;
            }
            if trimmed.starts_with('p') {
                let parts: Vec<&str> = trimmed.split_whitespace().collect();
                if parts.len() >= 4 && parts[1] == "cnf" {
                    num_vars = parts[2].parse::<usize>().map_err(|e| e.to_string())?;
                }
                continue;
            }
            for tok in trimmed.split_whitespace() {
                let val: i32 = tok.parse().map_err(|e| format!("bad token '{tok}': {e}"))?;
                if val == 0 {
                    // Canonicalize clause: sort, dedup, check tautology
                    cur.sort_unstable();
                    cur.dedup();
                    let mut taut = false;
                    for w in cur.windows(2) {
                        if lit_var(w[0]) == lit_var(w[1]) && w[0] != w[1] {
                            taut = true;
                            break;
                        }
                    }
                    if !taut {
                        match cur.len() {
                            0 => unsat_on_load = true,
                            1 => unit_lits.push(cur[0]),
                            _ => {
                                lit_slab.extend_from_slice(&cur);
                                clause_offs.push(lit_slab.len() as u32);
                            }
                        }
                    }
                    cur.clear();
                } else {
                    let v = val.unsigned_abs() as usize;
                    if v > num_vars {
                        num_vars = v;
                    }
                    cur.push(lit_from_dimacs(val));
                }
            }
        }
        // Flush trailing clause if file omitted final 0
        if !cur.is_empty() {
            cur.sort_unstable();
            cur.dedup();
            let taut = cur
                .windows(2)
                .any(|w| lit_var(w[0]) == lit_var(w[1]) && w[0] != w[1]);
            if !taut {
                if cur.len() == 1 {
                    unit_lits.push(cur[0]);
                } else {
                    lit_slab.extend_from_slice(&cur);
                    clause_offs.push(lit_slab.len() as u32);
                }
            }
        }

        Ok(Self {
            num_vars,
            lit_slab,
            clause_offs,
            unit_lits,
            unsat_on_load,
        })
    }

    /// Independent O(L) model checker: `model[v] == 1` (true) or `0` (false).
    pub fn verify_model(&self, model: &[u8]) -> bool {
        if self.unsat_on_load || model.len() <= self.num_vars {
            return false;
        }
        for &u in &self.unit_lits {
            let v = lit_var(u);
            let val = model[v] != 0;
            if val == lit_is_neg(u) {
                return false;
            }
        }
        for cid in 0..self.num_clauses() {
            let mut sat = false;
            for &l in self.clause(cid) {
                let v = lit_var(l);
                let val = model[v] != 0;
                if val != lit_is_neg(l) {
                    sat = true;
                    break;
                }
            }
            if !sat {
                return false;
            }
        }
        true
    }
}

/// Reusable O(n + m + L) iterative Tarjan articulation-point detector over the bipartite
/// variable-clause incidence graph of `Formula`.
///
/// Strictly read-only on `Formula` (zero lookahead, zero mutable solver coupling), so it can
/// be owned independently inside both `SplitScratch` and `ReduceScratch` without breaching
/// the `reduce`/`split` firewall.
pub struct ArticulationScratch {
    head: Vec<u32>,
    to: Vec<u32>,
    next: Vec<u32>,
    var_deg: Vec<u32>,
    disc: Vec<u32>,
    low: Vec<u32>,
    sub_vars: Vec<u32>,
    detached_sum: Vec<u32>,
    detached_max: Vec<u32>,
    min_side: Vec<u32>,
    comp_vars: Vec<u32>,
    dfs: Vec<(u32, u32, u32)>,
}

impl ArticulationScratch {
    pub fn new(max_vars: usize) -> Self {
        Self {
            head: Vec::with_capacity(max_vars * 4 + 16),
            to: Vec::with_capacity(max_vars * 12 + 32),
            next: Vec::with_capacity(max_vars * 12 + 32),
            var_deg: vec![0u32; max_vars + 1],
            disc: Vec::with_capacity(max_vars * 4 + 16),
            low: Vec::with_capacity(max_vars * 4 + 16),
            sub_vars: Vec::with_capacity(max_vars * 4 + 16),
            detached_sum: vec![0u32; max_vars + 1],
            detached_max: vec![0u32; max_vars + 1],
            min_side: vec![0u32; max_vars + 1],
            comp_vars: Vec::with_capacity(max_vars + 1),
            dfs: Vec::with_capacity(max_vars * 2 + 16),
        }
    }

    #[inline]
    fn add_edge(&mut self, u: u32, v: u32) {
        let ui = u as usize;
        let idx = self.to.len() as u32;
        self.to.push(v);
        self.next.push(self.head[ui]);
        self.head[ui] = idx;
    }

    /// Computes `min_side[v]` for every variable `1..=f.num_vars` in O(n + m + L) time:
    /// `min_side[v] = (comp_vars - 1) - max_remaining_component_vars(G \ {v})`.
    /// `min_side[v] > 0` iff removing `v` disconnects its primal component into >= 2
    /// variable-containing subformulas, with at least `min_side[v]` variables outside the largest piece.
    pub fn compute_cut_balance(&mut self, f: &Formula, work: &mut crate::work::Work) -> &[u32] {
        let n = f.num_vars;
        let m = f.num_clauses();
        let total_nodes = n + m + 1;
        work.word_ops += 2;

        if self.var_deg.len() <= n {
            self.var_deg.resize(n + 1, 0);
            self.detached_sum.resize(n + 1, 0);
            self.detached_max.resize(n + 1, 0);
            self.min_side.resize(n + 1, 0);
        }
        self.var_deg[..=n].fill(0);
        self.detached_sum[..=n].fill(0);
        self.detached_max[..=n].fill(0);
        self.min_side[..=n].fill(0);
        work.bytes_copied += 16 * (n + 1) as u64;

        if n < 3 || m < 2 {
            return &self.min_side[..=n];
        }

        if self.head.len() < total_nodes {
            self.head.resize(total_nodes, u32::MAX);
            self.disc.resize(total_nodes, 0);
            self.low.resize(total_nodes, 0);
            self.sub_vars.resize(total_nodes, 0);
        }
        self.head[..total_nodes].fill(u32::MAX);
        self.disc[..total_nodes].fill(0);
        self.to.clear();
        self.next.clear();
        work.bytes_copied += 8 * total_nodes as u64;

        for cid in 0..m {
            let mut view = MeteredFormula::new(f, work);
            let mut cl = view.scan_clause(cid);
            let mut lits = [0u32; 8];
            let mut len = 0usize;
            let mut overflow: Vec<Lit> = Vec::new();
            for l in cl.iter() {
                if len < lits.len() {
                    lits[len] = l;
                } else {
                    if overflow.is_empty() {
                        overflow.extend_from_slice(&lits);
                    }
                    overflow.push(l);
                }
                len += 1;
            }
            if len < 2 {
                continue;
            }
            let c_node = (n + 1 + cid) as u32;
            let slice: &[Lit] = if overflow.is_empty() {
                &lits[..len]
            } else {
                &overflow
            };
            for &l in slice {
                let v = lit_var(l);
                work.word_ops += 2;
                if v >= 1 && v <= n {
                    let vu = v as u32;
                    self.var_deg[v] = self.var_deg[v].saturating_add(1);
                    self.add_edge(vu, c_node);
                    self.add_edge(c_node, vu);
                    work.bytes_copied += 16;
                }
            }
        }

        let n_u32 = n as u32;
        let mut timer = 0u32;

        for start_v in 1..=n {
            work.word_ops += 1;
            if self.var_deg[start_v] == 0 || self.disc[start_v] != 0 {
                continue;
            }
            let start = start_v as u32;
            self.comp_vars.clear();
            self.dfs.clear();

            timer += 1;
            self.disc[start_v] = timer;
            self.low[start_v] = timer;
            self.sub_vars[start_v] = 1;
            self.comp_vars.push(start);
            self.dfs.push((start, 0, self.head[start_v]));
            work.scc_vertices += 1;
            work.bytes_copied += 24;

            while let Some((u, parent, edge)) = self.dfs.pop() {
                if edge != u32::MAX {
                    self.dfs.push((u, parent, self.next[edge as usize]));
                    let w = self.to[edge as usize];
                    work.scc_edges += 1;
                    if w == parent {
                        continue;
                    }
                    let wi = w as usize;
                    if self.disc[wi] == 0 {
                        timer += 1;
                        self.disc[wi] = timer;
                        self.low[wi] = timer;
                        if w <= n_u32 {
                            self.sub_vars[wi] = 1;
                            self.comp_vars.push(w);
                        } else {
                            self.sub_vars[wi] = 0;
                        }
                        self.dfs.push((w, u, self.head[wi]));
                        work.scc_vertices += 1;
                        work.bytes_copied += 24;
                    } else if self.disc[wi] < self.low[u as usize] {
                        self.low[u as usize] = self.disc[wi];
                    }
                } else if parent != 0 {
                    work.word_ops += 3;
                    let ui = u as usize;
                    let pi = parent as usize;
                    let sv = self.sub_vars[ui];
                    self.sub_vars[pi] += sv;
                    if self.low[ui] < self.low[pi] {
                        self.low[pi] = self.low[ui];
                    }
                    if parent <= n_u32 && sv > 0 {
                        let detached = parent == start || self.low[ui] >= self.disc[pi];
                        if detached {
                            self.detached_sum[pi] += sv;
                            if sv > self.detached_max[pi] {
                                self.detached_max[pi] = sv;
                            }
                        }
                    }
                }
            }

            let comp_total = self.comp_vars.len() as u32;
            if comp_total >= 3 {
                for &vu in &self.comp_vars {
                    work.word_ops += 3;
                    let vi = vu as usize;
                    let dsum = self.detached_sum[vi];
                    if dsum > 0 {
                        let rem = (comp_total - 1).saturating_sub(dsum);
                        let max_c = self.detached_max[vi].max(rem);
                        self.min_side[vi] = (comp_total - 1).saturating_sub(max_c);
                    }
                }
            }
        }

        &self.min_side[..=n]
    }

    #[inline]
    pub fn min_side(&self, v: usize) -> u32 {
        self.min_side.get(v).copied().unwrap_or(0)
    }
}

/// A read capability. No raw clause or meter escapes this view.
pub struct MeteredFormula<'a> {
    formula: &'a Formula,
    work: &'a mut crate::work::Work,
}
pub struct MeteredClause<'a> {
    lits: &'a [Lit],
    work: &'a mut crate::work::Work,
}
impl<'a> MeteredFormula<'a> {
    pub fn new(formula: &'a Formula, work: &'a mut crate::work::Work) -> Self {
        Self { formula, work }
    }
    pub fn clause_len(&mut self, id: usize) -> usize {
        self.work.word_ops += 1;
        (self.formula.clause_offs[id + 1] - self.formula.clause_offs[id]) as usize
    }
    pub fn clause_jump(&mut self, id: usize) -> MeteredClause<'_> {
        self.work.clause_jumps += 1;
        MeteredClause { lits: self.formula.clause(id), work: self.work }
    }
    pub fn scan_clause(&mut self, id: usize) -> MeteredClause<'_> {
        self.work.clause_scans += 1;
        MeteredClause {
            lits: self.formula.clause(id),
            work: self.work,
        }
    }
    pub fn mark_active(&mut self, seen: &mut [bool]) {
        for &l in &self.formula.unit_lits {
            mark_active(l, seen, self.work);
        }
        for id in 0..self.formula.num_clauses() {
            let c = self.scan_clause(id);
            for &l in c.lits {
                mark_active(l, seen, c.work);
            }
        }
    }
    pub fn units(&mut self) -> MeteredClause<'_> {
        MeteredClause {
            lits: &self.formula.unit_lits,
            work: self.work,
        }
    }
    pub fn verify(&mut self, model: &[u8]) -> bool {
        self.work.word_ops += 2;
        if self.formula.unsat_on_load || model.len() <= self.formula.num_vars {
            return false;
        }
        for i in 0..self.formula.unit_lits.len() {
            let u = self.units().read(i);
            self.work.word_ops += 2;
            if (model[lit_var(u)] != 0) == lit_is_neg(u) {
                return false;
            }
        }
        for id in 0..self.formula.num_clauses() {
            let mut clause = self.scan_clause(id);
            let mut ok = false;
            for i in 0..clause.lits.len() {
                let l = clause.read(i);
                clause.work.word_ops += 2;
                if (model[lit_var(l)] != 0) != lit_is_neg(l) {
                    ok = true;
                    break;
                }
            }
            if !ok {
                return false;
            }
        }
        true
    }
}
impl MeteredClause<'_> {
    pub fn read(&mut self, i: usize) -> Lit {
        self.work.literal_reads += 1;
        self.lits[i]
    }
    pub fn iter(&mut self) -> impl Iterator<Item = Lit> + '_ {
        self.lits
            .iter()
            .copied()
            .inspect(|_| self.work.literal_reads += 1)
    }
}

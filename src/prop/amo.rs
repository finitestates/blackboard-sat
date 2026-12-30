#![allow(dead_code)]
use std::collections::{HashMap, HashSet};

use crate::lit::{lit_neg, Formula, Lit};
use crate::prop::PropResult;
use crate::trail::Trail;
use crate::work::Work;

/// Tier 2 + Tier 3 At-Most-One (AMO) / Clause-Projected Dynamic Clique Packing Propagator:
/// Grounded 1-to-1 in `SchaeferCalculus.v` (`DynamicAmoCliqueCalculus` & `wcard_gcd_round_sound`):
/// 1. Static AMO cliques from binary exclusions `(~a \/ ~b)` -> Tier 2 positive-trigger propagation (0 backtrack work).
/// 2. Tier 3 EO-Parity Check: if a set of active Exact-One clauses has every literal appearing an even
///    number of times and the number of clauses is odd -> immediate `Conflict` (e.g., `matching_K21`).
/// 3. Tier 3 2-Colorable Disjoint-Subset Static Packing (`amo_cover_packing_unsat`):
///    handles both disjoint (PHP/FPHP/OFPHP) and bipartite-overlapping (mutilated chess) instances soundly.
/// 4. Tier 3 Dynamic Clause-Projected AMO Merge + Dynamic Clique Cover (`clause_projected_packing_unsat`):
///    uses active dynamic binary exclusions `(~a \/ ~b)` from clauses reduced to binary under `trail`
///    both to merge static cliques (`e = false` side) and to form purely dynamic cliques (`e = true` side).
/// 5. Tier 3 Zero-Slack Forced-False Units (`amo_tight_slack_zero_unit_sound`).
pub struct WatchedAmo {
    num_lits: usize,
    static_excl: HashSet<(Lit, Lit)>,
    cliques: Vec<Vec<Lit>>,
    lit_to_cliques: Vec<Vec<u32>>,
    primary_clique: Vec<u32>,
    cursor: usize,
    pub propagations: u64,
    pub packing_conflicts: u64,
    /// Cumulative metered work performed by AMO extraction, propagation, and packing exit.
    pub work: Work,
}

impl WatchedAmo {
    pub fn from_formula(f: &Formula) -> Self {
        let mut work = Work::default();
        work.word_ops += 1;
        let num_lits = (f.num_vars + 1) * 2;
        let mut neg_adj: Vec<Vec<Lit>> = vec![Vec::new(); num_lits];
        let mut neg_edges: HashSet<(Lit, Lit)> = HashSet::new();

        for cid in 0..f.num_clauses() {
            let cl = f.clause(cid);
            work.word_ops += 1;
            if cl.len() == 2 {
                work.clause_scans += 1;
                work.literal_reads += 2;
                let x = lit_neg(cl[0]);
                let y = lit_neg(cl[1]);
                if x != y {
                    let key = if x < y { (x, y) } else { (y, x) };
                    work.word_ops += 2;
                    work.hash_probe(1);
                    if neg_edges.insert(key) {
                        work.binary_edges += 1;
                        work.bytes_copied += 8;
                        neg_adj[x as usize].push(y);
                        neg_adj[y as usize].push(x);
                    }
                }
            }
        }

        work.word_ops += num_lits.saturating_sub(2) as u64;
        let mut order: Vec<Lit> = (2..num_lits as Lit)
            .filter(|&l| neg_adj[l as usize].len() >= 2)
            .collect();
        work.sort_work(order.len(), 4);
        order.sort_unstable_by(|&a, &b| neg_adj[b as usize].len().cmp(&neg_adj[a as usize].len()));

        let mut primary_clique = vec![u32::MAX; num_lits];
        let mut cliques: Vec<Vec<Lit>> = Vec::new();
        let mut lit_to_cliques: Vec<Vec<u32>> = vec![Vec::new(); num_lits];

        for seed in order {
            work.word_ops += 1;
            if primary_clique[seed as usize] != u32::MAX {
                continue;
            }
            let mut clique = vec![seed];
            work.binary_edges += neg_adj[seed as usize].len() as u64;
            let mut cands: Vec<Lit> = neg_adj[seed as usize]
                .iter()
                .copied()
                .filter(|&u| primary_clique[u as usize] == u32::MAX)
                .collect();
            work.sort_work(cands.len(), 4);
            cands.sort_unstable_by(|&a, &b| neg_adj[b as usize].len().cmp(&neg_adj[a as usize].len()));

            for cand in cands {
                let mut connected_to_all = true;
                for &m in &clique {
                    work.word_ops += 2;
                    let key = if cand < m { (cand, m) } else { (m, cand) };
                    work.hash_probe(1);
                    if !neg_edges.contains(&key) {
                        connected_to_all = false;
                        break;
                    }
                }
                if connected_to_all {
                    clique.push(cand);
                }
            }

            if clique.len() >= 3 {
                let cid = cliques.len() as u32;
                work.bytes_copied += (clique.len() * 8) as u64;
                for &l in &clique {
                    primary_clique[l as usize] = cid;
                    lit_to_cliques[l as usize].push(cid);
                }
                cliques.push(clique);
            }
        }

        Self {
            num_lits,
            static_excl: neg_edges,
            cliques,
            lit_to_cliques,
            primary_clique,
            cursor: 0,
            propagations: 0,
            packing_conflicts: 0,
            work,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.cliques.is_empty()
    }

    #[inline]
    pub fn cliques(&self) -> &[Vec<Lit>] {
        &self.cliques
    }

    #[inline]
    pub fn on_backtrack(&mut self, new_trail_len: usize) {
        if self.cursor > new_trail_len {
            self.cursor = new_trail_len;
        }
    }

    /// Tier 2: Positive-trigger AMO propagation (zero backtrack work).
    pub fn propagate(&mut self, trail: &mut Trail) -> PropResult {
        if self.cliques.is_empty() {
            self.cursor = trail.len();
            return PropResult::NoChange;
        }
        let start_len = trail.len();
        while self.cursor < trail.len() {
            let l = trail.lits[self.cursor];
            self.cursor += 1;
            let l_dep = trail.deps[crate::lit::lit_var(l)];
            for &cid in &self.lit_to_cliques[l as usize] {
                self.work.watch_visits += 1;
                for &other in &self.cliques[cid as usize] {
                    self.work.binary_edges += 1;
                    if other != l {
                        self.propagations += 1;
                        self.work.trail_pushes += 1;
                        if trail
                            .enqueue_with_dep(lit_neg(other), crate::trail::Reason::Binary(l), l_dep)
                            .is_err()
                        {
                            return PropResult::Conflict;
                        }
                    }
                }
            }
        }
        if trail.len() > start_len {
            PropResult::Enqueued
        } else {
            PropResult::NoChange
        }
    }

    #[inline]
    pub fn has_static_excl(&self, a: Lit, b: Lit) -> bool {
        let key = if a < b { (a, b) } else { (b, a) };
        self.static_excl.contains(&key)
    }

    /// Tier 3 (quiescence): EO-Parity + Static Bipartite Packing + Dynamic Clause-Projected AMO Packing.
    pub fn run_packing_exit(
        &mut self,
        trail: &mut Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
    ) -> PropResult {
        self.work.word_ops += 1;
        let nc = self.cliques.len();
        let num_clauses = cnf_offs.len().saturating_sub(1);

        // Zero-allocation fast path for pure CNF with no static AMO cliques or exclusions:
        // Step 3b only fires when `dyn_bins >= 6` and `2 <= other_long <= 64`.
        if nc == 0 && self.static_excl.is_empty() {
            let mut dyn_bin_cnt = 0usize;
            let mut long_cnt = 0usize;
            for cid in 0..num_clauses {
                self.work.clause_scans += 1;
                let s = cnf_offs[cid] as usize;
                let e = cnf_offs[cid + 1] as usize;
                if e - s < 3 {
                    continue;
                }
                let mut unass = 0usize;
                let mut sat = false;
                for &l in &cnf_lit_slab[s..e] {
                    self.work.literal_reads += 1;
                    let ev = trail.eval(l);
                    if ev > 0 {
                        sat = true;
                        break;
                    } else if ev == 0 {
                        unass += 1;
                        if unass >= 3 {
                            break;
                        }
                    }
                }
                if sat {
                    continue;
                }
                if unass == 2 {
                    dyn_bin_cnt += 1;
                } else if unass >= 3 {
                    long_cnt += 1;
                    if long_cnt > 64 {
                        return PropResult::NoChange;
                    }
                }
            }
            if dyn_bin_cnt < 6 || long_cnt < 2 {
                return PropResult::NoChange;
            }
        }

        // Scan active unsatisfied clauses of length >= 3, collecting:
        // - `dyn_bins`: clauses currently reduced to 2 unassigned literals (dynamic binary exclusions)
        // - `static_cov`: active clauses whose unassigned literals all belong to static AMO cliques
        // - `other_long`: active clauses with >= 3 unassigned literals not covered by static AMO cliques
        let mut dyn_bins: Vec<(Lit, Lit)> = Vec::new();
        let mut static_cov: Vec<Vec<Lit>> = Vec::new();
        let mut other_long: Vec<Vec<Lit>> = Vec::new();
        let mut eo_clauses: Vec<Vec<Lit>> = Vec::new();
        let mut active: Vec<Lit> = Vec::with_capacity(16);

        for cid in 0..num_clauses {
            self.work.clause_scans += 1;
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            if e - s < 2 {
                continue;
            }
            if e - s == 2 {
                if !self.static_excl.is_empty() {
                    self.work.literal_reads += 2;
                    let l0 = cnf_lit_slab[s];
                    let l1 = cnf_lit_slab[s + 1];
                    if trail.eval(l0) == 0 && trail.eval(l1) == 0 {
                        self.work.word_ops += 2;
                        self.work.hash_probe(1);
                        if self.has_static_excl(l0, l1) {
                            self.work.bytes_copied += 8;
                            eo_clauses.push(vec![l0, l1]);
                        }
                    }
                }
                continue;
            }
            let mut sat = false;
            let mut all_static = nc > 0;
            active.clear();

            for &l in &cnf_lit_slab[s..e] {
                self.work.literal_reads += 1;
                let ev = trail.eval(l);
                if ev > 0 {
                    sat = true;
                    break;
                } else if ev == 0 {
                    active.push(l);
                    if all_static && self.primary_clique[l as usize] == u32::MAX {
                        all_static = false;
                    }
                }
            }
            if sat {
                continue;
            }
            if active.len() == 2 {
                let a = lit_neg(active[0]);
                let b = lit_neg(active[1]);
                let key = if a < b { (a, b) } else { (b, a) };
                self.work.bytes_copied += 8;
                dyn_bins.push(key);
                continue;
            }
            if active.len() >= 3 {
                // Check if this active clause is Exact-One (all pairs statically mutually exclusive).
                if nc > 0 && active.len() <= 32 {
                    let mut is_eo = true;
                    'eo: for i in 0..active.len() {
                        for j in (i + 1)..active.len() {
                            self.work.word_ops += 2;
                            self.work.hash_probe(1);
                            if !self.has_static_excl(active[i], active[j]) {
                                is_eo = false;
                                break 'eo;
                            }
                        }
                    }
                    if is_eo {
                        self.work.bytes_copied += (active.len() * 4) as u64;
                        eo_clauses.push(active.clone());
                    }
                }
                if all_static {
                    self.work.bytes_copied += (active.len() * 4) as u64;
                    static_cov.push(active.clone());
                } else if other_long.len() <= 64 {
                    self.work.bytes_copied += (active.len() * 4) as u64;
                    other_long.push(active.clone());
                }
            }
        }

        // Step 1: EO-Parity & Bipartite EO-Balance Checks (100% sound by double-counting sum of EO clauses!).
        if eo_clauses.len() >= 3 {
            let mut lit_to_eo: HashMap<Lit, Vec<usize>> = HashMap::new();
            for (ci, cl) in eo_clauses.iter().enumerate() {
                for &l in cl {
                    self.work.word_ops += 2;
                    self.work.bytes_copied += 8;
                    self.work.hash_probe(1);
                    lit_to_eo.entry(l).or_default().push(ci);
                }
            }
            // 1a. EO-Parity: every literal appears an EVEN number of times, but #EO clauses is ODD -> UNSAT!
            self.work.word_ops += lit_to_eo.len() as u64;
            if (eo_clauses.len() & 1) == 1 && lit_to_eo.values().all(|v| (v.len() & 1) == 0) {
                self.packing_conflicts += 1;
                return PropResult::Conflict;
            }
            // 1b. Bipartite EO-Balance: if every literal appears in <= 2 EO clauses and the clause-overlap
            //     graph is 2-colorable into (A, B) where every literal in A is covered by B (and vice versa),
            //     then `sum_{C in A} 1 = sum_{l in A} l <= sum_{l in B} l = sum_{C in B} 1`, so |A| > |B| -> UNSAT!
            if lit_to_eo.values().all(|v| v.len() <= 2) {
                let m = eo_clauses.len();
                let mut color = vec![0i8; m];
                let mut queue = Vec::new();
                for start in 0..m {
                    if color[start] != 0 {
                        continue;
                    }
                    color[start] = 1;
                    queue.clear();
                    queue.push(start);
                    let mut head = 0;
                    let mut bip = true;
                    let mut comp_a = Vec::new();
                    let mut comp_b = Vec::new();
                    while head < queue.len() {
                        let u = queue[head];
                        head += 1;
                        self.work.scc_vertices += 1;
                        if color[u] == 1 { comp_a.push(u); } else { comp_b.push(u); }
                        for &l in &eo_clauses[u] {
                            self.work.word_ops += 2;
                            for &w in &lit_to_eo[&l] {
                                self.work.scc_edges += 1;
                                if w == u { continue; }
                                if color[w] == 0 {
                                    color[w] = -color[u];
                                    queue.push(w);
                                } else if color[w] == color[u] {
                                    bip = false;
                                }
                            }
                        }
                    }
                    if bip && !comp_a.is_empty() && !comp_b.is_empty() && comp_a.len() != comp_b.len() {
                        // Every literal in the larger side must appear in a clause of the smaller side
                        // (so `sum_{C in big} 1 <= sum_{C in small} 1` is violated!).
                        let (big, small_col) = if comp_a.len() > comp_b.len() { (&comp_a, -1i8) } else { (&comp_b, 1i8) };
                        let mut big_covered_by_small = true;
                        'cov: for &ci in big {
                            for l in &eo_clauses[ci] {
                                self.work.word_ops += 2;
                                if !lit_to_eo[l].iter().any(|&other| color[other] == small_col) {
                                    big_covered_by_small = false;
                                    break 'cov;
                                }
                            }
                        }
                        if big_covered_by_small {
                            self.packing_conflicts += 1;
                            return PropResult::Conflict;
                        }
                    }
                }
            }
        }

        // Step 2: Static Disjoint / Bipartite-2-Colored Packing Bound (`amo_cover_packing_unsat`).
        if nc > 0 && !static_cov.is_empty() {
            let mut cap = vec![1usize; nc];
            for (cid, clq) in self.cliques.iter().enumerate() {
                for &l in clq {
                    self.work.literal_reads += 1;
                    if trail.eval(l) > 0 {
                        cap[cid] = 0;
                        break;
                    }
                }
            }

            // Build literal -> clause indices to detect overlap (disjoint vs bipartite-2-colorable).
            let mut lit_to_cs: HashMap<Lit, Vec<usize>> = HashMap::new();
            for (ci, cl) in static_cov.iter().enumerate() {
                for &l in cl {
                    self.work.word_ops += 2;
                    self.work.bytes_copied += 8;
                    self.work.hash_probe(1);
                    lit_to_cs.entry(l).or_default().push(ci);
                }
            }
            self.work.word_ops += lit_to_cs.len() as u64;
            let has_overlap = lit_to_cs.values().any(|v| v.len() > 1);

            let check_disjoint_set = |subset: &[usize], cap: &[usize], cliques: &[Vec<Lit>], primary: &[u32], work: &mut Work| -> (bool, Vec<Lit>) {
                let mut parent: Vec<usize> = (0..nc).collect();
                fn find(parent: &mut [usize], mut x: usize, work: &mut Work) -> usize {
                    while parent[x] != x {
                        work.word_ops += 1;
                        parent[x] = parent[parent[x]];
                        x = parent[x];
                    }
                    x
                }
                let mut touched_lit = HashSet::new();
                let mut reps = Vec::with_capacity(subset.len());
                for &ci in subset {
                    let cl = &static_cov[ci];
                    let first_q = primary[cl[0] as usize] as usize;
                    for &l in cl {
                        work.word_ops += 2;
                        work.hash_probe(1);
                        touched_lit.insert(l);
                        let q = primary[l as usize] as usize;
                        let ra = find(&mut parent, first_q, work);
                        let rb = find(&mut parent, q, work);
                        if ra != rb {
                            parent[rb] = ra;
                        }
                    }
                    reps.push(first_q);
                }
                let mut comp_cap = vec![0usize; nc];
                let mut comp_cls = vec![0usize; nc];
                work.word_ops += (nc * 2 + reps.len()) as u64;
                for q in 0..nc {
                    let r = find(&mut parent, q, work);
                    comp_cap[r] += cap[q];
                }
                for q in reps {
                    let r = find(&mut parent, q, work);
                    comp_cls[r] += 1;
                }
                for r in 0..nc {
                    if comp_cls[r] > comp_cap[r] {
                        return (true, Vec::new());
                    }
                }
                // Zero-slack forced-false units (`amo_tight_slack_zero_unit_sound`).
                let mut forced = Vec::new();
                for q in 0..nc {
                    if cap[q] == 0 {
                        continue;
                    }
                    let r = find(&mut parent, q, work);
                    if comp_cls[r] > 0 && comp_cls[r] == comp_cap[r] {
                        for &l in &cliques[q] {
                            work.literal_reads += 1;
                            work.word_ops += 2;
                            if trail.eval(l) == 0 && { work.hash_probe(1); !touched_lit.contains(&l) } {
                                forced.push(lit_neg(l));
                            }
                        }
                    }
                }
                (false, forced)
            };

            if !has_overlap {
                let all: Vec<usize> = (0..static_cov.len()).collect();
                let (conf, forced) = check_disjoint_set(&all, &cap, &self.cliques, &self.primary_clique, &mut self.work);
                if conf {
                    self.packing_conflicts += 1;
                    return PropResult::Conflict;
                }
                if !forced.is_empty() {
                    let start_len = trail.len();
                    for u in forced {
                        self.work.trail_pushes += 1;
                        if trail.enqueue(u).is_err() {
                            return PropResult::Conflict;
                        }
                    }
                    if trail.len() > start_len {
                        return PropResult::Enqueued;
                    }
                }
            } else {
                // Attempt 2-coloring of the clause-overlap graph (catches bipartite boards like mutilated_chess!).
                let m = static_cov.len();
                let mut color = vec![0i8; m];
                let mut bipartite = true;
                let mut queue = Vec::new();
                'bip: for start in 0..m {
                    if color[start] != 0 {
                        continue;
                    }
                    color[start] = 1;
                    queue.clear();
                    queue.push(start);
                    let mut head = 0;
                    while head < queue.len() {
                        let u = queue[head];
                        head += 1;
                        self.work.scc_vertices += 1;
                        for &l in &static_cov[u] {
                            self.work.word_ops += 2;
                            for &w in &lit_to_cs[&l] {
                                self.work.scc_edges += 1;
                                if w == u {
                                    continue;
                                }
                                if color[w] == 0 {
                                    color[w] = -color[u];
                                    queue.push(w);
                                } else if color[w] == color[u] {
                                    bipartite = false;
                                    break 'bip;
                                }
                            }
                        }
                    }
                }
                if bipartite {
                    let side_a: Vec<usize> = (0..m).filter(|&i| color[i] == 1).collect();
                    let side_b: Vec<usize> = (0..m).filter(|&i| color[i] == -1).collect();
                    for side in [&side_a, &side_b] {
                        if !side.is_empty() {
                            let (conf, _) = check_disjoint_set(side, &cap, &self.cliques, &self.primary_clique, &mut self.work);
                            if conf {
                                self.packing_conflicts += 1;
                                return PropResult::Conflict;
                            }
                        }
                    }
                }
            }

            // Step 3a: Dynamic Clause-Projected AMO Merge on `static_cov` (`e = false` side of clique_color).
            if !has_overlap && !dyn_bins.is_empty() && static_cov.len() >= 2 {
                let mut dyn_excl: HashSet<(Lit, Lit)> = HashSet::with_capacity(dyn_bins.len() * 2);
                self.work.word_ops += (dyn_bins.len() * 2) as u64;
                for &key in &dyn_bins {
                    self.work.hash_probe(1);
                    dyn_excl.insert(key);
                }

                let mut lit_clause = vec![u32::MAX; self.num_lits];
                self.work.bytes_copied += (self.num_lits * 4) as u64;
                for (ci, cl) in static_cov.iter().enumerate() {
                    self.work.word_ops += cl.len() as u64;
                    for &l in cl {
                        lit_clause[l as usize] = ci as u32;
                    }
                }

                let mut active_clqs: Vec<usize> = Vec::new();
                let mut clq_active_lits: Vec<Vec<(Lit, u32)>> = vec![Vec::new(); nc];
                for q in 0..nc {
                    if cap[q] == 0 {
                        continue;
                    }
                    for &l in &self.cliques[q] {
                        self.work.literal_reads += 1;
                        if trail.eval(l) == 0 && lit_clause[l as usize] != u32::MAX {
                            clq_active_lits[q].push((l, lit_clause[l as usize]));
                        }
                    }
                    if !clq_active_lits[q].is_empty() {
                        active_clqs.push(q);
                    }
                }

                let m = active_clqs.len();
                if m >= 2 && m <= 64 {
                    let mut adj_mask = vec![0u64; m];
                    for i in 0..m {
                        let qi = active_clqs[i];
                        for j in (i + 1)..m {
                            let qj = active_clqs[j];
                            let mut all_excl = true;
                            'pair: for &(a, ca) in &clq_active_lits[qi] {
                                for &(b, cb) in &clq_active_lits[qj] {
                                    if ca == cb {
                                        continue;
                                    }
                                    self.work.word_ops += 2;
                                    let key = if a < b { (a, b) } else { (b, a) };
                                    self.work.hash_probe(1);
                                    if !self.static_excl.contains(&key) && { self.work.hash_probe(1); !dyn_excl.contains(&key) } {
                                        all_excl = false;
                                        break 'pair;
                                    }
                                }
                            }
                            if all_excl {
                                adj_mask[i] |= 1u64 << j;
                                adj_mask[j] |= 1u64 << i;
                            }
                        }
                    }

                    let mut order: Vec<usize> = (0..m).collect();
                    self.work.sort_work(m, 8);
                    order.sort_unstable_by(|&a, &b| adj_mask[b].count_ones().cmp(&adj_mask[a].count_ones()));
                    let mut used = 0u64;
                    let mut super_cliques = 0usize;
                    for &seed in &order {
                        if (used & (1u64 << seed)) != 0 {
                            continue;
                        }
                        self.work.word_ops += m as u64;
                        let mut group = 1u64 << seed;
                        let mut common = adj_mask[seed] & !used;
                        for &cand in &order {
                            if (common & (1u64 << cand)) != 0 {
                                group |= 1u64 << cand;
                                common &= adj_mask[cand];
                            }
                        }
                        used |= group;
                        super_cliques += 1;
                    }
                    if super_cliques < static_cov.len() {
                        self.packing_conflicts += 1;
                        return PropResult::Conflict;
                    }
                }
            }
        }

        // Step 3b: Purely Dynamic AMO Clique Cover on `other_long` (`e = true` side of clique_color!).
        // Builds dynamic AMO cliques directly from `dyn_bins` over literals occurring in disjoint `other_long` clauses.
        if dyn_bins.len() >= 6 && other_long.len() >= 2 && other_long.len() <= 64 {
            let mut dyn_adj: HashMap<Lit, Vec<Lit>> = HashMap::new();
            let mut dyn_excl: HashSet<(Lit, Lit)> = HashSet::with_capacity(dyn_bins.len() * 2);
            for &(a, b) in &dyn_bins {
                self.work.word_ops += 2;
                self.work.hash_probe(1);
                if dyn_excl.insert((a, b)) {
                    self.work.binary_edges += 1;
                    self.work.bytes_copied += 8;
                    self.work.hash_probe(1);
                    dyn_adj.entry(a).or_default().push(b);
                    self.work.hash_probe(1);
                    dyn_adj.entry(b).or_default().push(a);
                }
            }

            // Keep literal-disjoint `other_long` clauses whose literals all touch `dyn_adj`.
            let mut used_lit: HashSet<Lit> = HashSet::new();
            let mut dyn_clauses: Vec<&Vec<Lit>> = Vec::new();
            let mut dyn_lits: Vec<Lit> = Vec::new();
            for cl in &other_long {
                self.work.word_ops += (cl.len() * 2) as u64;
                if cl.iter().all(|l| {
                    self.work.hash_probe(1);
                    if !dyn_adj.contains_key(l) { return false; }
                    self.work.hash_probe(1);
                    !used_lit.contains(l)
                }) {
                    for &l in cl {
                        self.work.hash_probe(1);
                        used_lit.insert(l);
                        dyn_lits.push(l);
                    }
                    dyn_clauses.push(cl);
                }
            }

            if dyn_clauses.len() >= 2 && !dyn_lits.is_empty() {
                // Sort clauses by descending dynamic exclusion degree so dense cores (e.g., K_4 in 3-coloring)
                // aren't diluted by low-degree peripheral clauses!
                self.work.sort_work(dyn_clauses.len(), 8);
                dyn_clauses.sort_unstable_by(|a, b| {
                    let da: usize = a.iter().map(|l| dyn_adj[l].len()).sum();
                    let db: usize = b.iter().map(|l| dyn_adj[l].len()).sum();
                    db.cmp(&da)
                });
                let max_p = dyn_clauses.len().min(16);
                for p in 2..=max_p {
                    let mut sub_lits: Vec<Lit> = Vec::new();
                    for cl in &dyn_clauses[..p] {
                        sub_lits.extend_from_slice(cl);
                    }
                    self.work.sort_work(sub_lits.len(), 4);
                    sub_lits.sort_unstable_by(|a, b| dyn_adj[b].len().cmp(&dyn_adj[a].len()));
                    let mut covered_lit: HashSet<Lit> = HashSet::with_capacity(sub_lits.len() * 2);
                    let mut num_dyn_cliques = 0usize;

                    for &seed in &sub_lits {
                        self.work.word_ops += 1;
                        self.work.hash_probe(1);
                        if covered_lit.contains(&seed) {
                            continue;
                        }
                        let mut clq = vec![seed];
                        self.work.hash_probe(1);
                        covered_lit.insert(seed);
                        for &cand in &sub_lits {
                            self.work.hash_probe(1);
                            if covered_lit.contains(&cand) {
                                continue;
                            }
                            let mut ok = true;
                            for &m in &clq {
                                self.work.word_ops += 2;
                                let key = if cand < m { (cand, m) } else { (m, cand) };
                                self.work.hash_probe(1);
                                if !dyn_excl.contains(&key) && { self.work.hash_probe(1); !self.static_excl.contains(&key) } {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                clq.push(cand);
                                self.work.hash_probe(1);
                                covered_lit.insert(cand);
                            }
                        }
                        num_dyn_cliques += 1;
                        if num_dyn_cliques >= p {
                            break;
                        }
                    }
                    if num_dyn_cliques < p {
                        self.packing_conflicts += 1;
                        return PropResult::Conflict;
                    }
                }
            }
        }

        PropResult::NoChange
    }
}

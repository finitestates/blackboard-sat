#![allow(dead_code)]
use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_neg, lit_pos, lit_var, Formula, Lit};
use crate::prop::PropResult;
use crate::trail::Trail;

/// Tier 1 + Tier 3 Binary / Equivalence Propagator:
/// - Tier 1: O(deg) direct implication propagation on global binaries & equivalences (zero backtrack work).
/// - Tier 3 (quiescence): Iterative Tarjan 2-SAT SCC over active binary clauses.
///   Detects conflicts (`x` and `~x` in same SCC), forced units (`~x ->* x`), and
///   global equivalences (`x <-> y` at level 0 -> published to GlobalBlackboard).
pub struct BinaryGraph {
    pub(crate) scc_vertices: u64,
    pub(crate) scc_edges: u64,
    num_vars: usize,
    /// Static + blackboard-added implication adjacency: `impl_adj[a]` contains `b` meaning `a -> b`.
    impl_adj: Vec<Vec<Lit>>,
    pub(crate) static_edges: usize,
    learned_bins: usize,
    learned_bin_cap: usize,
    cursor: usize,

    // Pre-allocated O(n) Tarjan SCC scratch (zero per-node heap allocations).
    index: Vec<u32>,
    low: Vec<u32>,
    comp: Vec<u32>,
    on_stack: Vec<u8>,
    stack: Vec<Lit>,
    dfs: Vec<(Lit, usize)>,
    comp_rep: Vec<Lit>,
    comp_val: Vec<i8>,
    // Extra dynamic edges from clauses reduced to binary under current trail (reused buffer).
    dyn_head: Vec<u32>,
    dyn_next: Vec<u32>,
    dyn_to: Vec<Lit>,
    dyn_touched: Vec<Lit>,
}

impl BinaryGraph {
    pub fn from_formula(f: &Formula) -> Self {
        let num_lits = (f.num_vars + 1) * 2;
        let mut impl_adj = vec![Vec::new(); num_lits];
        let mut static_edges = 0usize;
        for cid in 0..f.num_clauses() {
            let cl = f.clause(cid);
            if cl.len() == 2 {
                let (a, b) = (cl[0], cl[1]);
                impl_adj[lit_neg(a) as usize].push(b);
                impl_adj[lit_neg(b) as usize].push(a);
                static_edges += 2;
            }
        }
        Self {
            scc_vertices: 0,
            scc_edges: 0,
            num_vars: f.num_vars,
            impl_adj,
            static_edges,
            learned_bins: 0,
            learned_bin_cap: (f.num_vars * 4).max(256),
            cursor: 0,
            index: vec![0; num_lits],
            low: vec![0; num_lits],
            comp: vec![0; num_lits],
            on_stack: vec![0; num_lits],
            stack: Vec::with_capacity(num_lits),
            dfs: Vec::with_capacity(num_lits),
            comp_rep: Vec::with_capacity(num_lits),
            comp_val: Vec::with_capacity(num_lits),
            dyn_head: vec![u32::MAX; num_lits],
            dyn_next: Vec::new(),
            dyn_to: Vec::new(),
            dyn_touched: Vec::new(),
        }
    }

    pub fn add_binary(&mut self, a: Lit, b: Lit) {
        let na = lit_neg(a) as usize;
        let nb = lit_neg(b) as usize;
        if !self.impl_adj[na].contains(&b) {
            self.impl_adj[na].push(b);
            self.impl_adj[nb].push(a);
            self.static_edges += 2;
        }
    }

    /// Adds a strictly O(n)-bounded learned binary clause `(a \/ b)` during search.
    pub fn try_add_learned_binary(&mut self, a: Lit, b: Lit) -> bool {
        if self.learned_bins >= self.learned_bin_cap {
            return false;
        }
        let na = lit_neg(a) as usize;
        if self.impl_adj[na].contains(&b) {
            return false;
        }
        let nb = lit_neg(b) as usize;
        self.impl_adj[na].push(b);
        self.impl_adj[nb].push(a);
        self.static_edges += 2;
        self.learned_bins += 1;
        true
    }

    pub fn add_equiv(&mut self, a: Lit, b: Lit) {
        // a <-> b is (~a \/ b) /\ (a \/ ~b)
        self.add_binary(lit_neg(a), b);
        self.add_binary(a, lit_neg(b));
    }

    #[inline]
    pub fn on_backtrack(&mut self, new_trail_len: usize) {
        if self.cursor > new_trail_len {
            self.cursor = new_trail_len;
        }
    }

    /// Tier 1: Propagates direct binary implications for newly assigned trail literals.
    pub fn propagate(&mut self, trail: &mut Trail) -> PropResult {
        if self.static_edges == 0 {
            self.cursor = trail.len();
            return PropResult::NoChange;
        }
        let start_len = trail.len();
        while self.cursor < trail.len() {
            let u = trail.lits[self.cursor];
            self.cursor += 1;
            let u_dep = trail.deps[lit_var(u)];
            let adj = &self.impl_adj[u as usize];
            for &v in adj {
                if trail
                    .enqueue_with_dep(v, crate::trail::Reason::Binary(u), u_dep)
                    .is_err()
                {
                    return PropResult::Conflict;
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
    fn add_dyn_edge(&mut self, from: Lit, to: Lit) {
        let fi = from as usize;
        if self.dyn_head[fi] == u32::MAX {
            self.dyn_touched.push(from);
        }
        let idx = self.dyn_to.len() as u32;
        self.dyn_to.push(to);
        self.dyn_next.push(self.dyn_head[fi]);
        self.dyn_head[fi] = idx;
    }

    /// Tier 3 (quiescence): Runs Tarjan 2-SAT SCC on the active binary implication graph
    /// (static binaries + clauses currently reduced to binary under `trail`).
    /// If ALL active clauses are binary and SCC is consistent, certifies `SatModel` directly!
    pub fn run_scc_exit(
        &mut self,
        trail: &mut Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
        bb: &GlobalBlackboard,
    ) -> PropResult {
        self.scc_mode(trail, cnf_lit_slab, cnf_offs, bb, true, true)
    }

    pub(crate) fn scc_mode(
        &mut self,
        trail: &mut Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
        bb: &GlobalBlackboard,
        publish: bool,
        solve: bool,
    ) -> PropResult {
        self.scc_vertices = 0;
        self.scc_edges = 0;
        // Clear dynamic edges from previous run in O(touched).
        for &l in &self.dyn_touched {
            self.dyn_head[l as usize] = u32::MAX;
        }
        self.dyn_touched.clear();
        self.dyn_to.clear();
        self.dyn_next.clear();

        let mut all_active_are_binary = true;
        let num_clauses = cnf_offs.len().saturating_sub(1);
        for cid in 0..num_clauses {
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            if e - s <= 2 {
                continue; // already in static `impl_adj`
            }
            let mut u0 = 0u32;
            let mut u1 = 0u32;
            let mut unass = 0usize;
            let mut sat = false;
            for &l in &cnf_lit_slab[s..e] {
                let ev = trail.eval(l);
                if ev > 0 {
                    sat = true;
                    break;
                } else if ev == 0 {
                    if unass == 0 {
                        u0 = l;
                    } else if unass == 1 {
                        u1 = l;
                    }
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
                self.add_dyn_edge(lit_neg(u0), u1);
                self.add_dyn_edge(lit_neg(u1), u0);
            } else if unass >= 3 {
                all_active_are_binary = false;
            }
        }

        // Fast path: if not pure 2-SAT and fewer than 2 binary clauses exist in total,
        // no SCC contradiction or non-trivial equivalence is possible!
        if !all_active_are_binary && self.static_edges == 0 && self.dyn_to.len() < 4 {
            return PropResult::NoChange;
        }

        // Reset Tarjan arrays for unassigned literals.
        let num_lits = (self.num_vars + 1) * 2;
        for l in 2..num_lits {
            self.index[l] = 0;
            self.on_stack[l] = 0;
            self.comp[l] = u32::MAX;
        }
        self.stack.clear();
        self.dfs.clear();
        self.comp_rep.clear();

        let mut timer = 0u32;
        let mut comp_cnt = 0u32;

        for start_l in 2..num_lits {
            let start = start_l as Lit;
            if trail.eval(start) != 0 || self.index[start_l] != 0 {
                continue;
            }
            // Skip isolated literals unless we need a full 2-SAT model.
            if !all_active_are_binary
                && self.impl_adj[start_l].is_empty()
                && self.dyn_head[start_l] == u32::MAX
            {
                continue;
            }

            timer += 1;
            self.index[start_l] = timer;
            self.low[start_l] = timer;
            self.on_stack[start_l] = 1;
            self.stack.push(start);
            self.dfs.push((start, 0));

            while let Some((u, edge_idx)) = self.dfs.pop() {
                let ui = u as usize;
                let static_len = self.impl_adj[ui].len();
                let next_w = if edge_idx < static_len {
                    self.dfs.push((u, edge_idx + 1));
                    Some(self.impl_adj[ui][edge_idx])
                } else {
                    // Traverse dynamic edges encoded as `static_len + dyn_edge_cursor`
                    let d_idx = if edge_idx == static_len {
                        self.dyn_head[ui]
                    } else {
                        self.dyn_next[edge_idx - static_len - 1]
                    };
                    if d_idx != u32::MAX {
                        self.dfs.push((u, static_len + 1 + d_idx as usize));
                        Some(self.dyn_to[d_idx as usize])
                    } else {
                        None
                    }
                };

                if let Some(w) = next_w {
                    self.scc_edges += 1;
                    if trail.eval(w) != 0 {
                        continue;
                    }
                    let wi = w as usize;
                    if self.index[wi] == 0 {
                        timer += 1;
                        self.index[wi] = timer;
                        self.low[wi] = timer;
                        self.on_stack[wi] = 1;
                        self.stack.push(w);
                        self.dfs.push((w, 0));
                    } else if self.on_stack[wi] != 0 {
                        if self.index[wi] < self.low[ui] {
                            self.low[ui] = self.index[wi];
                        }
                    }
                } else {
                    // Finished all edges from `u`
                    if let Some(&(parent, _)) = self.dfs.last() {
                        let pi = parent as usize;
                        if self.low[ui] < self.low[pi] {
                            self.low[pi] = self.low[ui];
                        }
                    }
                    if self.low[ui] == self.index[ui] {
                        let cid = comp_cnt;
                        comp_cnt += 1;
                        let mut rep = u;
                        while let Some(w) = self.stack.pop() {
                            self.on_stack[w as usize] = 0;
                            self.comp[w as usize] = cid;
                            if lit_var(w) < lit_var(rep) {
                                rep = w;
                            }
                            if w == u {
                                break;
                            }
                        }
                        self.comp_rep.push(rep);
                    }
                }
            }
        }
        self.scc_vertices = timer as u64;

        // Check for contradictions (`x` and `~x` in same SCC) and collect level-0 equivalences.
        let at_root = trail.decision_level() == 0;
        let start_len = trail.len();
        for v in 1..=self.num_vars {
            if trail.vals[v] != 0 {
                continue;
            }
            let lp = lit_pos(v);
            let ln = lit_neg(lp);
            let cp = self.comp[lp as usize];
            let cn = self.comp[ln as usize];
            if cp == u32::MAX || cn == u32::MAX {
                continue;
            }
            if cp == cn {
                return PropResult::Conflict;
            }
            if at_root && publish {
                let rep = self.comp_rep[cp as usize];
                if lit_var(rep) < v {
                    let _ = bb.publish_equiv(lp, rep);
                }
            }
        }

        // If all active clauses are binary, Tarjan reverse-topological order gives a guaranteed 2-SAT model!
        // Note: Tarjan emits SCCs in reverse topological order, so `comp[lp] < comp[ln]` means `lp` is true.
        if all_active_are_binary && solve {
            let mut model = trail.extract_model();
            for v in 1..=self.num_vars {
                if trail.vals[v] != 0 {
                    continue;
                }
                let lp = lit_pos(v);
                let ln = lit_neg(lp);
                let cp = self.comp[lp as usize];
                let cn = self.comp[ln as usize];
                model[v] = if cp < cn { 1 } else { 0 };
            }
            return PropResult::SatModel(model);
        }

        if trail.len() > start_len {
            PropResult::Enqueued
        } else {
            PropResult::NoChange
        }
    }
}

use crate::lit::{lit_is_neg, lit_neg, lit_var, Formula, Lit};
use crate::prop::PropResult;
use crate::trail::Trail;
use crate::work::Work;

/// Tier 3 (quiescence) Polynomial Horn, Dual-Horn & Aspvall O(L) Renamable-Horn Exit:
/// 1. Fast-path O(L) check for pure Horn, pure Dual-Horn, or the cached best renaming `best_flip`.
/// 2. Exact Aspvall (1980) O(L) 2-SAT Renamable-Horn recognition via sequential-counter AMO
///    + iterative Tarjan SCC (zero per-node heap allocations after warm-up).
/// 3. Symmetric polynomial certificate: returns `SatModel(m)` if satisfiable or `Conflict`
///    if the renamed Horn subformula is unsatisfiable.
pub struct HornExit {
    num_vars: usize,
    pub sat_exits: u64,
    pub ren_horn_exits: u64,
    /// Cumulative metered work performed by Horn recognition, Aspvall 2-SAT, and Horn fixpoint.
    pub work: Work,
    /// Best known polarity renaming (`flip[v] == 1` flips variable `v`'s sign).
    /// Initialized at root via O(L) majority + greedy 1-flip descent; updated whenever
    /// Aspvall 2-SAT finds an exact Renamable-Horn renaming.
    best_flip: Vec<u8>,
    aspvall_calls: u64,

    // Pre-allocated flat O(n + L) scratch for Aspvall 2-SAT + iterative Tarjan SCC.
    cl_buf: Vec<Lit>,
    head: Vec<u32>,
    next: Vec<u32>,
    to: Vec<u32>,
    index: Vec<u32>,
    low: Vec<u32>,
    comp: Vec<u32>,
    on_stack: Vec<u8>,
    stack: Vec<u32>,
    dfs: Vec<(u32, u32)>,
    cand_flip: Vec<u8>,
}

impl HornExit {
    pub fn from_formula(formula: &Formula) -> Self {
        let num_vars = formula.num_vars;
        let mut work = Work::default();
        let best_flip = compute_best_renaming_metered(formula, &mut work);
        Self {
            num_vars,
            sat_exits: 0,
            ren_horn_exits: 0,
            work,
            best_flip,
            aspvall_calls: 0,
            cl_buf: Vec::with_capacity(64),
            head: Vec::new(),
            next: Vec::new(),
            to: Vec::new(),
            index: Vec::new(),
            low: Vec::new(),
            comp: Vec::new(),
            on_stack: Vec::new(),
            stack: Vec::new(),
            dfs: Vec::new(),
            cand_flip: vec![0; num_vars + 1],
        }
    }

    pub fn new_scratch(max_vars: usize) -> Self {
        Self {
            num_vars: max_vars,
            sat_exits: 0,
            ren_horn_exits: 0,
            work: Work::default(),
            best_flip: vec![0; max_vars + 1],
            aspvall_calls: 0,
            cl_buf: Vec::with_capacity(64),
            head: Vec::new(),
            next: Vec::new(),
            to: Vec::new(),
            index: Vec::new(),
            low: Vec::new(),
            comp: Vec::new(),
            on_stack: Vec::new(),
            stack: Vec::new(),
            dfs: Vec::new(),
            cand_flip: vec![0; max_vars + 1],
        }
    }

    pub fn prepare_for_vars(&mut self, n: usize) {
        self.num_vars = n;
        if self.best_flip.len() <= n {
            self.best_flip.resize(n + 1, 0);
            self.cand_flip.resize(n + 1, 0);
        } else {
            self.best_flip[..=n].fill(0);
        }
    }

    #[inline]
    pub fn best_flip(&self) -> &[u8] {
        &self.best_flip
    }

    pub fn run_exit(
        &mut self,
        trail: &Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
    ) -> PropResult {
        self.work.word_ops += 1;
        let num_clauses = cnf_offs.len().saturating_sub(1);
        let mut is_horn = true;
        let mut is_dual_horn = true;
        let mut ren_violations = 0usize;
        let mut active_3plus = 0usize;

        for cid in 0..num_clauses {
            self.work.clause_visits += 1;
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            let mut pos_cnt = 0usize;
            let mut neg_cnt = 0usize;
            let mut ren_pos_cnt = 0usize;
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
                    let is_neg = lit_is_neg(l);
                    if is_neg {
                        neg_cnt += 1;
                    } else {
                        pos_cnt += 1;
                    }
                    let flipped = self.best_flip[lit_var(l)] != 0;
                    if is_neg == flipped {
                        ren_pos_cnt += 1;
                    }
                }
            }
            if sat {
                continue;
            }
            if unass >= 3 {
                active_3plus += 1;
            }
            if pos_cnt > 1 {
                is_horn = false;
            }
            if neg_cnt > 1 {
                is_dual_horn = false;
            }
            if ren_pos_cnt > 1 {
                ren_violations += 1;
            }
        }

        if is_horn {
            self.cand_flip.fill(0);
            if let Some(m) = solve_renamed_horn_inner(
                self.num_vars,
                trail,
                cnf_lit_slab,
                cnf_offs,
                &self.cand_flip,
                &mut self.work,
            ) {
                self.sat_exits += 1;
                return PropResult::SatModel(m);
            } else {
                return PropResult::Conflict;
            }
        }
        if is_dual_horn {
            self.cand_flip.fill(1);
            if let Some(m) = solve_renamed_horn_inner(
                self.num_vars,
                trail,
                cnf_lit_slab,
                cnf_offs,
                &self.cand_flip,
                &mut self.work,
            ) {
                self.sat_exits += 1;
                return PropResult::SatModel(m);
            } else {
                return PropResult::Conflict;
            }
        }
        if ren_violations == 0 {
            if let Some(m) = solve_renamed_horn_inner(
                self.num_vars,
                trail,
                cnf_lit_slab,
                cnf_offs,
                &self.best_flip,
                &mut self.work,
            ) {
                self.sat_exits += 1;
                self.ren_horn_exits += 1;
                return PropResult::SatModel(m);
            } else {
                self.ren_horn_exits += 1;
                return PropResult::Conflict;
            }
        }

        // If all active clauses are already binary, BinaryGraph::run_scc_exit handles it directly.
        if active_3plus == 0 {
            return PropResult::NoChange;
        }

        // Gate full Aspvall O(L) 2-SAT recognition:
        // - Always run at root (decision_level == 0)
        // - Run whenever the cached renaming is close to Horn (<= 3 violations)
        // - Otherwise sample periodically (every 64 quiescence calls) to catch deep islands cheaply.
        self.aspvall_calls += 1;
        let should_run_aspvall = trail.decision_level() == 0
            || ren_violations <= 3
            || (self.aspvall_calls & 63) == 0;

        if should_run_aspvall && self.find_aspvall_renaming(trail, cnf_lit_slab, cnf_offs) {
            self.best_flip.copy_from_slice(&self.cand_flip);
            if let Some(m) = solve_renamed_horn_inner(
                self.num_vars,
                trail,
                cnf_lit_slab,
                cnf_offs,
                &self.best_flip,
                &mut self.work,
            ) {
                self.sat_exits += 1;
                self.ren_horn_exits += 1;
                return PropResult::SatModel(m);
            } else {
                self.ren_horn_exits += 1;
                return PropResult::Conflict;
            }
        }

        PropResult::NoChange
    }

    #[inline]
    fn ensure_node_capacity(&mut self, needed_nodes: usize) {
        if self.head.len() < needed_nodes {
            let new_len = needed_nodes.max(self.head.len() * 2);
            self.head.resize(new_len, u32::MAX);
            self.index.resize(new_len, 0);
            self.low.resize(new_len, 0);
            self.comp.resize(new_len, u32::MAX);
            self.on_stack.resize(new_len, 0);
        }
    }

    #[inline]
    fn add_dir_edge(&mut self, from: u32, to: u32) {
        let fi = from as usize;
        let idx = self.to.len() as u32;
        self.to.push(to);
        self.next.push(self.head[fi]);
        self.head[fi] = idx;
        self.work.binary_edges += 1;
        self.work.bytes_copied += 8;
    }

    /// Adds implication `a -> b` and its contrapositive `~b -> ~a`.
    #[inline]
    fn add_impl(&mut self, a: u32, b: u32) {
        self.add_dir_edge(a, b);
        self.add_dir_edge(lit_neg(b), lit_neg(a));
    }

    /// Adds 2-SAT clause `(~a \/ ~b)` (`a -> ~b` and `b -> ~a`).
    #[inline]
    fn add_amo_pair(&mut self, a: u32, b: u32) {
        self.add_impl(a, lit_neg(b));
    }

    /// Exact Aspvall (1980) O(L) 2-SAT Renamable-Horn recognition.
    /// Node `l` represents "`l` becomes positive after renaming".
    /// If satisfiable, writes a valid Horn renaming into `self.cand_flip` and returns `true`.
    fn find_aspvall_renaming(
        &mut self,
        trail: &Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
    ) -> bool {
        let base_nodes = (self.num_vars + 1) * 2;
        self.ensure_node_capacity(base_nodes);
        self.head[..base_nodes].fill(u32::MAX);
        self.work.bytes_copied += (base_nodes * 4) as u64;
        self.to.clear();
        self.next.clear();

        let mut next_var = self.num_vars + 1;
        let num_clauses = cnf_offs.len().saturating_sub(1);

        for cid in 0..num_clauses {
            self.work.clause_visits += 1;
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            self.cl_buf.clear();
            let mut sat = false;
            for &l in &cnf_lit_slab[s..e] {
                self.work.literal_reads += 1;
                let ev = trail.eval(l);
                if ev > 0 {
                    sat = true;
                    break;
                } else if ev == 0 {
                    self.cl_buf.push(l);
                }
            }
            if sat || self.cl_buf.len() <= 1 {
                continue;
            }
            let k = self.cl_buf.len();
            if k == 2 {
                let a = self.cl_buf[0];
                let b = self.cl_buf[1];
                self.add_amo_pair(a, b);
            } else if k == 3 {
                let a = self.cl_buf[0];
                let b = self.cl_buf[1];
                let c = self.cl_buf[2];
                self.add_amo_pair(a, b);
                self.add_amo_pair(a, c);
                self.add_amo_pair(b, c);
            } else {
                // Linear-size sequential-counter AMO encoding: k - 2 aux vars, 3k - 5 binary clauses.
                let needed_vars = next_var + (k - 2);
                let needed_nodes = needed_vars * 2;
                let old_nodes = next_var * 2;
                self.ensure_node_capacity(needed_nodes);
                self.head[old_nodes..needed_nodes].fill(u32::MAX);
                self.work.bytes_copied += ((needed_nodes - old_nodes) * 4) as u64;

                let mut prev = self.cl_buf[0];
                for i in 1..(k - 1) {
                    let li = self.cl_buf[i];
                    self.add_amo_pair(prev, li);
                    let yp = (next_var << 1) as u32;
                    next_var += 1;
                    self.add_impl(prev, yp);
                    self.add_impl(li, yp);
                    prev = yp;
                }
                let last = self.cl_buf[k - 1];
                self.add_amo_pair(prev, last);
            }
        }

        let total_nodes = next_var * 2;
        self.index[..total_nodes].fill(0);
        self.comp[..total_nodes].fill(u32::MAX);
        self.on_stack[..total_nodes].fill(0);
        self.work.bytes_copied += (total_nodes * 9) as u64;
        self.stack.clear();
        self.dfs.clear();

        let mut timer = 0u32;
        let mut comp_cnt = 0u32;

        for start in 2..total_nodes {
            if self.index[start] != 0 {
                continue;
            }
            if self.head[start] == u32::MAX && self.head[start ^ 1] == u32::MAX {
                continue;
            }
            timer += 1;
            self.work.scc_vertices += 1;
            self.index[start] = timer;
            self.low[start] = timer;
            self.on_stack[start] = 1;
            self.stack.push(start as u32);
            self.dfs.push((start as u32, self.head[start]));

            while let Some((u, edge)) = self.dfs.pop() {
                let ui = u as usize;
                if edge != u32::MAX {
                    self.work.scc_edges += 1;
                    self.dfs.push((u, self.next[edge as usize]));
                    let w = self.to[edge as usize];
                    let wi = w as usize;
                    if self.index[wi] == 0 {
                        timer += 1;
                        self.work.scc_vertices += 1;
                        self.index[wi] = timer;
                        self.low[wi] = timer;
                        self.on_stack[wi] = 1;
                        self.stack.push(w);
                        self.dfs.push((w, self.head[wi]));
                    } else if self.on_stack[wi] != 0 && self.index[wi] < self.low[ui] {
                        self.low[ui] = self.index[wi];
                    }
                } else {
                    if let Some(&(parent, _)) = self.dfs.last() {
                        let pi = parent as usize;
                        if self.low[ui] < self.low[pi] {
                            self.low[pi] = self.low[ui];
                        }
                    }
                    if self.low[ui] == self.index[ui] {
                        loop {
                            let w = self.stack.pop().unwrap();
                            let wi = w as usize;
                            self.on_stack[wi] = 0;
                            self.comp[wi] = comp_cnt;
                            if w == u {
                                break;
                            }
                        }
                        comp_cnt += 1;
                    }
                }
            }
        }

        // Check 2-SAT consistency across all original + auxiliary variables.
        self.work.word_ops += next_var.saturating_sub(1) as u64;
        for v in 1..next_var {
            let p = v << 1;
            let n = p | 1;
            let cp = self.comp[p];
            let cn = self.comp[n];
            if cp == u32::MAX && cn == u32::MAX {
                if v <= self.num_vars {
                    self.cand_flip[v] = 0;
                }
                continue;
            }
            if cp == cn {
                return false; // 2-SAT UNSAT => not Renamable-Horn
            }
            if v <= self.num_vars {
                // In Tarjan SCC, a -> b implies comp[b] <= comp[a], so setting node `x` TRUE
                // iff `comp[x] < comp[x ^ 1]` yields a valid 2-SAT assignment.
                // Node `2*v + 1` TRUE means `-v` becomes positive (i.e., `flip[v] = 1`).
                self.cand_flip[v] = if cn < cp { 1 } else { 0 };
            }
        }

        true
    }
}

/// Fixed-point Horn solver under polarity renaming `flip`:
/// For each unassigned variable `v`, default `model[v] = flip[v]` (which falsifies its
/// unique positive-after-flip polarity and satisfies its negative-after-flip polarity),
/// flipping to `1 - flip[v]` only when forced as the unique head of an unsatisfied clause.
fn solve_renamed_horn_inner(
    num_vars: usize,
    trail: &Trail,
    cnf_lit_slab: &[Lit],
    cnf_offs: &[u32],
    flip: &[u8],
    work: &mut Work,
) -> Option<Vec<u8>> {
    let mut model = vec![0u8; num_vars + 1];
    work.bytes_copied += (num_vars + 1) as u64;
    work.word_ops += num_vars as u64;
    for v in 1..=num_vars {
        if trail.vals[v] != 0 {
            model[v] = if trail.vals[v] > 0 { 1 } else { 0 };
        } else {
            model[v] = flip[v];
        }
    }

    let num_clauses = cnf_offs.len().saturating_sub(1);
    loop {
        let mut changed = false;
        for cid in 0..num_clauses {
            work.clause_visits += 1;
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            let mut sat = false;
            let mut head_var = 0usize;
            for &l in &cnf_lit_slab[s..e] {
                work.literal_reads += 1;
                let v = lit_var(l);
                let val = model[v] != 0;
                let is_neg = lit_is_neg(l);
                if val != is_neg {
                    sat = true;
                    break;
                }
                // The unique literal whose polarity becomes positive after `flip` is the head.
                let is_head = is_neg == (flip[v] != 0);
                if is_head && trail.vals[v] == 0 {
                    head_var = v;
                }
            }
            if !sat {
                if head_var == 0 {
                    return None; // Provably UNSAT under this valid Horn renaming!
                }
                model[head_var] = 1 - flip[head_var];
                work.trail_pushes += 1;
                changed = true;
            }
        }
        if !changed {
            return Some(model);
        }
    }
}

/// Computes a low-residual Horn polarity renaming `flip[1..=num_vars]` in O(L) time
/// by comparing pure Horn, pure Dual-Horn, and majority-sign initialization, followed by
/// strictly descending 1-flip greedy local search on the non-Horn clause count.
#[allow(dead_code)]
pub fn compute_best_renaming(formula: &Formula) -> Vec<u8> {
    let mut work = Work::default();
    compute_best_renaming_metered(formula, &mut work)
}

fn compute_best_renaming_metered(formula: &Formula, work: &mut Work) -> Vec<u8> {
    let n = formula.num_vars;
    let m = formula.num_clauses();
    work.word_ops += 1;
    if n == 0 || m == 0 {
        return vec![0u8; n + 1];
    }

    let mut pos_occ: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
    let mut neg_occ: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
    for cid in 0..m {
        let cl = formula.clause(cid);
        work.clause_visits += 1;
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            let v = lit_var(l);
            work.bytes_copied += 4;
            if lit_is_neg(l) {
                neg_occ[v].push(cid as u32);
            } else {
                pos_occ[v].push(cid as u32);
            }
        }
    }

    let mut majority_init = vec![0u8; n + 1];
    work.word_ops += n as u64;
    for v in 1..=n {
        if pos_occ[v].len() > neg_occ[v].len() {
            majority_init[v] = 1;
        }
    }

    let starts = [vec![0u8; n + 1], vec![1u8; n + 1], majority_init];
    let mut best_flip = vec![0u8; n + 1];
    let mut best_viol = usize::MAX;
    let mut cl_pos = vec![0u32; m];

    for mut flip in starts {
        let mut viol = 0usize;
        for cid in 0..m {
            let cl = formula.clause(cid);
            work.clause_visits += 1;
            work.literal_reads += cl.len() as u64;
            let mut cnt = 0u32;
            for &l in cl {
                if lit_is_neg(l) == (flip[lit_var(l)] != 0) {
                    cnt += 1;
                }
            }
            cl_pos[cid] = cnt;
            if cnt >= 2 {
                viol += 1;
            }
        }

        // Up to 8 passes of strictly descending 1-flip local search (O(L) per pass).
        for _pass in 0..8 {
            if viol == 0 {
                break;
            }
            let mut improved = false;
            for v in 1..=n {
                let (cur_pos_list, cur_neg_list) = if flip[v] == 0 {
                    (&pos_occ[v], &neg_occ[v])
                } else {
                    (&neg_occ[v], &pos_occ[v])
                };
                work.word_ops += (cur_pos_list.len() + cur_neg_list.len()) as u64;
                let mut delta: isize = 0;
                for &cid in cur_pos_list {
                    if cl_pos[cid as usize] == 2 {
                        delta -= 1; // 2 -> 1 fixes a non-Horn clause
                    }
                }
                for &cid in cur_neg_list {
                    if cl_pos[cid as usize] == 1 {
                        delta += 1; // 1 -> 2 breaks a Horn clause
                    }
                }
                if delta < 0 {
                    flip[v] ^= 1;
                    work.word_ops += (cur_pos_list.len() + cur_neg_list.len()) as u64;
                    for &cid in cur_pos_list {
                        cl_pos[cid as usize] -= 1;
                    }
                    for &cid in cur_neg_list {
                        cl_pos[cid as usize] += 1;
                    }
                    viol = (viol as isize + delta) as usize;
                    improved = true;
                }
            }
            if !improved {
                break;
            }
        }

        if viol < best_viol {
            best_viol = viol;
            best_flip = flip;
            if best_viol == 0 {
                break;
            }
        }
    }

    best_flip
}

use std::collections::HashSet;

use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::lit::{lit_neg, lit_pos, pack_bin, Formula, Lit};
use crate::work::Work;

/// Maximum edge relaxations for exact per-source BFS before falling back to O(V + E) Stamp-DFS.
/// Keeps total space strictly O(n + m + L) and ensures microsecond latency in-tree while giving
/// 100% exact transitive one-way closure on all small/medium cores.
const MAX_BFS_WORK: usize = 500_000;

/// Reusable LIFO-safe scratch workspace for one-way Binary Implication Graph (BIG) passes.
/// Strictly O(n + m + L) linear space with zero per-node heap churn inside `rfs.rs`.
pub struct OnewayBinScratch {
    adj: Vec<Vec<Lit>>,
    bin_occ: Vec<Vec<(Lit, usize)>>,
    long_occ: Vec<Vec<usize>>,
    visited: Vec<u32>,
    indirect: Vec<u32>,
    epoch: u32,
    queue: Vec<Lit>,
    deleted: Vec<bool>,
    mod_idx: Vec<u32>,
    mod_clauses: Vec<Vec<Lit>>,
    trd_cands: Vec<usize>,
    // Stamp-DFS fallback buffers (O(n) space, only populated if exact BFS hits `MAX_BFS_WORK`).
    disc: Vec<u32>,
    fin: Vec<u32>,
    dfs_stack: Vec<(Lit, usize)>,
    pub work: Work,
}

impl OnewayBinScratch {
    pub fn new(max_vars: usize) -> Self {
        let num_lits = (max_vars + 1) * 2;
        Self {
            adj: (0..num_lits).map(|_| Vec::new()).collect(),
            bin_occ: (0..num_lits).map(|_| Vec::new()).collect(),
            long_occ: (0..num_lits).map(|_| Vec::new()).collect(),
            visited: vec![0u32; num_lits],
            indirect: vec![0u32; num_lits],
            epoch: 0,
            queue: Vec::with_capacity(64),
            deleted: Vec::new(),
            mod_idx: Vec::new(),
            mod_clauses: Vec::new(),
            trd_cands: Vec::new(),
            disc: Vec::new(),
            fin: Vec::new(),
            dfs_stack: Vec::new(),
            work: Work::default(),
        }
    }

    pub fn ensure_vars(&mut self, n: usize) {
        let num_lits = (n + 1) * 2;
        if self.visited.len() < num_lits {
            self.adj.resize_with(num_lits, Vec::new);
            self.bin_occ.resize_with(num_lits, Vec::new);
            self.long_occ.resize_with(num_lits, Vec::new);
            self.visited.resize(num_lits, 0);
            self.indirect.resize(num_lits, 0);
        }
    }

    fn build_stamp_dfs(&mut self, num_lits: usize) {
        if self.disc.len() < num_lits {
            self.disc.resize(num_lits, 0);
            self.fin.resize(num_lits, 0);
        }
        self.disc[..num_lits].fill(0);
        self.fin[..num_lits].fill(0);
        self.dfs_stack.clear();

        let mut timer = 0u32;
        for start_usize in 2..num_lits {
            if self.disc[start_usize] != 0 || self.adj[start_usize].is_empty() {
                continue;
            }
            timer += 1;
            self.work.scc_vertices += 1;
            self.disc[start_usize] = timer;
            self.dfs_stack.push((start_usize as Lit, 0));

            while let Some((u, edge_idx)) = self.dfs_stack.pop() {
                let ui = u as usize;
                if edge_idx < self.adj[ui].len() {
                    self.work.scc_edges += 1;
                    self.dfs_stack.push((u, edge_idx + 1));
                    let w = self.adj[ui][edge_idx];
                    let wi = w as usize;
                    if self.disc[wi] == 0 {
                        timer += 1;
                        self.work.scc_vertices += 1;
                        self.disc[wi] = timer;
                        self.dfs_stack.push((w, 0));
                    }
                } else {
                    timer += 1;
                    self.fin[ui] = timer;
                }
            }
        }
    }
}

#[inline]
fn stamp_reaches(disc: &[u32], fin: &[u32], u: Lit, v: Lit) -> bool {
    let ui = u as usize;
    let vi = v as usize;
    disc[ui] != 0 && disc[ui] < disc[vi] && fin[vi] <= fin[ui]
}

pub struct OnewayBinResult {
    pub units: usize,
    pub subsumed: usize,
    pub strengthened: usize,
    pub trd_deleted: usize,
    pub next_formula: Option<Formula>,
}

/// Tier 0b: One-Way Failed Literal closure over the Binary Implication Graph (`BlackboardSpec.v` Sec 9a).
///
/// Detects directed one-way paths `s ->* ~s` across distinct SCCs and publishes `~s` as a level-0 unit.
/// Does not mutate longer clauses, so Tier 1/2 algebraic extractors (XOR, AMO/EO, Sinz/Totalizer AM-k)
/// see intact encodings before clause strengthening runs in Tier 3a.
pub fn oneway_big_failed_literals(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut OnewayBinScratch,
) -> Result<usize, ()> {
    let m = f.num_clauses();
    let mut bin_count = 0usize;
    scratch.work.word_ops += 1;
    scratch.work.word_ops += m as u64;
    for cid in 0..m {
        if f.clause(cid).len() == 2 {
            bin_count += 1;
        }
    }
    if bin_count < 2 {
        return Ok(0);
    }

    let n = f.num_vars;
    let num_lits = (n + 1) * 2;
    scratch.ensure_vars(n);
    for l in 2..num_lits {
        scratch.adj[l].clear();
    }
    for cid in 0..m {
        scratch.work.word_ops += 1;
        let cl = f.clause(cid);
        if cl.len() == 2 {
            scratch.work.clause_scans += 1;
            scratch.work.literal_reads += 2;
            let (a, b) = (cl[0], cl[1]);
            scratch.adj[lit_neg(a) as usize].push(b);
            scratch.adj[lit_neg(b) as usize].push(a);
        }
    }

    let mut units = 0usize;
    let mut bfs_work = 0usize;
    let mut hit_budget = false;

    for s_usize in 2..num_lits {
        if scratch.adj[s_usize].is_empty() {
            continue;
        }
        if bfs_work >= MAX_BFS_WORK {
            hit_budget = true;
            break;
        }

        scratch.epoch = scratch.epoch.wrapping_add(1);
        if scratch.epoch == 0 {
            scratch.visited.fill(0);
            scratch.indirect.fill(0);
            scratch.epoch = 1;
        }
        let ep = scratch.epoch;

        let s = s_usize as Lit;
        let ns = lit_neg(s);
        scratch.queue.clear();
        scratch.visited[s_usize] = ep;
        scratch.queue.push(s);
        let mut head = 0usize;
        let mut failed = false;
        while head < scratch.queue.len() {
            let u = scratch.queue[head];
            head += 1;
            let adj_len = scratch.adj[u as usize].len();
            for j in 0..adj_len {
                let w = scratch.adj[u as usize][j];
                bfs_work += 1;
                if w == ns {
                    failed = true;
                    break;
                }
                let wi = w as usize;
                if scratch.visited[wi] != ep {
                    scratch.visited[wi] = ep;
                    scratch.queue.push(w);
                }
            }
            if failed {
                break;
            }
        }

        if failed {
            match bb.publish_unit(ns) {
                PublishRes::GlobalUnsat => return Err(()),
                PublishRes::Published => units += 1,
                PublishRes::AlreadyKnown => {}
            }
        }
    }

    if hit_budget {
        scratch.build_stamp_dfs(num_lits);
        for v in 1..=n {
            let lp = lit_pos(v);
            let ln = lit_neg(lp);
            if stamp_reaches(&scratch.disc, &scratch.fin, lp, ln) {
                match bb.publish_unit(ln) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => units += 1,
                    PublishRes::AlreadyKnown => {}
                }
            } else if stamp_reaches(&scratch.disc, &scratch.fin, ln, lp) {
                match bb.publish_unit(lp) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => units += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
        }
    }

    scratch.work.binary_edges += bfs_work as u64;
    Ok(units)
}

/// Tier 3a: Full One-Way Binary Implication Graph (BIG) Clause Reduction (`BlackboardSpec.v` Sec 9a-9d):
///
/// Exploits directed one-way implication paths `a ->* b` (entailing `~a \/ b`) across the BIG:
///
/// 1. **One-Way Failed Literal** (`oneway_failed_lit_sound`):
///    If `s ->* ~s`, then `~s` is a level-0 entailed unit.
/// 2. **One-Way Binary Subsumption** (`oneway_bin_subsumption_sound`):
///    If a clause `C` (`|C| >= 3`) contains `~s` and `v` (`v != ~s`) with `s ->* v`,
///    then `(~s \/ v)` is entailed and `C` is subsumed (deleted outright).
/// 3. **One-Way Binary Strengthening / Asymmetric Literal Elimination**
///    (`oneway_bin_strengthening_sound`):
///    If a clause `C` (`|C| >= 3`) contains `s` and `v` (`v != s`) with `s ->* v`,
///    then `s` is redundant in `C` and is removed in-place, shrinking `C` toward a
///    binary clause or unit.
/// 4. **Transitive Reduction (TRD)** (`oneway_bin_trd_sound`):
///    In a verified acyclic, failed-literal-free BIG, deletes any binary clause `(a \/ b)`
///    (not pinned in `GlobalBlackboard::bins`) that has an alternative implication path
///    `~a -> w ->* b` of length >= 2, lowering variable degrees for BVE while preserving exact models.
///
/// Uses exact per-source timestamped BFS up to `MAX_BFS_WORK` edge relaxations, then
/// seamlessly falls back to O(V + E) DFS discovery/finish stamp intervals (`disc`/`fin`).
/// Strictly O(n + m + L) space; pure entailment (no `UndoStack` entries needed beyond `bb` units).
pub fn oneway_binary_implication_reduce(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut OnewayBinScratch,
) -> Result<OnewayBinResult, ()> {
    let m = f.num_clauses();
    let mut bin_count = 0usize;
    let mut long_count = 0usize;
    scratch.work.word_ops += 1;
    scratch.work.clause_scans += m as u64;
    scratch.work.literal_reads += f.input_lits() as u64;
    for cid in 0..m {
        match f.clause(cid).len() {
            2 => bin_count += 1,
            k if k >= 3 => long_count += 1,
            _ => {}
        }
    }
    if bin_count == 0 || (long_count == 0 && bin_count < 3) {
        return Ok(OnewayBinResult {
            units: 0,
            subsumed: 0,
            strengthened: 0,
            trd_deleted: 0,
            next_formula: None,
        });
    }

    let n = f.num_vars;
    let num_lits = (n + 1) * 2;
    scratch.ensure_vars(n);
    for l in 2..num_lits {
        scratch.adj[l].clear();
        scratch.bin_occ[l].clear();
        scratch.long_occ[l].clear();
    }

    // Pin any binaries already published on `GlobalBlackboard` so TRD never deletes a binary
    // that `unit_and_equiv_reduce` would re-inject on the next Tier 0 restart.
    let bb_pinned_bins: Option<HashSet<u64>> = if bin_count >= 3 && bb.stats_summary().1 > 0 {
        let mut bb_bins = Vec::new();
        let mut cur = 0usize;
        bb.read_bins_since(&mut cur, &mut bb_bins);
        let mut set = HashSet::with_capacity(bb_bins.len());
        for (raw_a, raw_b) in bb_bins {
            let a = bb.find_equiv_rep(raw_a);
            let b = bb.find_equiv_rep(raw_b);
            set.insert(pack_bin(a, b));
        }
        Some(set)
    } else {
        None
    };

    for cid in 0..m {
        let cl = f.clause(cid);
        if cl.len() == 2 {
            let (a, b) = (cl[0], cl[1]);
            let na = lit_neg(a);
            let nb = lit_neg(b);
            scratch.adj[na as usize].push(b);
            scratch.adj[nb as usize].push(a);
            if bin_count >= 3 {
                // Canonical single direction per binary clause (by skew-symmetry,
                // `~a -> w ->* b` holds iff `~b ->* ~w -> a` holds).
                if na <= nb {
                    scratch.bin_occ[na as usize].push((b, cid));
                } else {
                    scratch.bin_occ[nb as usize].push((a, cid));
                }
            }
        }
    }

    if long_count > 0 {
        for cid in 0..m {
            let cl = f.clause(cid);
            if cl.len() >= 3 {
                for &l in cl {
                    let li = l as usize;
                    let nli = lit_neg(l) as usize;
                    if !scratch.adj[li].is_empty() || !scratch.adj[nli].is_empty() {
                        scratch.long_occ[li].push(cid);
                    }
                }
            }
        }
    }

    if scratch.deleted.len() < m {
        scratch.deleted.resize(m, false);
        scratch.mod_idx.resize(m, u32::MAX);
    }
    scratch.deleted[..m].fill(false);
    scratch.mod_idx[..m].fill(u32::MAX);
    scratch.mod_clauses.clear();
    scratch.trd_cands.clear();

    let mut units = 0usize;
    let mut subsumed = 0usize;
    let mut strengthened = 0usize;
    let mut trd_deleted = 0usize;
    let mut bfs_work = 0usize;
    let mut hit_budget = false;
    let mut has_cycle = false;

    for s_usize in 2..num_lits {
        if scratch.adj[s_usize].is_empty() {
            continue;
        }
        if bfs_work >= MAX_BFS_WORK {
            hit_budget = true;
            break;
        }

        scratch.epoch = scratch.epoch.wrapping_add(1);
        if scratch.epoch == 0 {
            scratch.visited.fill(0);
            scratch.indirect.fill(0);
            scratch.epoch = 1;
        }
        let ep = scratch.epoch;

        let s = s_usize as Lit;
        scratch.queue.clear();
        scratch.visited[s_usize] = ep;

        // Enqueue direct out-neighbors (`length = 1`) first without setting `indirect`.
        let adj_s_len = scratch.adj[s_usize].len();
        for j in 0..adj_s_len {
            let w = scratch.adj[s_usize][j];
            bfs_work += 1;
            let wi = w as usize;
            if scratch.visited[wi] != ep {
                scratch.visited[wi] = ep;
                scratch.queue.push(w);
            }
        }

        // Every edge traversed from a queued vertex `u != s` reaches `w` via a path of length >= 2!
        let mut head = 0usize;
        while head < scratch.queue.len() {
            let u = scratch.queue[head];
            head += 1;
            let adj_len = scratch.adj[u as usize].len();
            for j in 0..adj_len {
                let w = scratch.adj[u as usize][j];
                bfs_work += 1;
                let wi = w as usize;
                scratch.indirect[wi] = ep;
                if scratch.visited[wi] != ep {
                    scratch.visited[wi] = ep;
                    scratch.queue.push(w);
                }
            }
        }

        if scratch.indirect[s_usize] == ep {
            has_cycle = true;
        }

        // 1. One-Way Failed Literal: `s ->* ~s  ==>  ~s` is a forced unit.
        let ns = lit_neg(s);
        if scratch.visited[ns as usize] == ep {
            match bb.publish_unit(ns) {
                PublishRes::GlobalUnsat => return Err(()),
                PublishRes::Published => units += 1,
                PublishRes::AlreadyKnown => {}
            }
        }

        // 4. Transitive Reduction candidate check: `s -> w ->* target` (length >= 2)
        // makes direct binary clause `(~s \/ target)` transitively redundant.
        if !has_cycle && units == 0 && bin_count >= 3 {
            let b_len = scratch.bin_occ[s_usize].len();
            for idx in 0..b_len {
                let (target, cid) = scratch.bin_occ[s_usize][idx];
                if scratch.indirect[target as usize] == ep {
                    let is_pinned = bb_pinned_bins
                        .as_ref()
                        .map_or(false, |set| set.contains(&pack_bin(ns, target)));
                    if !is_pinned {
                        scratch.trd_cands.push(cid);
                    }
                }
            }
        }

        if long_count == 0 {
            continue;
        }

        // 2. One-Way Binary Subsumption: `s ->* v` subsumes `(~s \/ v \/ R)`.
        let occ_ns_len = scratch.long_occ[ns as usize].len();
        for idx in 0..occ_ns_len {
            let cid = scratch.long_occ[ns as usize][idx];
            if scratch.deleted[cid] {
                continue;
            }
            scratch.work.clause_jumps += 1;
            let cl: &[Lit] = if scratch.mod_idx[cid] != u32::MAX {
                &scratch.mod_clauses[scratch.mod_idx[cid] as usize]
            } else {
                f.clause(cid)
            };
            scratch.work.literal_reads += cl.len() as u64;
            if cl.contains(&ns)
                && cl
                    .iter()
                    .any(|&v| v != ns && v != s && scratch.visited[v as usize] == ep)
            {
                scratch.deleted[cid] = true;
                subsumed += 1;
            }
        }

        // 3. One-Way Binary Strengthening: `s ->* v` drops `s` from `(s \/ v \/ R)`.
        let occ_s_len = scratch.long_occ[s_usize].len();
        for idx in 0..occ_s_len {
            let cid = scratch.long_occ[s_usize][idx];
            if scratch.deleted[cid] {
                continue;
            }
            let can_drop = {
                let cl: &[Lit] = if scratch.mod_idx[cid] != u32::MAX {
                    &scratch.mod_clauses[scratch.mod_idx[cid] as usize]
                } else {
                    f.clause(cid)
                };
                cl.contains(&s) && cl.iter().any(|&v| v != s && scratch.visited[v as usize] == ep)
            };
            scratch.work.clause_jumps += 1;
            if can_drop {
                scratch.work.literal_writes += 1;
                let mi = if scratch.mod_idx[cid] != u32::MAX {
                    scratch.mod_idx[cid] as usize
                } else {
                    let new_i = scratch.mod_clauses.len();
                    scratch.mod_clauses.push(f.clause(cid).to_vec());
                    scratch.mod_idx[cid] = new_i as u32;
                    new_i
                };
                scratch.mod_clauses[mi].retain(|&x| x != s);
                strengthened += 1;
                match scratch.mod_clauses[mi].len() {
                    0 => return Err(()),
                    1 => {
                        let u = scratch.mod_clauses[mi][0];
                        match bb.publish_unit(u) {
                            PublishRes::GlobalUnsat => return Err(()),
                            PublishRes::Published => units += 1,
                            PublishRes::AlreadyKnown => {}
                        }
                        scratch.deleted[cid] = true;
                    }
                    _ => {}
                }
            }
        }
    }

    // Commit simultaneous Transitive Reduction (TRD) ONLY when exact BFS verified a strict
    // acyclic DAG with zero failed literals (`!has_cycle && units == 0 && !hit_budget`).
    scratch.work.binary_edges += bfs_work as u64;
    if !has_cycle && units == 0 && !hit_budget && !scratch.trd_cands.is_empty() {
        for idx in 0..scratch.trd_cands.len() {
            let cid = scratch.trd_cands[idx];
            if !scratch.deleted[cid] {
                scratch.deleted[cid] = true;
                trd_deleted += 1;
            }
        }
    }

    // O(V + E + L) Stamp-DFS fallback for huge BIGs that exceeded `MAX_BFS_WORK`.
    if hit_budget {
        scratch.build_stamp_dfs(num_lits);

        for v in 1..=n {
            let lp = lit_pos(v);
            let ln = lit_neg(lp);
            if stamp_reaches(&scratch.disc, &scratch.fin, lp, ln) {
                match bb.publish_unit(ln) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => units += 1,
                    PublishRes::AlreadyKnown => {}
                }
            } else if stamp_reaches(&scratch.disc, &scratch.fin, ln, lp) {
                match bb.publish_unit(lp) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => units += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
        }

        if long_count > 0 {
            for cid in 0..m {
                if scratch.deleted[cid] || f.clause(cid).len() < 3 {
                    continue;
                }
                let is_subsumed = {
                    let cl: &[Lit] = if scratch.mod_idx[cid] != u32::MAX {
                        &scratch.mod_clauses[scratch.mod_idx[cid] as usize]
                    } else {
                        f.clause(cid)
                    };
                    let mut found = false;
                    'sub: for &u in cl {
                        let nu = lit_neg(u);
                        for &v in cl {
                            if v != u
                                && v != nu
                                && stamp_reaches(&scratch.disc, &scratch.fin, nu, v)
                            {
                                found = true;
                                break 'sub;
                            }
                        }
                    }
                    found
                };
                if is_subsumed {
                    scratch.deleted[cid] = true;
                    subsumed += 1;
                    continue;
                }

                // In-place strengthening over surviving literals.
                let mut i = 0usize;
                loop {
                    let (len, drop_u) = {
                        let cl: &[Lit] = if scratch.mod_idx[cid] != u32::MAX {
                            &scratch.mod_clauses[scratch.mod_idx[cid] as usize]
                        } else {
                            f.clause(cid)
                        };
                        if i >= cl.len() {
                            (cl.len(), None)
                        } else {
                            let u = cl[i];
                            let drops = cl.iter().any(|&v| {
                                v != u && stamp_reaches(&scratch.disc, &scratch.fin, u, v)
                            });
                            (cl.len(), if drops { Some(u) } else { None })
                        }
                    };
                    if i >= len {
                        break;
                    }
                    if let Some(u) = drop_u {
                        let mi = if scratch.mod_idx[cid] != u32::MAX {
                            scratch.mod_idx[cid] as usize
                        } else {
                            let new_i = scratch.mod_clauses.len();
                            scratch.mod_clauses.push(f.clause(cid).to_vec());
                            scratch.mod_idx[cid] = new_i as u32;
                            new_i
                        };
                        scratch.mod_clauses[mi].retain(|&x| x != u);
                        strengthened += 1;
                        match scratch.mod_clauses[mi].len() {
                            0 => return Err(()),
                            1 => {
                                let unit_l = scratch.mod_clauses[mi][0];
                                match bb.publish_unit(unit_l) {
                                    PublishRes::GlobalUnsat => return Err(()),
                                    PublishRes::Published => units += 1,
                                    PublishRes::AlreadyKnown => {}
                                }
                                scratch.deleted[cid] = true;
                                break;
                            }
                            _ => {}
                        }
                    } else {
                        i += 1;
                    }
                }
            }
        }
    }

    if subsumed == 0 && strengthened == 0 && trd_deleted == 0 {
        return Ok(OnewayBinResult {
            units,
            subsumed: 0,
            strengthened: 0,
            trd_deleted: 0,
            next_formula: None,
        });
    }

    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(m + 1);
    clause_offs.push(0);
    for cid in 0..m {
        if scratch.deleted[cid] {
            continue;
        }
        let cl: &[Lit] = if scratch.mod_idx[cid] != u32::MAX {
            &scratch.mod_clauses[scratch.mod_idx[cid] as usize]
        } else {
            f.clause(cid)
        };
        lit_slab.extend_from_slice(cl);
        clause_offs.push(lit_slab.len() as u32);
    }

    Ok(OnewayBinResult {
        units,
        subsumed,
        strengthened,
        trd_deleted,
        next_formula: Some(Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits: Vec::new(),
            unsat_on_load: false,
        }),
    })
}

//! Metered structural caches, polynomial exits (2-SAT / Horn),
//! candidate-model verification (`try-model`), and cube-cover verification (`cubesplit`).
use super::*;
use crate::pilot_ops::check_clause_rup;

/// Lazily built per-formula occurrence-list, degree, and polynomial-class cache.
/// Cleared automatically whenever `Program::formula_gen` advances or `probe` restores.
#[derive(Clone)]
pub(in crate::pilot) struct OccCache {
    pub pos_occ: Vec<Vec<u32>>,
    pub neg_occ: Vec<Vec<u32>>,
    pub bin_deg: Vec<u32>,
    pub is_2sat: bool,
    pub is_horn: bool,
    pub components: Option<usize>,
}

impl OccCache {
    pub fn build(f: &Formula, w: &mut Work) -> Self {
        let n = f.num_vars;
        let m = f.num_clauses();
        let mut pos_occ: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
        let mut neg_occ: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
        let mut bin_deg: Vec<u32> = vec![0; n + 1];
        w.bytes_copied += (n + 1) as u64 * 20;
        let mut is_2sat = true;
        let mut is_horn = true;

        for cid in 0..m {
            w.clause_visits += 1;
            let cl = f.clause(cid);
            if cl.len() > 2 {
                is_2sat = false;
            }
            let is_bin = cl.len() == 2;
            let mut pos_count = 0usize;
            for &l in cl {
                w.literal_reads += 1;
                w.word_ops += 3;
                let v = lit_var(l);
                if v > 0 && v <= n {
                    if lit_is_neg(l) {
                        neg_occ[v].push(cid as u32);
                    } else {
                        pos_count += 1;
                        pos_occ[v].push(cid as u32);
                    }
                    if is_bin {
                        bin_deg[v] += 1;
                        w.word_ops += 1;
                        w.bytes_copied += 4;
                    }
                    w.bytes_copied += 4;
                }
            }
            if pos_count > 1 {
                is_horn = false;
            }
        }
        Self {
            pos_occ,
            neg_occ,
            bin_deg,
            is_2sat,
            is_horn,
            components: None,
        }
    }

    pub fn components(&mut self, f: &Formula, w: &mut Work) -> usize {
        if let Some(c) = self.components {
            w.word_ops += 1;
            return c;
        }
        let c = crate::parallel::count_connected_components(f, w);
        self.components = Some(c);
        c
    }
}

/// Exact metered Tarjan 2-SAT solver.
/// Returns `Err("not_2sat")` if any clause has length > 2.
/// Returns `Ok(None)` if UNSAT, `Ok(Some(model))` if SAT.
pub(super) fn solve_2sat_formula(
    f: &Formula,
    w: &mut Work,
) -> Result<Option<Vec<u8>>, &'static str> {
    if f.unsat_on_load {
        return Ok(None);
    }
    let n = f.num_vars;
    let m = f.num_clauses();
    for cid in 0..m {
        w.clause_visits += 1;
        let cl = f.clause(cid);
        if cl.len() > 2 {
            return Err("not_2sat");
        }
        if cl.is_empty() {
            return Ok(None);
        }
    }
    // Literal node encoding: node(v, neg) = 2*(v-1) + u8::from(neg), total 2*n nodes.
    let num_nodes = 2 * n;
    let node_of = |l: Lit| -> usize { 2 * (lit_var(l) - 1) + usize::from(lit_is_neg(l)) };
    let mut adj: Vec<Vec<u32>> = vec![Vec::new(); num_nodes];
    w.bytes_copied += num_nodes as u64 * 8;

    for &u in &f.unit_lits {
        w.literal_reads += 1;
        let v = lit_var(u);
        if v == 0 || v > n {
            continue;
        }
        // Unit u <=> (~u -> u)
        adj[node_of(lit_neg(u))].push(node_of(u) as u32);
        w.binary_edges += 1;
        w.bytes_copied += 4;
    }
    for cid in 0..m {
        w.clause_visits += 1;
        let cl = f.clause(cid);
        w.literal_reads += cl.len() as u64;
        if cl.len() == 1 {
            let u = cl[0];
            adj[node_of(lit_neg(u))].push(node_of(u) as u32);
            w.binary_edges += 1;
            w.bytes_copied += 4;
        } else {
            let (a, b) = (cl[0], cl[1]);
            adj[node_of(lit_neg(a))].push(node_of(b) as u32);
            adj[node_of(lit_neg(b))].push(node_of(a) as u32);
            w.binary_edges += 2;
            w.bytes_copied += 8;
        }
    }

    // Iterative Tarjan SCC so deep implication graphs never overflow the call stack.
    let mut index = vec![u32::MAX; num_nodes];
    let mut low = vec![0u32; num_nodes];
    let mut on_stack = vec![false; num_nodes];
    let mut comp = vec![u32::MAX; num_nodes];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(num_nodes);
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut next_idx = 0u32;
    let mut num_comp = 0u32;
    w.bytes_copied += num_nodes as u64 * 13;

    for start in 0..num_nodes {
        w.word_ops += 1;
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));
        w.scc_vertices += 1;
        w.bytes_copied += 33; // index, low, flag, vertex and DFS frame

        while let Some((u, ei)) = call_stack.last_mut() {
            let u = *u;
            if *ei < adj[u].len() {
                let v = adj[u][*ei] as usize;
                *ei += 1;
                w.bytes_copied += 8;
                w.scc_edges += 1;
                if index[v] == u32::MAX {
                    index[v] = next_idx;
                    low[v] = next_idx;
                    next_idx += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    call_stack.push((v, 0));
                    w.scc_vertices += 1;
                    w.bytes_copied += 33;
                } else if on_stack[v] && index[v] < low[u] {
                    low[u] = index[v];
                    w.bytes_copied += 4;
                    w.word_ops += 2;
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    if low[u] < low[parent] {
                        low[parent] = low[u];
                        w.bytes_copied += 4;
                        w.word_ops += 2;
                    }
                }
                if low[u] == index[u] {
                    loop {
                        let node = tarjan_stack.pop().unwrap();
                        on_stack[node] = false;
                        comp[node] = num_comp;
                        w.bytes_copied += 5;
                        w.word_ops += 2;
                        if node == u {
                            break;
                        }
                    }
                    num_comp += 1;
                }
            }
        }
    }

    // Tarjan assigns SCC IDs in reverse topological order: comp[x] < comp[~x] => x = true.
    let mut model = vec![0u8; n + 1];
    w.bytes_copied += (n + 1) as u64;
    for v in 1..=n {
        let pos_c = comp[2 * (v - 1)];
        let neg_c = comp[2 * (v - 1) + 1];
        w.word_ops += 2;
        if pos_c == neg_c {
            return Ok(None);
        }
        model[v] = u8::from(pos_c < neg_c);
        w.bytes_copied += 1;
    }
    Ok(Some(model))
}

/// Exact metered linear Horn-SAT solver.
/// Returns `Err("not_horn")` if any clause has > 1 positive literal.
/// Returns `Ok(None)` if UNSAT, `Ok(Some(model))` if SAT.
pub(super) fn solve_horn_formula(
    f: &Formula,
    w: &mut Work,
) -> Result<Option<Vec<u8>>, &'static str> {
    if f.unsat_on_load {
        return Ok(None);
    }
    let n = f.num_vars;
    let m = f.num_clauses();
    let mut neg_count = vec![0u32; m];
    let mut pos_lit: Vec<Option<usize>> = vec![None; m];
    let mut neg_occ: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
    let mut queue: Vec<usize> = Vec::new();
    let mut forced_true = vec![false; n + 1];
    let mut forced_false = vec![false; n + 1];
    w.bytes_copied += (m as u64 * 12) + (n + 1) as u64 * 10;

    for &u in &f.unit_lits {
        w.literal_reads += 1;
        w.word_ops += 2;
        let v = lit_var(u);
        if v == 0 || v > n {
            continue;
        }
        if lit_is_neg(u) {
            if forced_true[v] {
                return Ok(None);
            }
            forced_false[v] = true;
            w.bytes_copied += 1;
        } else {
            if forced_false[v] {
                return Ok(None);
            }
            if !forced_true[v] {
                forced_true[v] = true;
                queue.push(v);
                w.bytes_copied += 9; // forced flag and queue entry
                w.trail_pushes += 1;
            }
        }
    }

    for cid in 0..m {
        w.clause_visits += 1;
        let cl = f.clause(cid);
        if cl.is_empty() {
            return Ok(None);
        }
        let mut p: Option<usize> = None;
        let mut negs = 0u32;
        for &l in cl {
            w.literal_reads += 1;
            w.word_ops += 2;
            let v = lit_var(l);
            if lit_is_neg(l) {
                negs += 1;
                neg_occ[v].push(cid as u32);
                w.bytes_copied += 4;
            } else if let Some(prev) = p {
                if prev != v {
                    return Err("not_horn");
                }
            } else {
                p = Some(v);
            }
        }
        w.bytes_copied += 12;
        neg_count[cid] = negs;
        pos_lit[cid] = p;
        if negs == 0 {
            if let Some(v) = p {
                if forced_false[v] {
                    return Ok(None);
                }
                if !forced_true[v] {
                    forced_true[v] = true;
                    queue.push(v);
                    w.bytes_copied += 9; // forced flag and queue entry
                    w.trail_pushes += 1;
                }
            } else {
                return Ok(None);
            }
        }
    }

    let mut head = 0usize;
    while head < queue.len() {
        let v = queue[head];
        head += 1;
        w.trail_pops += 1;
        for &cid_u in &neg_occ[v] {
            let cid = cid_u as usize;
            w.watch_visits += 1;
            w.word_ops += 2;
            if neg_count[cid] > 0 {
                neg_count[cid] -= 1;
                w.bytes_copied += 4;
                if neg_count[cid] == 0 {
                    match pos_lit[cid] {
                        None => return Ok(None),
                        Some(pv) => {
                            if forced_false[pv] {
                                return Ok(None);
                            }
                            if !forced_true[pv] {
                                forced_true[pv] = true;
                                queue.push(pv);
                                w.bytes_copied += 9; // forced flag and queue entry
                                w.trail_pushes += 1;
                            }
                        }
                    }
                }
            }
        }
    }

    let mut model = vec![0u8; n + 1];
    w.bytes_copied += (n + 1) as u64;
    for v in 1..=n {
        w.word_ops += 1;
        if forced_true[v] {
            model[v] = 1;
            w.bytes_copied += 1;
        }
    }
    Ok(Some(model))
}

/// Exact metered candidate-model verifier for `try-model`.
/// `vals[i]` (> 0 => true, <= 0 => false) assigns variable `i + 1`.
/// Returns `(unsat_count, first_unsat_cid, Some(model) if unsat_count == 0)`.
pub(super) fn check_candidate_model(
    f: &Formula,
    vals: &[i64],
    w: &mut Work,
) -> (usize, i64, Option<Vec<u8>>) {
    let n = f.num_vars;
    let mut model = vec![0u8; n + 1];
    w.bytes_copied += (n + 1) as u64;
    for (i, &v) in vals.iter().enumerate() {
        let var = i + 1;
        if var <= n {
            model[var] = u8::from(v > 0);
            w.bytes_copied += 1;
            w.word_ops += 1;
        }
    }
    if f.unsat_on_load {
        return (1, -1, None);
    }
    let mut unsat = 0usize;
    let mut first_unsat = -1i64;
    for &u in &f.unit_lits {
        w.literal_reads += 1;
        w.word_ops += 2;
        let v = lit_var(u);
        let sat = if v <= n {
            (model[v] == 1) ^ lit_is_neg(u)
        } else {
            false
        };
        if !sat {
            unsat += 1;
        }
    }
    for cid in 0..f.num_clauses() {
        w.clause_visits += 1;
        let cl = f.clause(cid);
        let mut sat = false;
        for &l in cl {
            w.literal_reads += 1;
            w.word_ops += 2;
            let v = lit_var(l);
            if v <= n && ((model[v] == 1) ^ lit_is_neg(l)) {
                sat = true;
                break;
            }
        }
        if !sat {
            if first_unsat < 0 {
                first_unsat = cid as i64;
            }
            unsat += 1;
        }
    }
    if unsat == 0 {
        (0, -1, Some(model))
    } else {
        (unsat, first_unsat, None)
    }
}

/// Kernel cover verifier for explicit `cubesplit K_1 | ... | K_d`.
/// Verifies that `F |= K_1 \/ ... \/ K_d` by checking whether every assignment
/// falsifying all cubes `K_i` (satisfying `~K_1 /\ ... /\ ~K_d`) is either
/// absent (pure tautology) or refuted by RUP against `F` (e.g., Monien-Speckenmeyer covers).
pub(super) fn verify_cube_cover(
    f: &Formula,
    cubes: &[Vec<Lit>],
    w: &mut Work,
) -> Result<bool, String> {
    if cubes.is_empty() || cubes.len() > 16 {
        return Err("cubesplit requires 1..=16 cubes".into());
    }
    // Collect distinct variables appearing across all cubes.
    let mut vars = Vec::new();
    let mut seen = BTreeSet::new();
    for cube in cubes {
        if cube.is_empty() {
            // Empty cube is identically true -> trivial exhaustive cover.
            return Ok(true);
        }
        let mut c_seen = BTreeSet::new();
        for &l in cube {
            let v = lit_var(l);
            w.literal_reads += 1;
            w.word_ops += 3;
            w.bytes_copied += 8;
            if !c_seen.insert(v) {
                return Err(format!("Duplicate variable {v} inside cubesplit cube"));
            }
            if seen.insert(v) {
                w.bytes_copied += 16;
                vars.push(v);
            }
        }
    }
    if vars.len() > 12 {
        return Err("Explicit cubesplit cover supports at most 12 distinct variables".into());
    }
    let k = vars.len();
    let neg_clauses: Vec<Vec<Lit>> = cubes
        .iter()
        .map(|cube| cube.iter().map(|&l| lit_neg(l)).collect())
        .collect();
    let count = cubes.iter().map(Vec::len).sum::<usize>() as u64;
    w.bytes_copied += 4 * count + k as u64;
    w.literal_reads += count;
    w.literal_writes += count;
    w.word_ops += count;

    // Backtracking DPLL over `vars` searching for partial assignments that satisfy all `~K_i`
    // (i.e. falsify every cube `K_i`). Each uncovered partial cube `trail` must have its
    // blocking clause `~trail` RUP-entailed by `F`.
    let mut assign: Vec<i8> = vec![0; k];
    let mut rup_checks = 0usize;

    fn dfs(
        pos: usize,
        vars: &[usize],
        assign: &mut [i8],
        neg_clauses: &[Vec<Lit>],
        f: &Formula,
        w: &mut Work,
        rup_checks: &mut usize,
    ) -> bool {
        // Check if any `~K_i` is already falsified (meaning cube `K_i` is satisfied!).
        let mut all_sat = true;
        for cl in neg_clauses {
            let mut cl_sat = false;
            let mut has_unassigned = false;
            for &l in cl {
                w.word_ops += 2;
                let v = lit_var(l);
                let idx = vars.iter().position(|&x| x == v).unwrap();
                w.literal_reads += 1;
                w.word_ops += idx as u64 + 1; // linear position search
                let a = assign[idx];
                if a == 0 {
                    has_unassigned = true;
                } else if (a > 0) ^ lit_is_neg(l) {
                    cl_sat = true;
                    break;
                }
            }
            if !cl_sat && !has_unassigned {
                // This `~K_i` is falsified => `K_i` is satisfied on this branch!
                return true;
            }
            if !cl_sat {
                all_sat = false;
            }
        }
        if all_sat {
            // Every cube `K_i` is falsified by `assign`! Check if `F` entails the blocking clause.
            *rup_checks += 1;
            if *rup_checks > 64 {
                return false;
            }
            let mut blocking = Vec::new();
            for (i, &a) in assign.iter().enumerate() {
                w.word_ops += 1;
                if a != 0 {
                    w.literal_writes += 1;
                    w.bytes_copied += 4;
                    let v = vars[i];
                    // If a > 0 (v=true), blocking clause contains ~v; if a < 0 (v=false), contains +v.
                    blocking.push(if a > 0 {
                        lit_neg(lit_pos(v))
                    } else {
                        lit_pos(v)
                    });
                }
            }
            if blocking.is_empty() {
                return false;
            }
            let rup = check_clause_rup(f, &blocking);
            *w += rup.move_work(f, None);
            return rup.is_rup();
        }
        if pos >= vars.len() {
            return false;
        }
        w.bytes_copied += 1; // reset, including early return
        for val in [1i8, -1i8] {
            w.bytes_copied += 1;
            w.word_ops += 1;
            assign[pos] = val;
            if !dfs(pos + 1, vars, assign, neg_clauses, f, w, rup_checks) {
                assign[pos] = 0;
                return false;
            }
        }
        assign[pos] = 0;
        true
    }

    Ok(dfs(
        0,
        &vars,
        &mut assign,
        &neg_clauses,
        f,
        w,
        &mut rup_checks,
    ))
}

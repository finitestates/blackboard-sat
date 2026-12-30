use std::collections::{BTreeMap, HashMap, HashSet};

use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::lit::{lit_neg, lit_var, pack_bin, CardStab, Formula, Lit};

/// Certified unary lower-bound vector:
/// For every model `rho` of `F` and every `1 <= j <= out.len()`,
///   `sum_{x in inputs} rho(x) >= j  ==>  rho(out[j - 1]) = true`.
/// If `capped_k == Some(k)`, then `sum_{x in inputs} rho(x) <= k` is also certified.
#[derive(Clone, Debug)]
struct UnaryNode {
    inputs: Vec<Lit>,
    out: Vec<Lit>,
    capped_k: Option<usize>,
}

#[inline]
fn canon_pair(a: Lit, b: Lit) -> (Lit, Lit) {
    if a <= b { (a, b) } else { (b, a) }
}

#[inline]
fn inputs_disjoint(a: &[Lit], b: &[Lit]) -> bool {
    for &la in a {
        let va = lit_var(la);
        for &lb in b {
            if lit_var(lb) == va {
                return false;
            }
        }
    }
    true
}

fn canonical_card_stab(mut lits: Vec<Lit>, cap: usize) -> CardStab {
    lits.sort_unstable();
    lits.dedup();
    CardStab {
        terms: lits.into_iter().map(|l| (l, 1u32)).collect(),
        cap: cap as u32,
    }
}

/// Sound bottom-up recovery of At-Most-k (`CardStab`) constraints from CNF encodings:
/// - Sinz sequential counters (`sum_{i=1..m} x_i <= k`)
/// - Bailleux-Boufkhad totalizer unary-adder trees (`sum_{i=1..m} x_i <= k`)
///
/// Every published `CardStab` is a pure logical entailment of `f` (100% sound even when
/// auxiliary counter variables are shared elsewhere in the formula).
pub fn extract_amk_counters(
    f: &Formula,
    bb: &GlobalBlackboard,
    work: &mut crate::work::Work,
) -> Result<usize, ()> {
    let m = f.num_clauses();
    work.word_ops += 1;
    if m < 3 || m > 65_536 {
        return Ok(0);
    }

    // 1. Index binary clauses `(~u \/ v)` (`u -> v`) and ternary clauses `(~a \/ ~b \/ c)` (`a /\ b -> c`).
    let mut bin_set: HashSet<u64> = HashSet::new();
    let mut impl_out: BTreeMap<Lit, Vec<Lit>> = BTreeMap::new();
    // Merge discovery is greedy and capped. Target iteration order affects solver work.
    let mut impl_in: BTreeMap<Lit, Vec<Lit>> = BTreeMap::new();
    let mut tern_out: HashMap<(Lit, Lit), Vec<Lit>> = HashMap::new();

    for cid in 0..m {
        let cl = f.clause(cid);
        work.word_ops += 1;
        if matches!(cl.len(), 2 | 3) { work.clause_scans += 1; }
        if cl.len() == 2 {
            work.literal_reads += 2;
            let a = cl[0];
            let b = cl[1];
            work.hash_probe(1);
            if bin_set.insert(pack_bin(a, b)) {
                work.bytes_copied += 24;
                // (a \/ b) means (~a -> b) and (~b -> a)
                work.tree_access(impl_out.len());
                impl_out.entry(lit_neg(a)).or_default().push(b);
                work.tree_access(impl_in.len());
                impl_in.entry(b).or_default().push(lit_neg(a));
                work.tree_access(impl_out.len());
                impl_out.entry(lit_neg(b)).or_default().push(a);
                work.tree_access(impl_in.len());
                impl_in.entry(a).or_default().push(lit_neg(b));
            }
        } else if cl.len() == 3 {
            work.literal_reads += 3;
            let (l0, l1, l2) = (cl[0], cl[1], cl[2]);
            // (l0 \/ l1 \/ l2) means (~l0 /\ ~l1 -> l2), (~l0 /\ ~l2 -> l1), (~l1 /\ ~l2 -> l0)
            for &(p, q, r) in &[
                (lit_neg(l0), lit_neg(l1), l2),
                (lit_neg(l0), lit_neg(l2), l1),
                (lit_neg(l1), lit_neg(l2), l0),
            ] {
                work.word_ops += 3;
                work.bytes_copied += 12;
                work.hash_probe(2);
                tern_out.entry(canon_pair(p, q)).or_default().push(r);
            }
        }
    }

    if bin_set.is_empty() || tern_out.is_empty() {
        return Ok(0);
    }

    // 2. Seed leaf nodes (`[x]`) and 1-hop Sinz register buffers (`x -> s_{1,1}`).
    let mut nodes: Vec<UnaryNode> = Vec::new();
    let mut by_first_out: HashMap<Lit, usize> = HashMap::new();

    for &src in impl_out.keys() {
        work.word_ops += 2;
        work.hash_probe(1);
        if !by_first_out.contains_key(&src) {
            let id = nodes.len();
            nodes.push(UnaryNode {
                inputs: vec![src],
                out: vec![src],
                capped_k: None,
            });
            work.hash_probe(1);
            by_first_out.insert(src, id);
            work.bytes_copied += 32;
        }
    }

    // Lift pure 1-input buffer registers `x -> s` when `s` is only implied by a single `x`
    // (covers Sinz step i=1: `~x_1 \/ s_{1,1}`).
    let seed_len = nodes.len();
    for idx in 0..seed_len {
        let x = nodes[idx].out[0];
        work.tree_access(impl_in.len());
        // Never lift contrapositives of merge-node outputs (`~c1 -> x` where `c1` has >= 2 incoming impls).
        if impl_in.get(&lit_neg(x)).is_some_and(|ins| ins.len() >= 2) {
            continue;
        }
        work.tree_access(impl_out.len());
        if let Some(outs) = impl_out.get(&x) {
            for &s in outs {
                work.binary_edges += 1;
                let already_lifted = by_first_out
                    .get(&s)
                    .is_some_and(|&id| nodes[id].inputs != vec![s]);
                if lit_var(s) == lit_var(x) || already_lifted {
                    continue;
                }
                work.tree_access(impl_in.len());
                if impl_in.get(&s).is_some_and(|ins| ins.len() == 1 && ins[0] == x) {
                    let id = nodes.len();
                    nodes.push(UnaryNode {
                        inputs: vec![x],
                        out: vec![s],
                        capped_k: None,
                    });
                    work.hash_probe(1);
                    by_first_out.insert(s, id);
                    work.bytes_copied += 32;
                }
            }
        }
    }

    let mut candidates: Vec<(Vec<Lit>, usize)> = Vec::new();

    let mut record_cand = |mut lits: Vec<Lit>, cap: usize, work: &mut crate::work::Work| {
        if cap == 0 || lits.len() <= cap {
            return;
        }
        work.sort_work(lits.len(), 4);
        lits.sort_unstable();
        lits.dedup();
        work.word_ops += candidates.len() as u64 + 1;
        if lits.len() > cap && !candidates.iter().any(|(c, ck)| *ck == cap && *c == lits) {
            work.bytes_copied += 4 * lits.len() as u64 + 16;
            candidates.push((lits, cap));
        }
    };

    // 3. Bottom-up unary-adder recovery (handles both Sinz chains and Totalizer trees).
    //    Look for any `c1` with two incoming implications `a1 -> c1` and `b1 -> c1` where
    //    `a1` and `b1` are the first outputs of two disjoint certified nodes `A` and `B`.
    let mut seen_merges: HashSet<(usize, usize)> = HashSet::new();
    const MAX_NODES: usize = 4096;
    const MAX_INPUTS: usize = 64;
    const MAX_K: usize = 32;

    for _round in 0..MAX_INPUTS {
        let mut added_any = false;
        work.word_ops += impl_in.len() as u64;
        let cur_targets: Vec<Lit> = impl_in
            .iter()
            .filter_map(|(&c1, ins)| if ins.len() >= 2 { Some(c1) } else { None })
            .collect();

        for c1 in cur_targets {
            if nodes.len() >= MAX_NODES {
                break;
            }
            work.tree_access(impl_in.len());
            let Some(ins) = impl_in.get(&c1) else {
                continue;
            };
            let mut merged_c1 = false;
            'pair_search: for ii in 0..ins.len() {
                work.word_ops += 1;
                work.hash_probe(1);
                let Some(&id_a) = by_first_out.get(&ins[ii]) else {
                    continue;
                };
                for jj in (ii + 1)..ins.len() {
                    work.word_ops += 3;
                    work.hash_probe(1);
                    let Some(&id_b) = by_first_out.get(&ins[jj]) else {
                        continue;
                    };
                    if id_a == id_b {
                        continue;
                    }
                    let key = if id_a < id_b { (id_a, id_b) } else { (id_b, id_a) };
                    work.hash_probe(2);
                    if seen_merges.contains(&key) {
                        continue;
                    }
                    let node_a = &nodes[id_a];
                    let node_b = &nodes[id_b];
                    let total_in = node_a.inputs.len() + node_b.inputs.len();
                    work.hash_probe(1);
                    let prev_len = by_first_out.get(&c1).map_or(0, |&id| nodes[id].inputs.len());
                    work.word_ops += (node_a.inputs.len() * node_b.inputs.len()) as u64;
                    if total_in <= prev_len || total_in > MAX_INPUTS || !inputs_disjoint(&node_a.inputs, &node_b.inputs) {
                        continue;
                    }
                    // Ensure `c1` is not one of the input variables.
                    let vc1 = lit_var(c1);
                    work.word_ops += total_in as u64;
                    if node_a.inputs.iter().any(|&l| lit_var(l) == vc1)
                        || node_b.inputs.iter().any(|&l| lit_var(l) == vc1)
                    {
                        continue;
                    }

                    // Extend output vector `C = [c1, c2, ..., cr]` using verified unary-adder clauses.
                    let max_r = total_in.min(MAX_K);
                    let mut out_c = vec![c1];
                    for t in 2..=max_r {
                        work.word_ops += 2;
                        // Exact truncation guard: neither A nor B may be truncated below t unless full.
                        if node_a.out.len() < node_a.inputs.len().min(t)
                            || node_b.out.len() < node_b.inputs.len().min(t)
                        {
                            break;
                        }
                        // Pick a candidate `ct` from any valid `(i, j)` pair with `i + j == t`.
                        let (seed_i, seed_j) = if t - 1 <= node_a.out.len() {
                            (t - 1, 1)
                        } else {
                            (node_a.out.len(), t - node_a.out.len())
                        };
                        if seed_i == 0 || seed_j == 0 || seed_j > node_b.out.len() {
                            break;
                        }
                        work.hash_probe(2);
                        let Some(cands) = tern_out.get(&canon_pair(
                            node_a.out[seed_i - 1],
                            node_b.out[seed_j - 1],
                        )) else {
                            break;
                        };

                        let mut found_ct: Option<Lit> = None;
                        for &ct in cands {
                            work.word_ops += out_c.len() as u64 + 3;
                            if out_c.iter().any(|&l| lit_var(l) == lit_var(ct)) {
                                continue;
                            }
                            if t <= node_a.out.len() {
                                work.binary_edges += 1;
                                work.hash_probe(1);
                                if !bin_set.contains(&pack_bin(lit_neg(node_a.out[t - 1]), ct)) {
                                    continue;
                                }
                            }
                            if t <= node_b.out.len() {
                                work.binary_edges += 1;
                                work.hash_probe(1);
                                if !bin_set.contains(&pack_bin(lit_neg(node_b.out[t - 1]), ct)) {
                                    continue;
                                }
                            }
                            let mut all_pairs_ok = true;
                            for i in 1..=node_a.out.len().min(t - 1) {
                                let j = t - i;
                                if j >= 1 && j <= node_b.out.len() {
                                    work.word_ops += 3;
                                    let ok = tern_out
                                        .get(&canon_pair(node_a.out[i - 1], node_b.out[j - 1]))
                                        .is_some_and(|vs| vs.contains(&ct));
                                    if !ok {
                                        all_pairs_ok = false;
                                        break;
                                    }
                                }
                            }
                            if all_pairs_ok {
                                found_ct = Some(ct);
                                break;
                            }
                        }
                        if let Some(ct) = found_ct {
                            out_c.push(ct);
                        } else {
                            break;
                        }
                    }

                    // Require at least 2 output bits (a real unary adder, not a bare OR gate)
                    // OR an immediate cap at k=1.
                    let k = out_c.len();
                    let a_ok_cap = node_a.inputs.len() <= k || node_a.capped_k == Some(k);
                    let b_ok_cap = node_b.inputs.len() <= k || node_b.capped_k == Some(k);
                    let mut is_capped = total_in > k
                        && a_ok_cap
                        && b_ok_cap
                        && node_a.out.len() >= node_a.inputs.len().min(k)
                        && node_b.out.len() >= node_b.inputs.len().min(k);
                    if is_capped {
                        for i in 1..=node_a.inputs.len().min(k) {
                            let j = k + 1 - i;
                            if j >= 1 && j <= node_b.inputs.len().min(k) {
                                work.binary_edges += 1;
                                work.hash_probe(1);
                                if !bin_set.contains(&pack_bin(
                                    lit_neg(node_a.out[i - 1]),
                                    lit_neg(node_b.out[j - 1]),
                                )) {
                                    is_capped = false;
                                    break;
                                }
                            }
                        }
                    }

                    if out_c.len() < 2 && !is_capped {
                        continue;
                    }

                    work.hash_probe(2);
                    seen_merges.insert(key);
                    let mut combined_inputs = Vec::with_capacity(total_in);
                    combined_inputs.extend_from_slice(&node_a.inputs);
                    combined_inputs.extend_from_slice(&node_b.inputs);
                    work.bytes_copied += 4 * (total_in + out_c.len()) as u64 + 32;

                    if is_capped {
                        record_cand(combined_inputs.clone(), k, work);
                    }

                    let new_id = nodes.len();
                    nodes.push(UnaryNode {
                        inputs: combined_inputs,
                        out: out_c,
                        capped_k: if is_capped { Some(k) } else { None },
                    });
                    work.hash_probe(1);
                    by_first_out.insert(c1, new_id);
                    added_any = true;
                    merged_c1 = true;
                    break 'pair_search;
                }
            }
            if merged_c1 {
                continue;
            }
        }
        if !added_any {
            break;
        }
    }

    // 4. Final-cap / root-overflow scan (handles Sinz final step `~s_{m-1,k} \/ ~x_m`
    //    and Totalizer roots where `c_{k+1} = false` leaves binary clauses `~a_i \/ ~b_{k+1-i}`).
    work.word_ops += nodes.len() as u64;
    let multi_nodes: Vec<usize> = nodes
        .iter()
        .enumerate()
        .filter_map(|(idx, nd)| if nd.inputs.len() >= 2 && nd.out.len() >= 2 { Some(idx) } else { None })
        .collect();

    // 4a. Sinz final step: multi-input node A + single literal x with `(~A.out[k-1] \/ ~x)`.
    for &id_a in &multi_nodes {
        let node_a = &nodes[id_a];
        let k = node_a.out.len();
        if node_a.inputs.len() > k && node_a.capped_k != Some(k) {
            continue;
        }
        let top = node_a.out[k - 1];
        work.tree_access(impl_out.len());
        // `(~top \/ ~x)` means `top -> ~x`.
        if let Some(neg_xs) = impl_out.get(&top) {
            for &neg_x in neg_xs {
                work.binary_edges += 1;
                let x = lit_neg(neg_x);
                let vx = lit_var(x);
                work.word_ops += (node_a.inputs.len() + node_a.out.len()) as u64;
                if node_a.inputs.iter().any(|&l| lit_var(l) == vx)
                    || node_a.out.iter().any(|&l| lit_var(l) == vx)
                {
                    continue;
                }
                if node_a.inputs.len() + 1 > k && node_a.inputs.len() + 1 <= MAX_INPUTS {
                    let mut all_in = node_a.inputs.clone();
                    all_in.push(x);
                    record_cand(all_in, k, work);
                }
            }
        }
    }

    // 4b. Totalizer root cap: two multi-input nodes (A, B) whose binary exclusions forbid sum >= k + 1.
    for ii in 0..multi_nodes.len() {
        let node_a = &nodes[multi_nodes[ii]];
        for jj in (ii + 1)..multi_nodes.len() {
            let node_b = &nodes[multi_nodes[jj]];
            let total_in = node_a.inputs.len() + node_b.inputs.len();
            work.word_ops += 2;
            if total_in > MAX_INPUTS || !inputs_disjoint(&node_a.inputs, &node_b.inputs) {
                continue;
            }
            let max_k = node_a.out.len().max(node_b.out.len()).min(total_in - 1);
            for k in 2..=max_k {
                if node_a.out.len() < node_a.inputs.len().min(k)
                    || node_b.out.len() < node_b.inputs.len().min(k)
                {
                    continue;
                }
                if node_a.inputs.len() > k && node_a.capped_k != Some(k) {
                    continue;
                }
                if node_b.inputs.len() > k && node_b.capped_k != Some(k) {
                    continue;
                }
                let mut pairs_checked = 0usize;
                let mut all_excl = true;
                for i in 1..=node_a.inputs.len().min(k) {
                    let j = k + 1 - i;
                    if j >= 1 && j <= node_b.inputs.len().min(k) {
                        pairs_checked += 1;
                        work.binary_edges += 1;
                        work.hash_probe(1);
                        if !bin_set.contains(&pack_bin(
                            lit_neg(node_a.out[i - 1]),
                            lit_neg(node_b.out[j - 1]),
                        )) {
                            all_excl = false;
                            break;
                        }
                    }
                }
                if all_excl && pairs_checked > 0 {
                    let mut all_in = Vec::with_capacity(total_in);
                    all_in.extend_from_slice(&node_a.inputs);
                    all_in.extend_from_slice(&node_b.inputs);
                    record_cand(all_in, k, work);
                    break;
                }
            }
        }
    }

    // Keep only maximal constraints for the same cap `k` (drop strict prefix subsumptions
    // from intermediate Sinz steps so `BB_STAB_CAP` only holds the strongest recovered cuts).
    work.sort_work(candidates.len(), 32);
    candidates.sort_unstable_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.1.cmp(&b.1)));
    let mut published = 0usize;
    for i in 0..candidates.len() {
        let (ref li, ki) = candidates[i];
        work.word_ops += candidates.len() as u64;
        let subsumed = candidates.iter().enumerate().any(|(j, (lj, kj))| {
            i != j && *kj == ki && lj.len() > li.len() && li.iter().all(|l| lj.binary_search(l).is_ok())
        });
        if subsumed {
            continue;
        }
        let stab = canonical_card_stab(li.clone(), ki);
        match bb.publish_stab(stab) {
            PublishRes::GlobalUnsat => return Err(()),
            PublishRes::Published => published += 1,
            PublishRes::AlreadyKnown => {}
        }
    }

    Ok(published)
}

use std::collections::HashMap;

use crate::blackboard::{GlobalBlackboard, PublishRes};
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Formula, Lit};
use crate::reduce::ReduceScratch;

/// Canonical structural key for a functionally defined Boolean gate.
/// Two gates with the same `GateKey` define the exact same Boolean function up to output polarity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GateKey {
    /// `out_lit <-> AND(inputs)` with `inputs` sorted strictly ascending (len 2..=8).
    And(Vec<Lit>),
    /// `out_lit <-> (va == vb)` with `va < vb` (positive variable indices).
    Xor2(usize, usize),
    /// `out_lit <-> ITE(s, t, e)` with `s` positive and `t` positive.
    Ite(Lit, Lit, Lit),
}

/// Functional gate definition for a single variable `v`, partitioning its clauses into
/// defining positive clauses (`def_pos`) and defining negative clauses (`def_neg`).
pub struct DetectedGate {
    pub key: GateKey,
    pub out_lit: Lit,
    pub def_pos: Vec<usize>,
    pub def_neg: Vec<usize>,
}

#[inline]
fn other_lits_2(cl: &[Lit], v: usize) -> Option<(Lit, Lit)> {
    if cl.len() != 3 {
        return None;
    }
    let mut a = 0;
    let mut b = 0;
    let mut cnt = 0;
    for &l in cl {
        if lit_var(l) != v {
            if cnt == 0 {
                a = l;
            } else if cnt == 1 {
                b = l;
            }
            cnt += 1;
        }
    }
    if cnt == 2 && lit_var(a) != lit_var(b) {
        Some((a, b))
    } else {
        None
    }
}

#[inline]
fn find_binary_with(
    f: &Formula,
    live: &[usize],
    v: usize,
    target: Lit,
    work: &mut crate::work::Work,
) -> Option<usize> {
    for &cid in live {
        let cl = f.clause(cid);
        work.word_ops += 1;
        if cl.len() == 2 {
            work.clause_jumps += 1;
            work.literal_reads += 2;
            let other = if lit_var(cl[0]) == v { cl[1] } else { cl[0] };
            if other == target {
                return Some(cid);
            }
        }
    }
    None
}

#[inline]
fn find_ternary_with(
    f: &Formula,
    live: &[usize],
    v: usize,
    x: Lit,
    y: Lit,
    work: &mut crate::work::Work,
) -> Option<usize> {
    for &cid in live {
        let cl = f.clause(cid);
        work.word_ops += 1;
        if cl.len() == 3 {
            work.clause_jumps += 1;
            work.literal_reads += 3;
            if let Some((a, b)) = other_lits_2(cl, v) {
                if (a == x && b == y) || (a == y && b == x) {
                    return Some(cid);
                }
            }
        }
    }
    None
}

/// Detects whether variable `v` has a complete functional gate definition among `pos_live` / `neg_live`:
/// - `AND` / `OR` / `NAND` / `NOR` (arity `2..=8`)
/// - `XOR2` / `XNOR2` (4 ternary clauses)
/// - `ITE` / `MUX` (4 ternary clauses)
///
/// Strictly O(deg(v)^2) on the local occurrence lists, zero global state.
pub fn detect_gate(
    v: usize,
    f: &Formula,
    pos_live: &[usize],
    neg_live: &[usize],
    work: &mut crate::work::Work,
) -> Option<DetectedGate> {
    work.word_ops += 1;
    if pos_live.is_empty() || neg_live.is_empty() {
        return None;
    }

    let mut pos_bins = 0usize;
    let mut pos_terns = 0usize;
    for &cid in pos_live {
        work.word_ops += 1;
        match f.clause(cid).len() {
            2 => pos_bins += 1,
            3 => pos_terns += 1,
            _ => {}
        }
    }
    let mut neg_bins = 0usize;
    let mut neg_terns = 0usize;
    for &cid in neg_live {
        work.word_ops += 1;
        match f.clause(cid).len() {
            2 => neg_bins += 1,
            3 => neg_terns += 1,
            _ => {}
        }
    }

    // 1. AND / OR gate:
    //    `out_lit <-> AND(l_1, ..., l_r)` encoded by:
    //      - 1 long clause `(out_lit \/ ~l_1 \/ ... \/ ~l_r)` (len 3..=9)
    //      - r binary clauses `(~out_lit \/ l_i)`
    for (out_is_pos, long_side, bin_side, bin_cnt) in [
        (true, pos_live, neg_live, neg_bins),
        (false, neg_live, pos_live, pos_bins),
    ] {
        if bin_cnt < 2 {
            continue;
        }
        for &long_cid in long_side {
            work.word_ops += 1;
            let cl = f.clause(long_cid);
            if cl.len() < 3 || cl.len() > 9 || cl.len() - 1 > bin_cnt {
                continue;
            }
            work.clause_jumps += 1;
            let mut inputs = [0u32; 8];
            let mut bin_cids = [0usize; 8];
            let mut n_inp = 0usize;
            let mut ok = true;
            for &l in cl {
                work.literal_reads += 1;
                if lit_var(l) == v {
                    continue;
                }
                let inp = lit_neg(l);
                if let Some(bcid) = find_binary_with(f, bin_side, v, inp, work) {
                    inputs[n_inp] = inp;
                    bin_cids[n_inp] = bcid;
                    n_inp += 1;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && n_inp == cl.len() - 1 {
                let inp_slice = &mut inputs[..n_inp];
                work.sort_work(n_inp, 4);
                inp_slice.sort_unstable();
                let unique = inp_slice.windows(2).all(|w| w[0] != w[1]);
                if unique {
                    let out_lit = if out_is_pos {
                        lit_pos(v)
                    } else {
                        lit_neg(lit_pos(v))
                    };
                    let bin_vec = bin_cids[..n_inp].to_vec();
                    let (def_pos, def_neg) = if out_is_pos {
                        (vec![long_cid], bin_vec)
                    } else {
                        (bin_vec, vec![long_cid])
                    };
                    return Some(DetectedGate {
                        key: GateKey::And(inp_slice.to_vec()),
                        out_lit,
                        def_pos,
                        def_neg,
                    });
                }
            }
        }
    }

    // 2. 2-input XOR / XNOR gate:
    //    `(+v \/ a \/ b)`, `(+v \/ ~a \/ ~b)`, `(-v \/ ~a \/ b)`, `(-v \/ a \/ ~b)`
    //    defines `v <-> (a == b)`.
    if pos_terns >= 2 && neg_terns >= 2 {
        for &c1 in pos_live {
            work.word_ops += 1;
            let cl = f.clause(c1);
            if cl.len() != 3 {
                continue;
            }
            work.clause_jumps += 1;
            work.literal_reads += 3;
            let Some((a, b)) = other_lits_2(cl, v) else {
                continue;
            };
            if let (Some(c2), Some(c3), Some(c4)) = (
                find_ternary_with(f, pos_live, v, lit_neg(a), lit_neg(b), work),
                find_ternary_with(f, neg_live, v, lit_neg(a), b, work),
                find_ternary_with(f, neg_live, v, a, lit_neg(b), work),
            ) {
                let va = lit_var(a);
                let vb = lit_var(b);
                let (v_lo, v_hi) = if va < vb { (va, vb) } else { (vb, va) };
                let flip = lit_is_neg(a) != lit_is_neg(b);
                let out_lit = if flip {
                    lit_neg(lit_pos(v))
                } else {
                    lit_pos(v)
                };
                return Some(DetectedGate {
                    key: GateKey::Xor2(v_lo, v_hi),
                    out_lit,
                    def_pos: vec![c1, c2],
                    def_neg: vec![c3, c4],
                });
            }
        }
    }

    // 3. ITE / MUX gate:
    //    `(+v \/ ~s \/ ~t)`, `(+v \/ s \/ ~e)`, `(-v \/ ~s \/ t)`, `(-v \/ s \/ e)`
    //    defines `v <-> ITE(s, t, e)`.
    if pos_terns >= 2 && neg_terns >= 2 {
        for i in 0..pos_live.len() {
            let c1 = pos_live[i];
            work.word_ops += 1;
            let cl1 = f.clause(c1);
            if cl1.len() != 3 {
                continue;
            }
            work.clause_jumps += 1;
            work.literal_reads += 3;
            let Some((p1, p2)) = other_lits_2(cl1, v) else {
                continue;
            };
            for &(neg_s, neg_t) in &[(p1, p2), (p2, p1)] {
                let s = lit_neg(neg_s);
                let t = lit_neg(neg_t);
                for j in (i + 1)..pos_live.len() {
                    let c2 = pos_live[j];
                    work.word_ops += 1;
                    let cl2 = f.clause(c2);
                    if cl2.len() != 3 {
                        continue;
                    }
                    work.clause_jumps += 1;
                    work.literal_reads += 3;
                    let Some((q1, q2)) = other_lits_2(cl2, v) else {
                        continue;
                    };
                    let neg_e = if q1 == s {
                        q2
                    } else if q2 == s {
                        q1
                    } else {
                        continue;
                    };
                    let e = lit_neg(neg_e);
                    if lit_var(t) == lit_var(s) || lit_var(e) == lit_var(s) || t == e {
                        continue;
                    }
                    if let (Some(c3), Some(c4)) = (
                        find_ternary_with(f, neg_live, v, neg_s, t, work),
                        find_ternary_with(f, neg_live, v, s, e, work),
                    ) {
                        // Canonicalize: s positive, t positive.
                        let (cs, mut ct, mut ce) = if lit_is_neg(s) {
                            (lit_neg(s), e, t)
                        } else {
                            (s, t, e)
                        };
                        let out_lit = if lit_is_neg(ct) {
                            ct = lit_neg(ct);
                            ce = lit_neg(ce);
                            lit_neg(lit_pos(v))
                        } else {
                            lit_pos(v)
                        };
                        return Some(DetectedGate {
                            key: GateKey::Ite(cs, ct, ce),
                            out_lit,
                            def_pos: vec![c1, c2],
                            def_neg: vec![c3, c4],
                        });
                    }
                }
            }
        }
    }

    None
}

/// Linear-time structural hashing across all functionally defined gates in `f`.
/// Whenever two distinct variables implement the exact same `GateKey`, publishes their
/// equivalence (`out1 <-> out2`) to `GlobalBlackboard` so Tier 0 ELS collapses them.
pub fn gate_structural_hash(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut ReduceScratch,
    work: &mut crate::work::Work,
) -> Result<usize, ()> {
    let n = f.num_vars;
    let m = f.num_clauses();
    work.word_ops += 1;
    if m < 4 || m > 65_536 {
        return Ok(0);
    }

    scratch.ensure_vars(n);
    for v in 1..=n {
        scratch.pos_occ[v].clear();
        scratch.neg_occ[v].clear();
    }
    for cid in 0..m {
        work.clause_scans += 1;
        let cl = f.clause(cid);
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            work.word_ops += 1;
            let v = lit_var(l);
            if lit_is_neg(l) {
                scratch.neg_occ[v].push(cid);
            } else {
                scratch.pos_occ[v].push(cid);
            }
            work.bytes_copied += 8;
        }
    }

    let mut table: HashMap<GateKey, Lit> = HashMap::new();
    let mut merged = 0usize;

    for v in 1..=n {
        work.word_ops += 1;
        let pos = &scratch.pos_occ[v];
        let neg = &scratch.neg_occ[v];
        if pos.is_empty() || neg.is_empty() || pos.len() > 24 || neg.len() > 24 {
            continue;
        }
        if let Some(gate) = detect_gate(v, f, pos, neg, work) {
            work.word_ops += 4;
            work.hash_probe(1);
            if let Some(&prev_out) = table.get(&gate.key) {
                if lit_var(prev_out) != lit_var(gate.out_lit) {
                    match bb.publish_equiv(prev_out, gate.out_lit) {
                        PublishRes::GlobalUnsat => return Err(()),
                        PublishRes::Published => merged += 1,
                        PublishRes::AlreadyKnown => {}
                    }
                }
            } else {
                work.bytes_copied += 32;
                work.hash_probe(1);
                table.insert(gate.key, gate.out_lit);
            }
        }
    }

    Ok(merged)
}

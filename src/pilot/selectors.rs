//! Formula structural discovery and Pilot `@selector` resolution with work accounting.
use super::*;

pub(super) struct CoPair {
    pub(super) v1: usize,
    pub(super) v2: usize,
    pub(super) count: usize,
    pub(super) weight: usize,
    pub(super) dom_l1: i32,
    pub(super) dom_l2: i32,
    pub(super) dom_count: usize,
}

pub(super) struct BridgePair {
    pub(super) v1: usize,
    pub(super) v2: usize,
    pub(super) shared_bins: usize,
}

pub(super) struct PartialXor3 {
    pub(super) v1: usize,
    pub(super) v2: usize,
    pub(super) v3: usize,
    pub(super) rhs: u8,
    pub(super) present: usize,
    pub(super) missing: Vec<[i32; 3]>,
}

pub(super) struct WaveEntry {
    pub(super) lit: i32,
    pub(super) status: String,
    pub(super) n: usize,
    pub(super) dn: isize,
    pub(super) m2: usize,
    pub(super) dm2: isize,
    pub(super) fss_deficit: f64,
    pub(super) d_deficit: f64,
    pub(super) fl_open: bool,
    pub(super) cost: u64,
}

pub(super) fn discover_pairs(f: &Formula, k: usize) -> (Vec<CoPair>, Vec<BridgePair>) {
    pairs(f, k, true, true, &mut Work::default(), DiscoveryLimit::default())
}

fn pairs(
    f: &Formula,
    k: usize,
    co: bool,
    bridge: bool,
    cost: &mut Work,
    cap: DiscoveryLimit,
) -> (Vec<CoPair>, Vec<BridgePair>) {
    use std::cmp::Reverse;
    macro_rules! check {
        () => {
            if cap.reached(*cost) {
                return (vec![], vec![]);
            }
        };
    }
    // Map (v1, v2) -> (count, weight, sign_counts[4]) where slot = (a > 0)*2 + (b > 0),
    // preserving ascending (a, b) tie-break order: (-,-), (-,+), (+,-), (+,+).
    let mut counts: BTreeMap<(usize, usize), (usize, usize, [usize; 4])> = BTreeMap::new();
    let mut adj = Vec::new();
    if bridge {
        for _ in 0..=f.num_vars {
            cost.bytes_copied += 8;
            cost.word_ops += 1;
            check!();
            adj.push(BTreeSet::new());
        }
    }
    for cid in 0..f.num_clauses() {
        cost.word_ops += 1;
        check!();
        let cl = f.clause(cid);
        if bridge && cl.len() == 2 {
            cost.clause_scans += 1;
            cost.literal_reads += 2;
            let (u, v) = (lit_var(cl[0]), lit_var(cl[1]));
            if u != v && u <= f.num_vars && v <= f.num_vars {
                for (a, b) in [(u, v), (v, u)] {
                    cost.tree_access(adj[a].len());
                    if adj[a].insert(b) {
                        cost.bytes_copied += 8;
                    }
                }
            }
        } else if co && (3..=6).contains(&cl.len()) {
            cost.clause_scans += 1;
            let w = 60 / (cl.len() - 1);
            let mut lits = [0i32; 6];
            cost.literal_reads += cl.len() as u64;
            cost.bytes_copied += 4 * cl.len() as u64;
            for (i, &l) in cl.iter().enumerate() {
                lits[i] = lit_to_dimacs(l);
            }
            for i in 0..cl.len() {
                for j in i + 1..cl.len() {
                    cost.word_ops += 5;
                    let (mut a, mut b) = (lits[i], lits[j]);
                    if a.unsigned_abs() > b.unsigned_abs() {
                        std::mem::swap(&mut a, &mut b);
                    }
                    let key = (a.unsigned_abs() as usize, b.unsigned_abs() as usize);
                    if key.0 == key.1 {
                        continue;
                    }
                    cost.tree_access(counts.len());
                    let (count, weight, signs) = counts.entry(key).or_insert_with(|| {
                        cost.bytes_copied += 64;
                        (0usize, 0usize, [0usize; 4])
                    });
                    *count += 1;
                    *weight += w;
                    let slot = (usize::from(a > 0) << 1) | usize::from(b > 0);
                    signs[slot] += 1;
                    cost.bytes_copied += 24;
                    check!();
                }
            }
        }
        check!();
    }
    let mut ranked = BTreeMap::new();
    for ((v1, v2), (count, weight, signs)) in counts {
        let mut best = (0, 0);
        let mut dom_count = 0;
        let candidates = [
            (-(v1 as i32), -(v2 as i32)),
            (-(v1 as i32), v2 as i32),
            (v1 as i32, -(v2 as i32)),
            (v1 as i32, v2 as i32),
        ];
        for slot in 0..4 {
            cost.word_ops += 2;
            if signs[slot] > dom_count {
                dom_count = signs[slot];
                best = candidates[slot];
            }
        }
        cost.tree_access(ranked.len());
        cost.bytes_copied += 88;
        ranked.insert(
            (Reverse((weight, count, dom_count)), v1, v2),
            CoPair {
                v1,
                v2,
                count,
                weight,
                dom_l1: best.0,
                dom_l2: best.1,
                dom_count,
            },
        );
        check!();
    }
    let mut shared = BTreeMap::new();
    for ns in adj.iter().skip(1) {
        cost.word_ops += 1;
        check!();
        if ns.len() > 64 {
            continue;
        }
        for &u in ns {
            cost.tree_access(ns.len());
            cost.word_ops += 1;
            for &v in ns.range((std::ops::Bound::Excluded(u), std::ops::Bound::Unbounded)) {
                cost.tree_access(adj[u].len());
                if !adj[u].contains(&v) {
                    cost.tree_access(shared.len());
                    *shared.entry((u, v)).or_insert_with(|| {
                        cost.bytes_copied += 24;
                        0usize
                    }) += 1;
                    cost.bytes_copied += 8;
                }
                check!();
            }
        }
    }
    let mut bridges = BTreeMap::new();
    for ((v1, v2), shared_bins) in shared {
        cost.tree_access(bridges.len());
        cost.bytes_copied += 48;
        bridges.insert(
            (Reverse(shared_bins), v1, v2),
            BridgePair {
                v1,
                v2,
                shared_bins,
            },
        );
        check!();
    }
    let mut a = vec![];
    let mut b = vec![];
    for x in ranked.into_values().take(k) {
        cost.bytes_copied += 48;
        cost.word_ops += 1;
        check!();
        a.push(x);
    }
    for x in bridges.into_values().take(k) {
        cost.bytes_copied += 24;
        cost.word_ops += 1;
        check!();
        b.push(x);
    }
    (a, b)
}

pub(super) fn discover_motifs(f: &Formula, k: usize) -> (Vec<PartialXor3>, usize, usize) {
    motifs(f, k, true, &mut Work::default(), DiscoveryLimit::default())
}
fn motifs(
    f: &Formula,
    k: usize,
    graph: bool,
    cost: &mut Work,
    cap: DiscoveryLimit,
) -> (Vec<PartialXor3>, usize, usize) {
    let mut groups3: BTreeMap<[usize; 3], u8> = BTreeMap::new();
    let mut bin_adj: Vec<BTreeSet<usize>> = if graph {
        cost.bytes_copied += 8 * (f.num_vars + 1) as u64;
        vec![BTreeSet::new(); f.num_vars + 1]
    } else {
        Vec::new()
    };

    for cid in 0..f.num_clauses() {
        if cap.reached(*cost) {
            return (vec![], 0, 0);
        }
        let cl = f.clause(cid);
        cost.word_ops += 1;
        if graph && cl.len() == 2 {
            cost.clause_scans += 1;
            cost.literal_reads += 2;
            let v1 = lit_var(cl[0]);
            let v2 = lit_var(cl[1]);
            if v1 != v2 && v1 <= f.num_vars && v2 <= f.num_vars {
                cost.tree_access(bin_adj[v1].len());
                if bin_adj[v1].insert(v2) {
                    cost.bytes_copied += 8;
                }
                cost.tree_access(bin_adj[v2].len());
                if bin_adj[v2].insert(v1) {
                    cost.bytes_copied += 8;
                }
            }
        } else if cl.len() == 3 {
            cost.clause_scans += 1;
            cost.literal_reads += 3;
            let mut vs = [lit_var(cl[0]), lit_var(cl[1]), lit_var(cl[2])];
            vs.sort_unstable();
            cost.word_ops += 9;
            if vs[0] < vs[1] && vs[1] < vs[2] {
                let mut mask = 0u8;
                for &l in cl {
                    let v = lit_var(l);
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
                cost.tree_access(groups3.len());
                *groups3.entry(vs).or_insert_with(|| {
                    cost.bytes_copied += 32;
                    0
                }) |= 1u8 << mask;
                cost.bytes_copied += 8;
            }
        }
    }

    const EVEN_MASK: u8 = (1 << 0) | (1 << 3) | (1 << 5) | (1 << 6);
    const ODD_MASK: u8 = !EVEN_MASK;
    let mut partials: Vec<PartialXor3> = Vec::new();
    for (vs, bits) in groups3 {
        if cap.reached(*cost) {
            return (vec![], 0, 0);
        }
        cost.word_ops += 4;
        // Skip triples whose XOR3 parity is already completely enforced in either polarity,
        // so `if has @top-xor3 then xorsplit @top-xor3 recurse ...` always makes strict progress.
        if (bits & EVEN_MASK) == EVEN_MASK || (bits & ODD_MASK) == ODD_MASK {
            continue;
        }
        for (rhs, parity_bit) in [(1u8, 0u32), (0u8, 1u32)] {
            let mut present = 0usize;
            let mut missing = Vec::new();
            cost.word_ops += 8;
            for m in 0u8..8u8 {
                if (m.count_ones() & 1) == parity_bit {
                    if (bits & (1u8 << m)) != 0 {
                        present += 1;
                    } else {
                        let l0 = if (m & 1) != 0 {
                            -(vs[0] as i32)
                        } else {
                            vs[0] as i32
                        };
                        let l1 = if (m & 2) != 0 {
                            -(vs[1] as i32)
                        } else {
                            vs[1] as i32
                        };
                        let l2 = if (m & 4) != 0 {
                            -(vs[2] as i32)
                        } else {
                            vs[2] as i32
                        };
                        missing.push([l0, l1, l2]);
                    }
                }
            }
            if present == 2 || present == 3 {
                cost.bytes_copied += 48 + 12 * missing.len() as u64;
                partials.push(PartialXor3 {
                    v1: vs[0],
                    v2: vs[1],
                    v3: vs[2],
                    rhs,
                    present,
                    missing,
                });
            }
        }
    }
    partials.sort_by(|a, b| {
        (b.present, a.v1, a.v2, a.v3, a.rhs).cmp(&(a.present, b.v1, b.v2, b.v3, b.rhs))
    });
    cost.sort_work(partials.len(), 48);
    partials.truncate(k);
    if !graph {
        return (partials, 0, 0);
    }

    let mut triangles = 0usize;
    let mut diamonds = 0usize;
    for u in 1..=f.num_vars {
        let nbrs: Vec<usize> = bin_adj[u].iter().copied().filter(|&v| v > u).collect();
        for i in 0..nbrs.len() {
            for j in (i + 1)..nbrs.len() {
                cost.tree_access(bin_adj[nbrs[i]].len());
                let v = nbrs[i];
                let w = nbrs[j];
                if bin_adj[v].contains(&w) {
                    triangles += 1;
                } else {
                    diamonds += 1;
                }
            }
        }
    }
    (partials, triangles, diamonds)
}

// Test projected work without consuming the profile's partial cache line.
// Only the final bill mutates the stream, even for an interrupted trial.
#[derive(Default, Clone, Copy)]
pub(super) struct DiscoveryLimit {
    pub(super) remaining: Option<u64>,
    pub(super) carry: u64,
}
impl DiscoveryLimit {
    pub(super) fn reached(self, mut work: Work) -> bool {
        self.remaining.is_some_and(|cap| {
            work.bytes_copied += self.carry;
            work.mem_cost() > cap
        })
    }
}

// Compute the gate from the already measured inputs. No second BIG rebuild.
fn preview_metrics(
    f: &Formula,
    reach: Option<f64>,
    metric: FlFssMetric,
    w: &mut Work,
) -> (FormulaSnap, f64, f64, f64, bool, f64) {
    let snap = FormulaSnap::of(f);
    w.clause_scans += f.num_clauses() as u64;
    w.literal_reads += f.input_lits() as u64;
    w.bytes_copied += (f.num_vars + 1 + snap.vars) as u64;
    w.word_ops += (f.input_lits() + f.num_vars + f.num_clauses() + 6) as u64;
    let n = snap.vars.max(1) as f64;
    let effective = crate::reduce::metered_binary_count(f, w);
    let bins = match metric {
        FlFssMetric::Raw => snap.bins as f64,
        FlFssMetric::Effective => effective,
    };
    let required = FL_FSS_CRITICAL_ALPHA2 * snap.vars as f64;
    let open = reach.is_none_or(|r| snap.vars != 0 && bins >= required - r);
    (
        snap,
        snap.clauses as f64 / n,
        snap.bins as f64 / n,
        required - bins,
        open,
        effective,
    )
}

pub(super) fn discover_wave(
    f: &Formula,
    k: usize,
    reach: Option<f64>,
    metric: FlFssMetric,
    cap: DiscoveryLimit,
    cost: &mut Work,
) -> Vec<WaveEntry> {
    let (sn0, _, _, def0, _, _) = preview_metrics(f, reach, metric, cost);
    // Keep the candidate pool independent of the requested rank.
    cost.bytes_copied += 16 * (f.num_vars + 1) as u64;
    cost.word_ops += (f.num_vars + f.input_lits()) as u64;
    let cand_vars = 32;
    let (vars, _, _) = top_degree_vars(f, cand_vars);
    let mut entries = Vec::with_capacity(vars.len() * 2);

    for v in vars {
        for &l in &[lit_pos(v), lit_neg(lit_pos(v))] {
            if cap.reached(*cost) {
                return vec![];
            }
            let (status, maybe_rf, work) = run_t0_probe(f, &[l]);
            *cost += work;
            let trial_cost = work.mem_cost();
            let dlit = lit_to_dimacs(l);
            match maybe_rf {
                Some(rf) => {
                    let (sn1, _, _, def1, fl_open, _) = preview_metrics(&rf, reach, metric, cost);
                    entries.push(WaveEntry {
                        lit: dlit,
                        status: "UNDECIDED".to_string(),
                        n: sn1.vars,
                        dn: sn1.vars as isize - sn0.vars as isize,
                        m2: sn1.bins,
                        dm2: sn1.bins as isize - sn0.bins as isize,
                        fss_deficit: def1,
                        d_deficit: def1 - def0,
                        fl_open,
                        cost: trial_cost,
                    });
                }
                None => {
                    entries.push(WaveEntry {
                        lit: dlit,
                        status,
                        n: 0,
                        dn: -(sn0.vars as isize),
                        m2: 0,
                        dm2: -(sn0.bins as isize),
                        fss_deficit: -9999.0,
                        d_deficit: -9999.0,
                        fl_open: true,
                        cost: trial_cost,
                    });
                }
            }
        }
    }

    cost.sort_work(entries.len(), 64);
    entries.sort_by(|a, b| {
        a.d_deficit
            .partial_cmp(&b.d_deficit)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| b.dm2.cmp(&a.dm2))
            .then_with(|| a.lit.cmp(&b.lit))
    });
    entries.truncate(k);
    entries
}

pub(super) struct WaveVarEntry {
    pub(super) var: usize,
    pub(super) pos_status: String,
    pub(super) neg_status: String,
    pub(super) pos_fl_open: bool,
    pub(super) neg_fl_open: bool,
    pub(super) pos_def: f64,
    pub(super) neg_def: f64,
    pub(super) worst_def: f64,
    pub(super) d_worst_def: f64,
    pub(super) both_open: bool,
    pub(super) cost: u64,
}

pub(super) fn discover_wave_vars(
    f: &Formula,
    k: usize,
    reach: Option<f64>,
    metric: FlFssMetric,
    cap: DiscoveryLimit,
    cost: &mut Work,
) -> Vec<WaveVarEntry> {
    let (_, _, _, def0, _, _) = preview_metrics(f, reach, metric, cost);
    // Keep the candidate pool independent of the requested rank.
    cost.bytes_copied += 16 * (f.num_vars + 1) as u64;
    cost.word_ops += (f.num_vars + f.input_lits()) as u64;
    let cand_vars = 32;
    let (vars, _, _) = top_degree_vars(f, cand_vars);
    let mut entries = Vec::with_capacity(vars.len());

    for v in vars {
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        if cap.reached(*cost) {
            return vec![];
        }
        let (st_p, rf_p, tk_p) = run_t0_probe(f, &[lp]);
        *cost += tk_p;
        if cap.reached(*cost) {
            return vec![];
        }
        let (st_n, rf_n, tk_n) = run_t0_probe(f, &[ln]);
        let mut pair_work = tk_p;
        pair_work += tk_n;
        *cost += tk_n;
        let (pos_def, pos_open) = match rf_p {
            Some(rf) => {
                let (_, _, _, d, op, _) = preview_metrics(&rf, reach, metric, cost);
                (d, op)
            }
            None => (-9999.0, true),
        };
        let (neg_def, neg_open) = match rf_n {
            Some(rf) => {
                let (_, _, _, d, op, _) = preview_metrics(&rf, reach, metric, cost);
                (d, op)
            }
            None => (-9999.0, true),
        };
        let worst_def = pos_def.max(neg_def);
        entries.push(WaveVarEntry {
            var: v,
            pos_status: st_p,
            neg_status: st_n,
            pos_fl_open: pos_open,
            neg_fl_open: neg_open,
            pos_def,
            neg_def,
            worst_def,
            d_worst_def: worst_def - def0,
            both_open: pos_open && neg_open,
            cost: pair_work.mem_cost(),
        });
    }

    cost.sort_work(entries.len(), 72);
    entries.sort_by(|a, b| {
        b.both_open
            .cmp(&a.both_open)
            .then_with(|| {
                a.worst_def
                    .partial_cmp(&b.worst_def)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .then_with(|| {
                (a.pos_def + a.neg_def)
                    .partial_cmp(&(b.pos_def + b.neg_def))
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .then_with(|| a.var.cmp(&b.var))
    });
    entries.truncate(k);
    entries
}

pub(super) struct ErPreviewEntry {
    pub(super) op: String,
    pub(super) args: String,
    pub(super) rewritten: usize,
    pub(super) dn: isize,
    pub(super) dm2: isize,
    pub(super) new_deficit: f64,
    pub(super) d_deficit: f64,
    pub(super) fl_open: bool,
}

pub(super) fn discover_er_previews(
    f: &Formula,
    k: usize,
    reach: Option<f64>,
    metric: FlFssMetric,
) -> Vec<ErPreviewEntry> {
    let (sn0, _, _, def0, _, _) = formula_metrics(f, reach, metric);
    let (co_pairs, _) = discover_pairs(f, k);
    let mut out = Vec::new();
    for cp in co_pairs {
        let l1 = lit_from_dimacs(cp.dom_l1);
        let l2 = lit_from_dimacs(cp.dom_l2);
        if let Some((nf, _z, rew)) = define_or(f, l1, l2) {
            let (sn1, _, _, def1, fl_open, _) = formula_metrics(&nf, reach, metric);
            out.push(ErPreviewEntry {
                op: "def-or".to_string(),
                args: format!("{} {}", cp.dom_l1, cp.dom_l2),
                rewritten: rew,
                dn: sn1.vars as isize - sn0.vars as isize,
                dm2: sn1.bins as isize - sn0.bins as isize,
                new_deficit: def1,
                d_deficit: def1 - def0,
                fl_open,
            });
        }
        if let Some((nf, _z, rew)) = define_xor2(f, cp.v1, cp.v2) {
            let (sn1, _, _, def1, fl_open, _) = formula_metrics(&nf, reach, metric);
            out.push(ErPreviewEntry {
                op: "def-xor".to_string(),
                args: format!("{} {}", cp.v1, cp.v2),
                rewritten: rew,
                dn: sn1.vars as isize - sn0.vars as isize,
                dm2: sn1.bins as isize - sn0.bins as isize,
                new_deficit: def1,
                d_deficit: def1 - def0,
                fl_open,
            });
        }
    }
    out.sort_by(|a, b| {
        a.d_deficit
            .partial_cmp(&b.d_deficit)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| b.rewritten.cmp(&a.rewritten))
    });
    out
}

pub(super) struct BvaPreviewEntry {
    pub(super) lits: Vec<Lit>,
    pub(super) matched_clauses: usize,
    pub(super) rem_count: usize,
    pub(super) net_clause_delta: isize,
    pub(super) dn: isize,
    pub(super) dm2: isize,
    pub(super) new_deficit: f64,
    pub(super) d_deficit: f64,
    pub(super) fl_open: bool,
}

pub(super) fn discover_bva_previews(
    f: &Formula,
    k: usize,
    reach: Option<f64>,
    metric: FlFssMetric,
    cap: DiscoveryLimit,
    cost: &mut Work,
) -> Vec<BvaPreviewEntry> {
    let (base_snap, _, _, base_def, _, _) = preview_metrics(f, reach, metric, cost);
    let mut by_rem: BTreeMap<Vec<Lit>, Vec<Lit>> = BTreeMap::new();
    for cid in 0..f.num_clauses() {
        cost.word_ops += 1;
        if cap.reached(*cost) {
            return vec![];
        }
        let cl = f.clause(cid);
        if cl.len() < 2 || cl.len() > 6 {
            continue;
        }
        cost.clause_scans += 1;
        for i in 0..cl.len() {
            let l = cl[i];
            let mut rem: Vec<Lit> = Vec::with_capacity(cl.len() - 1);
            for (j, &x) in cl.iter().enumerate() {
                cost.literal_reads += 1;
                cost.word_ops += 1;
                if j != i {
                    cost.bytes_copied += 4;
                    rem.push(x);
                }
            }
            cost.sort_work(rem.len(), 4);
            rem.sort_unstable();
            rem.dedup();
            let rem_bytes = 4 * rem.len() as u64;
            cost.tree_access_slice(by_rem.len(), rem.len() as u64);
            let entry = by_rem.entry(rem).or_insert_with(|| {
                cost.bytes_copied += 48 + rem_bytes;
                Vec::new()
            });
            if !entry.iter().any(|&x| {
                cost.word_ops += 1;
                x == l
            }) {
                cost.bytes_copied += 4;
                entry.push(l);
            }
        }
    }
    let mut pair_counts: BTreeMap<(Lit, Lit), usize> = BTreeMap::new();
    for lits in by_rem.values() {
        cost.word_ops += 1;
        if lits.len() < 2 {
            continue;
        }
        let mut sorted = lits.clone();
        cost.sort_work(sorted.len(), 4);
        sorted.sort_unstable();
        for i in 0..sorted.len() {
            for j in (i + 1)..sorted.len() {
                cost.word_ops += 4;
                if cap.reached(*cost) {
                    return vec![];
                }
                let (a, b) = (sorted[i], sorted[j]);
                if lit_var(a) != lit_var(b) {
                    cost.tree_access(pair_counts.len());
                    *pair_counts.entry((a, b)).or_insert_with(|| {
                        cost.bytes_copied += 16;
                        0
                    }) += 1;
                    cost.bytes_copied += 8;
                }
            }
        }
    }
    let mut top_pairs: Vec<((Lit, Lit), usize)> =
        pair_counts.into_iter().filter(|&(_, q)| q >= 2).collect();
    cost.sort_work(top_pairs.len(), 16);
    top_pairs.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    top_pairs.truncate(128); // Fixed shortlist for all preview sizes and selector ranks.

    let mut candidate_sets: Vec<Vec<Lit>> = Vec::new();
    let mut seen: BTreeSet<Vec<Lit>> = BTreeSet::new();
    for ((a, b), _) in &top_pairs {
        let v = vec![*a, *b];
        cost.tree_access(seen.len());
        if seen.insert(v.clone()) {
            cost.bytes_copied += 32;
            candidate_sets.push(v);
        }
        let mut ext_counts: BTreeMap<Lit, usize> = BTreeMap::new();
        for lits in by_rem.values() {
            if cap.reached(*cost) {
                return vec![];
            }
            if lits.iter().any(|x| {
                cost.word_ops += 1;
                x == a
            }) && lits.iter().any(|x| {
                cost.word_ops += 1;
                x == b
            }) {
                for &c in lits {
                    if lit_var(c) != lit_var(*a) && lit_var(c) != lit_var(*b) {
                        cost.tree_access(ext_counts.len());
                        *ext_counts.entry(c).or_insert_with(|| {
                            cost.bytes_copied += 16;
                            0
                        }) += 1;
                    }
                }
            }
        }
        if let Some((best_c, cnt)) = ext_counts.into_iter().max_by_key(|&(_, c)| c) {
            if cnt >= 2 {
                let mut v3 = vec![*a, *b, best_c];
                v3.sort_unstable();
                cost.tree_access(seen.len());
                if seen.insert(v3.clone()) {
                    cost.bytes_copied += 36;
                    candidate_sets.push(v3);
                }
            }
        }
    }

    let mut out = Vec::new();
    for lset in candidate_sets {
        if cap.reached(*cost) {
            return vec![];
        }
        let preview = crate::pilot_ops::metered_define_bva(f, &lset, cost);
        *cost += transform_work(f, preview.as_ref().map(|entry| &entry.0));
        if let Some((nf, _z, matched, q)) = preview {
            let (ns, _, _, ndef, fl_open, _) = preview_metrics(&nf, reach, metric, cost);
            let p = lset.len();
            let net_clause_delta = (p + q) as isize - matched as isize;
            cost.bytes_copied += 64;
            out.push(BvaPreviewEntry {
                lits: lset,
                matched_clauses: matched,
                rem_count: q,
                net_clause_delta,
                dn: ns.vars as isize - base_snap.vars as isize,
                dm2: ns.bins as isize - base_snap.bins as isize,
                new_deficit: ndef,
                d_deficit: ndef - base_def,
                fl_open,
            });
        }
    }
    cost.sort_work(out.len(), 64);
    out.sort_by(|a, b| {
        a.net_clause_delta
            .cmp(&b.net_clause_delta)
            .then_with(|| b.matched_clauses.cmp(&a.matched_clauses))
            .then_with(|| a.d_deficit.total_cmp(&b.d_deficit))
    });
    out.truncate(k.max(1));
    out
}

pub(super) fn parse_rup_flag(rest: &str) -> (bool, &str) {
    let trimmed = rest.trim();
    if let Some(after) = trimmed.strip_prefix("--rup") {
        if after.is_empty() || after.starts_with(char::is_whitespace) {
            return (true, after.trim());
        }
    }
    (false, trimmed)
}

pub(super) fn parse_card_spec(spec: &str, num_vars: usize) -> Result<(Vec<Lit>, usize), String> {
    let idx = spec
        .find("<=")
        .ok_or_else(|| "Usage: <l1> <l2> ... <lk> <= <b>".to_string())?;
    let lhs = spec[..idx].trim();
    let rhs = spec[idx + 2..].trim();
    let lits = parse_lits_in_range(lhs, num_vars)?;
    if lits.len() < 2 {
        return Err("Cardinality constraint requires at least 2 literals".to_string());
    }
    let mut vars = BTreeSet::new();
    for &l in &lits {
        if !vars.insert(lit_var(l)) {
            return Err("Cardinality constraint requires distinct variables".to_string());
        }
    }
    let bound: usize = rhs
        .parse()
        .map_err(|_| format!("Invalid cardinality bound '{rhs}'"))?;
    if bound >= lits.len() {
        return Err(format!(
            "Cardinality bound {bound} must be strictly less than literal count {} for a nontrivial split",
            lits.len()
        ));
    }
    Ok((lits, bound))
}

pub(super) fn format_components_json(rep: &ComponentsReport) -> String {
    let items: Vec<String> = rep
        .components
        .iter()
        .map(|c| {
            format!(
                "{{\"id\":{},\"vars\":{},\"clauses\":{},\"bins\":{},\"sample_vars\":{}}}",
                c.id,
                c.vars,
                c.clauses,
                c.bins,
                json_usize_slice(&c.sample_vars)
            )
        })
        .collect();
    format!(
        "{{\"active_vars\":{},\"total_clauses\":{},\"num_components\":{},\"disconnected\":{},\"largest_var_frac\":{:.4},\"components\":[{}]}}",
        rep.active_vars,
        rep.total_clauses,
        rep.num_components,
        rep.disconnected,
        rep.largest_var_frac,
        items.join(",")
    )
}

pub(super) fn format_components_text(rep: &ComponentsReport) -> String {
    let mut s = format!(
        "components: {} (disconnected={}) | active_vars={} clauses={} largest_frac={:.3}",
        rep.num_components,
        rep.disconnected,
        rep.active_vars,
        rep.total_clauses,
        rep.largest_var_frac
    );
    for c in rep.components.iter().take(12) {
        s.push_str(&format!(
            "\n  c{}: vars={} clauses={} bins={} sample={:?}",
            c.id, c.vars, c.clauses, c.bins, c.sample_vars
        ));
    }
    s
}

#[derive(Clone)]
pub(super) enum SelectorValue {
    Var(usize),
    Lit(i64),
    ErPair {
        v1: usize,
        v2: usize,
        dom_l1: i64,
        dom_l2: i64,
    },
    Lits(Vec<i64>),
}

// Only explicit target failures are recoverable. Parser, policy and
// internal errors default to fatal even when nested inside a try.
#[derive(Debug)]
pub(super) enum StepError {
    Target(&'static str, String),
    Fatal(String),
}
impl From<String> for StepError {
    fn from(s: String) -> Self {
        Self::Fatal(s)
    }
}
impl From<&str> for StepError {
    fn from(s: &str) -> Self {
        Self::Fatal(s.into())
    }
}
impl From<StepError> for String {
    fn from(e: StepError) -> Self {
        match e {
            StepError::Fatal(s) | StepError::Target(_, s) => s,
        }
    }
}

impl SelectorValue {
    // Defer ER polarity until the consuming operation is known.
    pub(super) fn operands(&self, op: &str) -> Vec<i64> {
        match self {
            Self::Var(v) => vec![*v as i64],
            Self::Lit(l) => vec![*l],
            Self::Lits(ls) => ls.clone(),
            Self::ErPair {
                v1,
                v2,
                dom_l1,
                dom_l2,
            } => {
                if matches!(op, "def-xor" | "eqsplit" | "xorsplit" | "fl-local") {
                    vec![*v1 as i64, *v2 as i64]
                } else {
                    vec![*dom_l1, *dom_l2]
                }
            }
        }
    }
}

pub(super) type SelectorCache = flight::Cache;

pub(super) const SUPPORTED_SELECTORS: &str = "@top-amo-var, @top-eo-var, @smallest-eo, @tightest-eo, @top-var, @top-jw, @top-bal-var, @top-big-var, @top-bve-var, @top-bve-shrink, @top-cut-var, @top-wave, @top-wave-var, @top-er, @top-eq, @top-sim-eq, @top-xor3, @top-xor3-miss, @top-bva, @top-bridge, @top-sym, @split:<rule>";

pub(super) fn is_single_lit_selector(sel: &str) -> bool {
    matches!(
        sel,
        "@top-var"
            | "@top-jw"
            | "@top-bal-var"
            | "@top-big-var"
            | "@top-bve-var"
            | "@top-bve-shrink"
            | "@top-amo-var"
            | "@top-eo-var"
            | "@top-cut-var"
            | "@top-wave"
            | "@top-wave-var"
    ) || sel.starts_with("@split:")
}

pub(super) fn parse_selector_token(tok: &str) -> Result<(&str, usize, bool), String> {
    let negate = tok.starts_with("-@");
    let raw = if negate { &tok[1..] } else { tok };
    if !raw.starts_with('@') {
        return Err(format!("Expected a @selector (got '{tok}')"));
    }
    let (sel, rank): (&str, usize) = match raw.split_once('#') {
        Some((name, rk)) => {
            let n = rk
                .parse::<usize>()
                .map_err(|_| format!("Invalid selector rank in '{raw}'"))?;
            if n == 0 {
                return Err(format!("Selector rank is 1-based in '{raw}'"));
            }
            (name, n)
        }
        None => (raw, 1),
    };
    if let Some(rule_name) = sel.strip_prefix("@split:") {
        SplitRule::parse(rule_name).map_err(|e| format!("Unknown selector '{sel}': {e}"))?;
    } else if !matches!(
        sel,
        "@top-var"
            | "@top-jw"
            | "@top-bal-var"
            | "@top-big-var"
            | "@top-bve-var"
            | "@top-bve-shrink"
            | "@top-amo-var"
            | "@top-eo-var"
            | "@top-cut-var"
            | "@top-wave"
            | "@top-wave-var"
            | "@smallest-eo"
            | "@tightest-eo"
            | "@top-er"
            | "@top-eq"
            | "@top-sim-eq"
            | "@top-xor3"
            | "@top-xor3-miss"
            | "@top-bva"
            | "@top-bridge"
            | "@top-sym"
    ) {
        return Err(format!(
            "Unknown selector '{sel}' (supported: {SUPPORTED_SELECTORS}; append #k for 1-based rank)"
        ));
    }
    if negate && !is_single_lit_selector(sel) {
        return Err("Only single-literal selectors accept a minus sign".into());
    }
    Ok((sel, rank, negate))
}

pub(super) fn discover_jw_lits(f: &Formula) -> Vec<i64> {
    let n = f.num_vars;
    let mut pos_w = vec![0u64; n + 1];
    let mut neg_w = vec![0u64; n + 1];
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let w = 1u64 << 16usize.saturating_sub(cl.len().min(16));
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                if lit_is_neg(l) {
                    neg_w[v] = neg_w[v].saturating_add(w);
                } else {
                    pos_w[v] = pos_w[v].saturating_add(w);
                }
            }
        }
    }
    for &l in &f.unit_lits {
        let v = lit_var(l);
        if v > 0 && v <= n {
            let w = 1u64 << 16;
            if lit_is_neg(l) {
                neg_w[v] = neg_w[v].saturating_add(w);
            } else {
                pos_w[v] = pos_w[v].saturating_add(w);
            }
        }
    }
    let mut cands: Vec<(u64, usize, bool, i64)> = Vec::new();
    for v in 1..=n {
        if pos_w[v] > 0 {
            cands.push((pos_w[v], v, false, v as i64));
        }
        if neg_w[v] > 0 {
            cands.push((neg_w[v], v, true, -(v as i64)));
        }
    }
    cands.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    cands.into_iter().map(|c| c.3).collect()
}

pub(super) fn discover_bal_vars(f: &Formula) -> Vec<usize> {
    let n = f.num_vars;
    let mut pos_w = vec![0u64; n + 1];
    let mut neg_w = vec![0u64; n + 1];
    let mut deg = vec![0usize; n + 1];
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let w = 1u64 << 16usize.saturating_sub(cl.len().min(16));
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                deg[v] += 1;
                if lit_is_neg(l) {
                    neg_w[v] = neg_w[v].saturating_add(w);
                } else {
                    pos_w[v] = pos_w[v].saturating_add(w);
                }
            }
        }
    }
    for &l in &f.unit_lits {
        let v = lit_var(l);
        if v > 0 && v <= n {
            deg[v] += 1;
        }
    }
    let mut cands: Vec<(u128, usize, usize)> = (1..=n)
        .filter(|&v| deg[v] > 0)
        .map(|v| ((pos_w[v] as u128) * (neg_w[v] as u128), deg[v], v))
        .collect();
    cands.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.2.cmp(&b.2)));
    cands.into_iter().map(|c| c.2).collect()
}

pub(super) fn discover_big_vars(f: &Formula) -> Vec<usize> {
    let n = f.num_vars;
    let mut bpos = vec![0usize; n + 1];
    let mut bneg = vec![0usize; n + 1];
    let mut deg = vec![0usize; n + 1];
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let is_bin = cl.len() == 2;
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                deg[v] += 1;
                if is_bin {
                    if lit_is_neg(l) {
                        bneg[v] += 1;
                    } else {
                        bpos[v] += 1;
                    }
                }
            }
        }
    }
    let mut cands: Vec<(usize, usize, usize, usize)> = (1..=n)
        .filter(|&v| bpos[v] + bneg[v] > 0)
        .map(|v| (bpos[v] + bneg[v], bpos[v] * bneg[v], deg[v], v))
        .collect();
    cands.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then(b.1.cmp(&a.1))
            .then(b.2.cmp(&a.2))
            .then(a.3.cmp(&b.3))
    });
    cands.into_iter().map(|c| c.3).collect()
}

pub(super) fn discover_bve_vars(f: &Formula, shrink_only: bool) -> Vec<usize> {
    let n = f.num_vars;
    let mut is_unit = vec![false; n + 1];
    for &u in &f.unit_lits {
        let v = lit_var(u);
        if v > 0 && v <= n {
            is_unit[v] = true;
        }
    }
    let mut pos = vec![0usize; n + 1];
    let mut neg = vec![0usize; n + 1];
    for cid in 0..f.num_clauses() {
        for &l in f.clause(cid) {
            let v = lit_var(l);
            if v > 0 && v <= n && !is_unit[v] {
                if lit_is_neg(l) {
                    neg[v] += 1;
                } else {
                    pos[v] += 1;
                }
            }
        }
    }
    let mut cands: Vec<(usize, usize, usize)> = (1..=n)
        .filter(|&v| {
            let deg = pos[v] + neg[v];
            if deg == 0 || is_unit[v] {
                return false;
            }
            if shrink_only {
                pos[v].saturating_mul(neg[v]) <= deg
            } else {
                true
            }
        })
        .map(|v| (pos[v].saturating_mul(neg[v]), pos[v] + neg[v], v))
        .collect();
    cands.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    cands.into_iter().map(|c| c.2).collect()
}

pub(super) fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[derive(Clone, Copy)]
pub(super) enum SimGate {
    And {
        l_out: Lit,
        l_a: Lit,
        l_b: Lit,
    },
    Xor {
        v_a: usize,
        v_b: usize,
        odd_rhs: bool,
    },
}

pub(super) fn discover_sim_eq(
    f: &Formula,
    cost: &mut Work,
    cap: DiscoveryLimit,
) -> Vec<(usize, usize)> {
    let n = f.num_vars;
    cost.word_ops += 2;
    if n < 2 || f.num_clauses() == 0 {
        return Vec::new();
    }
    let mut is_unit = vec![false; n + 1];
    let mut unit_val = vec![false; n + 1];
    cost.bytes_copied += 10 * (n + 1) as u64;
    for &u in &f.unit_lits {
        cost.literal_reads += 1;
        cost.word_ops += 2;
        let v = lit_var(u);
        if v > 0 && v <= n {
            is_unit[v] = true;
            unit_val[v] = !lit_is_neg(u);
        }
    }
    let mut deg = vec![0usize; n + 1];
    let mut bins: BTreeSet<(Lit, Lit)> = BTreeSet::new();
    let mut cl3s: Vec<[Lit; 3]> = Vec::new();
    let mut xor3_masks: BTreeMap<[usize; 3], u8> = BTreeMap::new();

    for cid in 0..f.num_clauses() {
        cost.clause_scans += 1;
        if cap.reached(*cost) {
            return Vec::new();
        }
        let cl = f.clause(cid);
        cost.literal_reads += cl.len() as u64;
        cost.word_ops += cl.len() as u64 + 1;
        for &l in cl {
            let v = lit_var(l);
            if v > 0 && v <= n {
                deg[v] += 1;
            }
        }
        if cl.len() == 2 {
            let (a, b) = (cl[0], cl[1]);
            cost.tree_access(bins.len());
            if bins.insert(if a <= b { (a, b) } else { (b, a) }) {
                cost.bytes_copied += 8;
            }
        } else if cl.len() == 3 {
            cl3s.push([cl[0], cl[1], cl[2]]);
            cost.bytes_copied += 12;
            let mut vs = [lit_var(cl[0]), lit_var(cl[1]), lit_var(cl[2])];
            vs.sort_unstable();
            cost.word_ops += 9;
            if vs[0] < vs[1] && vs[1] < vs[2] && vs[2] <= n {
                let mut mask = 0u8;
                for &l in cl {
                    let v = lit_var(l);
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
                cost.tree_access(xor3_masks.len());
                *xor3_masks.entry(vs).or_insert_with(|| {
                    cost.bytes_copied += 32;
                    0
                }) |= 1u8 << mask;
                cost.bytes_copied += 8;
            }
        }
    }

    let has_bin = |cost: &mut Work, a: Lit, b: Lit| -> bool {
        cost.tree_access(bins.len());
        bins.contains(&if a <= b { (a, b) } else { (b, a) })
    };

    let mut gates: Vec<Option<SimGate>> = vec![None; n + 1];
    cost.bytes_copied += 16 * (n + 1) as u64;
    let mut num_gates = 0u64;
    if !bins.is_empty() {
        for &[c0, c1, c2] in &cl3s {
            if cap.reached(*cost) {
                return Vec::new();
            }
            let perms = [(c2, c0, c1), (c1, c0, c2), (c0, c1, c2)];
            for (l_out, l_a, l_b) in perms {
                cost.word_ops += 4;
                let v_out = lit_var(l_out);
                let va = lit_var(l_a);
                let vb = lit_var(l_b);
                if v_out == 0
                    || v_out > n
                    || is_unit[v_out]
                    || v_out == va
                    || v_out == vb
                    || va == vb
                {
                    continue;
                }
                if gates[v_out].is_none()
                    && has_bin(cost, lit_neg(l_out), lit_neg(l_a))
                    && has_bin(cost, lit_neg(l_out), lit_neg(l_b))
                {
                    gates[v_out] = Some(SimGate::And { l_out, l_a, l_b });
                    num_gates += 1;
                    break;
                }
            }
        }
    }

    const EVEN_MASK: u8 = (1 << 0) | (1 << 3) | (1 << 5) | (1 << 6);
    const ODD_MASK: u8 = !EVEN_MASK;
    for (vs, bits) in xor3_masks {
        cost.word_ops += 4;
        let odd_rhs = if (bits & EVEN_MASK) == EVEN_MASK {
            true
        } else if (bits & ODD_MASK) == ODD_MASK {
            false
        } else {
            continue;
        };
        let mut out_idx = None;
        for idx in (0..3).rev() {
            let v = vs[idx];
            if !is_unit[v] && gates[v].is_none() {
                out_idx = Some(idx);
                break;
            }
        }
        if let Some(oi) = out_idx {
            let v_out = vs[oi];
            let (v_a, v_b) = match oi {
                0 => (vs[1], vs[2]),
                1 => (vs[0], vs[2]),
                _ => (vs[0], vs[1]),
            };
            gates[v_out] = Some(SimGate::Xor { v_a, v_b, odd_rhs });
            num_gates += 1;
        }
    }

    cost.word_ops += num_gates.saturating_mul(4);

    if num_gates == 0 {
        return Vec::new();
    }

    let mut indeg = vec![0usize; n + 1];
    let mut fanout: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    cost.bytes_copied += 16 * (n + 1) as u64;
    for v in 1..=n {
        cost.word_ops += 1;
        if let Some(g) = gates[v] {
            let (a, b) = match g {
                SimGate::And { l_a, l_b, .. } => (lit_var(l_a), lit_var(l_b)),
                SimGate::Xor { v_a, v_b, .. } => (v_a, v_b),
            };
            indeg[v] = 2;
            fanout[a].push(v);
            fanout[b].push(v);
            cost.bytes_copied += 16;
        }
    }

    let mut sig: Vec<[u64; 2]> = vec![[0, 0]; n + 1];
    let mut depth = vec![0usize; n + 1];
    let mut evaluated = vec![false; n + 1];
    let mut queue = std::collections::VecDeque::new();
    cost.bytes_copied += 25 * (n + 1) as u64;

    for v in 1..=n {
        cost.word_ops += 1;
        if is_unit[v] {
            sig[v] = if unit_val[v] {
                [!0u64, !0u64]
            } else {
                [0u64, 0u64]
            };
            evaluated[v] = true;
            queue.push_back(v);
        } else if indeg[v] == 0 {
            let s0 = splitmix64(
                0x51A7_E012_3456_789Au64 ^ (v as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15),
            );
            let s1 = splitmix64(s0 ^ 0xD1B5_4A32_D192_ED03u64);
            sig[v] = [s0, s1];
            evaluated[v] = true;
            queue.push_back(v);
            cost.word_ops += 12;
        }
    }

    let eval_gate = |g: SimGate, sig: &[[u64; 2]]| -> [u64; 2] {
        let lit_sig = |l: Lit| -> [u64; 2] {
            let s = sig[lit_var(l)];
            if lit_is_neg(l) {
                [!s[0], !s[1]]
            } else {
                s
            }
        };
        match g {
            SimGate::And { l_out, l_a, l_b } => {
                let sa = lit_sig(lit_neg(l_a));
                let sb = lit_sig(lit_neg(l_b));
                let out = [sa[0] & sb[0], sa[1] & sb[1]];
                if lit_is_neg(l_out) {
                    [!out[0], !out[1]]
                } else {
                    out
                }
            }
            SimGate::Xor { v_a, v_b, odd_rhs } => {
                let sa = sig[v_a];
                let sb = sig[v_b];
                let mask = if odd_rhs { !0u64 } else { 0u64 };
                [sa[0] ^ sb[0] ^ mask, sa[1] ^ sb[1] ^ mask]
            }
        }
    };

    while let Some(u) = queue.pop_front() {
        cost.word_ops += 1;
        if cap.reached(*cost) {
            return Vec::new();
        }
        for &w in &fanout[u] {
            cost.word_ops += 3;
            if indeg[w] > 0 {
                indeg[w] -= 1;
                if indeg[w] == 0 && !evaluated[w] {
                    if let Some(g) = gates[w] {
                        let (a, b) = match g {
                            SimGate::And { l_a, l_b, .. } => (lit_var(l_a), lit_var(l_b)),
                            SimGate::Xor { v_a, v_b, .. } => (v_a, v_b),
                        };
                        sig[w] = eval_gate(g, &sig);
                        depth[w] = 1 + depth[a].max(depth[b]);
                        evaluated[w] = true;
                        queue.push_back(w);
                        cost.word_ops += 6;
                    }
                }
            }
        }
    }

    let mut buckets: BTreeMap<[u64; 2], Vec<usize>> = BTreeMap::new();
    for v in 1..=n {
        cost.word_ops += 3;
        if deg[v] == 0 || is_unit[v] || !evaluated[v] {
            continue;
        }
        let s = sig[v];
        let inv = [!s[0], !s[1]];
        let canon = if s <= inv { s } else { inv };
        if canon == [0, 0] {
            continue;
        }
        cost.tree_access(buckets.len());
        buckets
            .entry(canon)
            .or_insert_with(|| {
                cost.bytes_copied += 24;
                Vec::new()
            })
            .push(v);
        cost.bytes_copied += 8;
    }

    let mut pairs: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    for (_, vs) in buckets {
        if vs.len() < 2 {
            continue;
        }
        for i in 0..vs.len() {
            for j in (i + 1)..vs.len() {
                if cap.reached(*cost) {
                    return Vec::new();
                }
                cost.word_ops += 3;
                let (v1, v2) = (vs[i], vs[j]);
                let p1 = lit_from_dimacs(v1 as i32);
                let p2 = lit_from_dimacs(v2 as i32);
                let already_eq = (has_bin(cost, p1, lit_neg(p2)) && has_bin(cost, lit_neg(p1), p2))
                    || (has_bin(cost, p1, p2) && has_bin(cost, lit_neg(p1), lit_neg(p2)));
                if already_eq {
                    continue;
                }
                let max_d = depth[v1].max(depth[v2]);
                let min_d = depth[v1].min(depth[v2]);
                cost.bytes_copied += 40;
                pairs.push((max_d, min_d, deg[v1] + deg[v2], v1, v2));
            }
        }
    }
    cost.sort_work(pairs.len(), 40);
    pairs.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then(a.1.cmp(&b.1))
            .then(b.2.cmp(&a.2))
            .then(a.3.cmp(&b.3))
            .then(a.4.cmp(&b.4))
    });
    pairs.into_iter().map(|p| (p.3, p.4)).collect()
}

pub(super) fn discover_cut_vars(
    f: &Formula,
    cost: &mut Work,
    cap: DiscoveryLimit,
) -> Vec<usize> {
    let n = f.num_vars;
    let m = f.num_clauses();
    let total = n + m;
    cost.word_ops += 2;
    if n < 3 || m == 0 {
        return Vec::new();
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); total];
    cost.bytes_copied += 8 * total as u64;
    let mut seen_cl = Vec::new();
    for cid in 0..m {
        cost.clause_scans += 1;
        if cap.reached(*cost) {
            return Vec::new();
        }
        seen_cl.clear();
        let cl = f.clause(cid);
        cost.literal_reads += cl.len() as u64;
        for &l in cl {
            cost.word_ops += 2;
            let v = lit_var(l);
            if v > 0 && v <= n {
                seen_cl.push(v - 1);
            }
        }
        cost.sort_work(seen_cl.len(), 8);
        seen_cl.sort_unstable();
        seen_cl.dedup();
        let cnode = n + cid;
        for &u in &seen_cl {
            adj[u].push(cnode);
            adj[cnode].push(u);
            cost.bytes_copied += 16;
        }
    }

    let mut disc = vec![0usize; total];
    let mut low = vec![0usize; total];
    let mut parent = vec![usize::MAX; total];
    let mut var_sub = vec![0usize; total];
    let mut child_pieces: Vec<Vec<usize>> = vec![Vec::new(); n];
    cost.bytes_copied += 32 * total as u64 + 8 * n as u64;
    let mut timer = 0usize;
    let mut results: Vec<(usize, usize, usize, usize)> = Vec::new();

    for root in 0..n {
        cost.word_ops += 1;
        if disc[root] != 0 || adj[root].is_empty() {
            continue;
        }
        if cap.reached(*cost) {
            return Vec::new();
        }
        let mut comp_var_nodes = Vec::new();
        let mut stack: Vec<(usize, usize)> = vec![(root, 0)];
        timer += 1;
        disc[root] = timer;
        low[root] = timer;
        var_sub[root] = 1;
        comp_var_nodes.push(root);
        cost.scc_vertices += 1;
        cost.bytes_copied += 24;

        while let Some((u, idx)) = stack.last_mut() {
            let u = *u;
            if *idx < adj[u].len() {
                let nb = adj[u][*idx];
                *idx += 1;
                cost.scc_edges += 1;
                if disc[nb] == 0 {
                    parent[nb] = u;
                    timer += 1;
                    disc[nb] = timer;
                    low[nb] = timer;
                    var_sub[nb] = usize::from(nb < n);
                    if nb < n {
                        comp_var_nodes.push(nb);
                    }
                    stack.push((nb, 0));
                    cost.scc_vertices += 1;
                    cost.bytes_copied += 24;
                    if cap.reached(*cost) {
                        return Vec::new();
                    }
                } else if nb != parent[u] && disc[nb] < low[u] {
                    low[u] = disc[nb];
                }
            } else {
                stack.pop();
                let p = parent[u];
                if p != usize::MAX {
                    var_sub[p] += var_sub[u];
                    if low[u] < low[p] {
                        low[p] = low[u];
                    }
                    if p < n && var_sub[u] > 0 && (p == root || low[u] >= disc[p]) {
                        child_pieces[p].push(var_sub[u]);
                        cost.bytes_copied += 8;
                    }
                }
            }
        }

        let comp_vars = var_sub[root];
        for u in comp_var_nodes {
            cost.word_ops += 2;
            let mut pieces = std::mem::take(&mut child_pieces[u]);
            if u != root && !pieces.is_empty() {
                let sum: usize = pieces.iter().sum();
                cost.word_ops += pieces.len() as u64;
                let rem = comp_vars.saturating_sub(1 + sum);
                if rem > 0 {
                    pieces.push(rem);
                }
            }
            if pieces.len() >= 2 {
                let min_side = *pieces.iter().min().unwrap();
                cost.bytes_copied += 32;
                results.push((min_side, pieces.len(), adj[u].len(), u + 1));
            }
        }
    }
    cost.sort_work(results.len(), 32);
    results.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then(b.1.cmp(&a.1))
            .then(b.2.cmp(&a.2))
            .then(a.3.cmp(&b.3))
    });
    results.into_iter().map(|r| r.3).collect()
}

pub(super) fn probe_selector(
    cur: &Formula,
    cfg: &PilotConfig,
    sel: &str,
    rank: usize,
    cost: &mut u64,
    mut cache: Option<&mut SelectorCache>,
) -> Result<Option<SelectorValue>, String> {
    let key = format!("{sel}#{rank}");
    if let Some(c) = cache.as_deref_mut() {
        if let Some(hit) = c.values.get(&(sel.to_string(), rank)) {
            // work-v9: uniform cache-hit streaming cost across all selectors.
            let w = match hit.as_ref() {
                Some(SelectorValue::Lits(xs)) => Work {
                    word_ops: 1,
                    bytes_copied: 8 * xs.len() as u64,
                    ..Default::default()
                },
                Some(SelectorValue::ErPair { .. }) => Work {
                    word_ops: 1,
                    bytes_copied: 32,
                    ..Default::default()
                },
                Some(SelectorValue::Var(_) | SelectorValue::Lit(_)) => Work {
                    word_ops: 1,
                    bytes_copied: 8,
                    ..Default::default()
                },
                None => Work {
                    word_ops: 1,
                    ..Default::default()
                },
            };
            c.profile.bill(&key, &c.owner, w, cost, false);
            let row = c.profile.rows.get_mut(&key).unwrap();
            row.hits += 1;
            row.misses += u64::from(hit.is_none());
            return Ok(hit.clone());
        }
    }
    let idx = rank - 1;
    let cap = DiscoveryLimit {
        remaining: cache
            .as_ref()
            .and_then(|c| c.ceiling.map(|v| v.saturating_sub(*cost))),
        carry: cache.as_ref().map_or(0, |c| c.profile.carry),
    };
    if sel == "@top-sym" {
        let mut w = Work::default();
        let value = if idx == 0 {
            symmetry::discover_pair(cur, 32, &mut w)
                .map(|(u, v)| SelectorValue::Lits(vec![u as i64, v as i64]))
        } else {
            None
        };
        if let Some(c) = cache {
            if value.is_some() {
                w.bytes_copied += 16;
            }
            c.profile.bill(&key, &c.owner, w, cost, false);
            if c.ceiling.is_some_and(|limit| *cost > limit) {
                return Ok(None);
            }
            c.profile.rows.get_mut(&key).unwrap().misses += u64::from(value.is_none());
            c.values.insert((sel.to_owned(), rank), value.clone());
            return Ok(value);
        }
        *cost += w.mem_cost();
        return Ok(value);
    }
    if matches!(
        sel,
        "@top-amo-var" | "@top-eo-var" | "@smallest-eo" | "@tightest-eo"
    ) {
        let mut w = Work::default();
        if let Some(c) = cache {
            let hit = sel != "@top-amo-var" && c.scratch.groups.is_some();
            let value = flight::group(cur, sel, idx, &mut w, &mut c.scratch, cap);
            if let Some(SelectorValue::Lits(xs)) = &value {
                w.bytes_copied += 8 * xs.len() as u64;
            }
            c.profile.bill(&key, &c.owner, w, cost, hit);
            if c.ceiling.is_some_and(|limit| *cost > limit) {
                if !hit {
                    c.scratch.groups = None;
                }
                return Ok(None);
            }
            c.profile.rows.get_mut(&key).unwrap().misses += u64::from(value.is_none());
            c.values.insert((sel.to_owned(), rank), value.clone());
            return Ok(value);
        }
        let value = flight::group(cur, sel, idx, &mut w, &mut Default::default(), cap);
        *cost += w.mem_cost();
        return Ok(value);
    }
    if matches!(
        sel,
        "@top-var"
            | "@top-jw"
            | "@top-bal-var"
            | "@top-big-var"
            | "@top-bve-var"
            | "@top-bve-shrink"
            | "@top-cut-var"
            | "@top-sim-eq"
    ) {
        if let Some(c) = cache.as_deref_mut() {
            if let Some(list) = c.scratch.ranked.get(sel) {
                let hit = list.get(idx).cloned();
                let w = match hit.as_ref() {
                    Some(SelectorValue::Lits(xs)) => Work {
                        word_ops: 1,
                        bytes_copied: 8 * xs.len() as u64,
                        ..Default::default()
                    },
                    Some(SelectorValue::ErPair { .. }) => Work {
                        word_ops: 1,
                        bytes_copied: 32,
                        ..Default::default()
                    },
                    Some(SelectorValue::Var(_) | SelectorValue::Lit(_)) => Work {
                        word_ops: 1,
                        bytes_copied: 8,
                        ..Default::default()
                    },
                    None => Work {
                        word_ops: 1,
                        ..Default::default()
                    },
                };
                c.profile.bill(&key, &c.owner, w, cost, true);
                c.profile.rows.get_mut(&key).unwrap().misses += u64::from(hit.is_none());
                c.values.insert((sel.to_owned(), rank), hit.clone());
                return Ok(hit);
            }
        }
        let mut base_w = if matches!(sel, "@top-sim-eq" | "@top-cut-var") {
            Work::default()
        } else {
            transform_work(cur, None)
        };
        let list: Vec<SelectorValue> = match sel {
            "@top-var" => {
                let (vars, _, _) = top_degree_vars(cur, cur.num_vars.max(rank));
                vars.into_iter().map(SelectorValue::Var).collect()
            }
            "@top-jw" => discover_jw_lits(cur)
                .into_iter()
                .map(SelectorValue::Lit)
                .collect(),
            "@top-bal-var" => discover_bal_vars(cur)
                .into_iter()
                .map(SelectorValue::Var)
                .collect(),
            "@top-big-var" => discover_big_vars(cur)
                .into_iter()
                .map(SelectorValue::Var)
                .collect(),
            "@top-bve-var" => discover_bve_vars(cur, false)
                .into_iter()
                .map(SelectorValue::Var)
                .collect(),
            "@top-bve-shrink" => discover_bve_vars(cur, true)
                .into_iter()
                .map(SelectorValue::Var)
                .collect(),
            "@top-cut-var" => discover_cut_vars(cur, &mut base_w, cap)
                .into_iter()
                .map(SelectorValue::Var)
                .collect(),
            "@top-sim-eq" => discover_sim_eq(cur, &mut base_w, cap)
                .into_iter()
                .map(|(v1, v2)| SelectorValue::Lits(vec![v1 as i64, v2 as i64]))
                .collect(),
            _ => unreachable!(),
        };
        if !matches!(sel, "@top-sim-eq" | "@top-cut-var") {
            base_w.word_ops += (cur.num_vars + cur.input_lits()) as u64;
            base_w.bytes_copied += 8 * (cur.num_vars + 1) as u64;
            adaptive::rank_work(&mut base_w, list.len(), 8);
        }
        let val = list.get(idx).cloned();
        if let Some(c) = cache {
            if let Some(SelectorValue::Lits(xs)) = &val {
                base_w.bytes_copied += 8 * xs.len() as u64;
            }
            c.profile.bill(&key, &c.owner, base_w, cost, false);
            if c.ceiling.is_some_and(|limit| *cost > limit) {
                return Ok(None);
            }
            c.profile.rows.get_mut(&key).unwrap().misses += u64::from(val.is_none());
            c.scratch.ranked.insert(sel.to_owned(), Arc::new(list));
            c.values.insert((sel.to_owned(), rank), val.clone());
        } else {
            *cost += base_w.mem_cost();
        }
        return Ok(val);
    }
    let mut base_w = Work::default();
    let val = if let Some(rule_name) = sel.strip_prefix("@split:") {
        let rule =
            SplitRule::parse(rule_name).map_err(|e| format!("Unknown selector '{sel}': {e}"))?;
        let mut rule_w = Work::default();
        let cubes = metered_split(cur, rule).settle(&mut rule_w);
        base_w = rule_w;
        if cur.unsat_on_load || cur.input_lits() == 0 {
            None
        } else {
            let mut seen = BTreeSet::new();
            let mut lits = Vec::new();
            for cube in cubes.take(64) {
                if let Some(&l) = cube.first() {
                    let d = lit_to_dimacs(l) as i64;
                    base_w.tree_access(seen.len());
                    if seen.insert(d) {
                        base_w.bytes_copied += 8;
                        lits.push(d);
                    }
                }
            }
            lits.get(idx).copied().map(SelectorValue::Lit)
        }
    } else {
        match sel {
            "@top-wave" => {
                let entries = discover_wave(
                    cur,
                    rank,
                    cfg.fl_fss_reach,
                    cfg.fl_fss_metric,
                    cap,
                    &mut base_w,
                );
                entries.get(idx).map(|e| SelectorValue::Lit(e.lit as i64))
            }
            "@top-wave-var" => {
                let entries = discover_wave_vars(
                    cur,
                    rank,
                    cfg.fl_fss_reach,
                    cfg.fl_fss_metric,
                    cap,
                    &mut base_w,
                );
                entries.get(idx).map(|e| SelectorValue::Var(e.var))
            }
            "@top-er" => {
                let (co_pairs, _) = pairs(cur, rank, true, false, &mut base_w, cap);
                co_pairs.get(idx).map(|cp| SelectorValue::ErPair {
                    v1: cp.v1,
                    v2: cp.v2,
                    dom_l1: cp.dom_l1 as i64,
                    dom_l2: cp.dom_l2 as i64,
                })
            }
            "@top-eq" => {
                let (_, bridge_pairs) = pairs(cur, rank, false, true, &mut base_w, cap);
                bridge_pairs
                    .get(idx)
                    .map(|bp| SelectorValue::Lits(vec![bp.v1 as i64, bp.v2 as i64]))
            }
            "@top-xor3" => {
                let (partials, _, _) = motifs(cur, rank, false, &mut base_w, cap);
                partials
                    .get(idx)
                    .map(|p| SelectorValue::Lits(vec![p.v1 as i64, p.v2 as i64, p.v3 as i64]))
            }
            "@top-xor3-miss" => {
                let (partials, _, _) = motifs(cur, rank, false, &mut base_w, cap);
                partials.get(idx).and_then(|p| {
                    p.missing
                        .first()
                        .map(|m| SelectorValue::Lits(vec![m[0] as i64, m[1] as i64, m[2] as i64]))
                })
            }
            "@top-bva" => {
                let entries = discover_bva_previews(
                    cur,
                    rank,
                    cfg.fl_fss_reach,
                    cfg.fl_fss_metric,
                    cap,
                    &mut base_w,
                );
                entries.get(idx).map(|e| {
                    SelectorValue::Lits(e.lits.iter().map(|&l| lit_to_dimacs(l) as i64).collect())
                })
            }
            "@top-bridge" => {
                let entries =
                    crate::pilot_ops::metered_bridges(cur, rank, &mut base_w, |w| cap.reached(w));
                entries.get(idx).map(|e| {
                    SelectorValue::Lits(vec![
                        lit_to_dimacs(e.l1) as i64,
                        lit_to_dimacs(e.l2) as i64,
                    ])
                })
            }
            other => {
                return Err(format!(
                    "Unknown selector '{other}' (supported: {SUPPORTED_SELECTORS}; append #k for 1-based rank)"
                ));
            }
        }
    };
    if let Some(c) = cache {
        if let Some(SelectorValue::Lits(xs)) = &val {
            base_w.bytes_copied += 8 * xs.len() as u64;
        }
        c.profile.bill(&key, &c.owner, base_w, cost, false);
        // Never reuse an incomplete ranking or report a spurious miss.
        if c.ceiling.is_some_and(|limit| *cost > limit) {
            return Ok(None);
        }
        c.profile.rows.get_mut(&key).unwrap().misses += u64::from(val.is_none());
        c.values.insert((sel.to_string(), rank), val.clone());
    } else {
        *cost += base_w.mem_cost();
    }
    Ok(val)
}

pub(super) fn resolve_seq_selectors(
    cur: &Formula,
    cfg: &PilotConfig,
    op: &str,
    rest: &str,
    cost: &mut u64,
) -> Result<String, String> {
    Ok(resolve_seq_selectors_cached(
        cur, cfg, op, rest, cost, None,
    )?)
}

pub(super) fn resolve_seq_selectors_cached(
    cur: &Formula,
    cfg: &PilotConfig,
    op: &str,
    rest: &str,
    cost: &mut u64,
    mut cache: Option<&mut SelectorCache>,
) -> Result<String, StepError> {
    if !rest.contains('@') {
        return Ok(rest.to_string());
    }
    let mut out_tokens: Vec<String> = Vec::new();
    for tok in rest.split_whitespace() {
        let raw = tok.strip_prefix('-').unwrap_or(tok);
        if !raw.starts_with('@') {
            out_tokens.push(tok.to_string());
            continue;
        }
        let (sel, rank, negate) = parse_selector_token(tok)?;
        let val = probe_selector(cur, cfg, sel, rank, cost, cache.as_deref_mut())?;
        if cache
            .as_ref()
            .and_then(|c| c.ceiling)
            .is_some_and(|limit| *cost > limit)
        {
            // Caller checks the budget before interpreting the arguments.
            return Ok(String::new());
        }
        let val = val.ok_or_else(|| {
            StepError::Target(
                "missing_candidate",
                format!("Selector '{raw}' found no candidate"),
            )
        })?;
        out_tokens.extend(val.operands(op).into_iter().map(|v| v.to_string()));
        if negate {
            let last = out_tokens.last_mut().unwrap();
            *last = (-last
                .parse::<i64>()
                .map_err(|_| "Invalid selector literal")?)
            .to_string();
        }
    }
    Ok(out_tokens.join(" "))
}

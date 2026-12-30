//! Pure formula transformation operators and structural analyzers for `--pilot`.
//!
//! Keeps the core solver loop (`rfs.rs`, `reduce.rs`) minimal while enabling
//! simulation of ER/BVA/ITE rewrites, RUP-verified lemma injection, surgical
//! single-pair resolution, hyper-binary resolution (HBR), bipolar bridge
//! compression, clause deletion, autarky checks, generalized k-XOR and
//! cardinality partitions, and connected-component / cut analysis.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, pack_bin, Formula, Lit};
use crate::prop::{cnf_2wl::Cnf2WL, PropResult};
use crate::reduce::{reduce_with_config, LadderSpec, ReduceConfig, ReduceOutcome};
use crate::rfs::{add_clause_to_formula, add_xor3_parity, restrict_formula_lits, transform_work};
use crate::trail::Trail;
use crate::work::Work;

// ============================================================================
// 1. Extended-Resolution / BVA / ITE Rewrites (audited & fixed)
// ============================================================================

/// One-sided Extended-Resolution OR definition: introduces fresh variable `z = num_vars + 1`
/// and rewrites every clause containing both `l1` and `l2` by replacing `{l1, l2}` with `z`,
/// adding ONLY the single reverse clause `(~z \/ l1 \/ l2)` (omitting the two definitional
/// binaries `(~l1 \/ z)`, `(~l2 \/ z)` so `m2` / `fss_deficit` is not artificially deflated).
/// Equisatisfiable: resolving `(~z \/ l1 \/ l2)` with `(z \/ R)` recovers `(l1 \/ l2 \/ R)`.
/// Returns `(new_formula, z, rewritten_clauses)`.
pub fn define_or_onesided(formula: &Formula, l1: Lit, l2: Lit) -> Option<(Formula, usize, usize)> {
    if formula.unsat_on_load {
        return None;
    }
    let v1 = lit_var(l1);
    let v2 = lit_var(l2);
    if v1 == 0 || v2 == 0 || v1 > formula.num_vars || v2 > formula.num_vars || v1 == v2 {
        return None;
    }
    let z = formula.num_vars + 1;
    let zp = lit_pos(z);
    let zn = lit_neg(zp);

    let mut unit_lits = formula.unit_lits.clone();
    let mut z_unit_pos = false;
    let mut lit_slab: Vec<Lit> = Vec::with_capacity(formula.lit_slab.len() + 3);
    let mut clause_offs: Vec<u32> = Vec::with_capacity(formula.clause_offs.len() + 1);
    clause_offs.push(0);
    let mut rewritten = 0usize;
    let mut buf: Vec<Lit> = Vec::new();

    for cid in 0..formula.num_clauses() {
        let cl = formula.clause(cid);
        if cl.contains(&l1) && cl.contains(&l2) {
            buf.clear();
            buf.push(zp);
            for &l in cl {
                if l != l1 && l != l2 {
                    buf.push(l);
                }
            }
            rewritten += 1;
            if buf.len() == 1 {
                if !z_unit_pos {
                    unit_lits.push(zp);
                    z_unit_pos = true;
                }
            } else {
                lit_slab.extend_from_slice(&buf);
                clause_offs.push(lit_slab.len() as u32);
            }
        } else {
            lit_slab.extend_from_slice(cl);
            clause_offs.push(lit_slab.len() as u32);
        }
    }

    // One-sided reverse implication only: (~z \/ l1 \/ l2)
    lit_slab.extend_from_slice(&[zn, l1, l2]);
    clause_offs.push(lit_slab.len() as u32);

    Some((
        Formula {
            num_vars: z,
            lit_slab,
            clause_offs,
            unit_lits,
            unsat_on_load: false,
        },
        z,
        rewritten,
    ))
}

/// Classic one-sided Bounded Variable Addition (BVA, Manthey-Heule-Biere):
/// Given literal set `L = [l_1, ..., l_p]` (`p >= 2`, pairwise distinct variables), finds all
/// canonical remainders `R` (disjoint from `vars(L)`) forming a complete biclique `L x R`
/// (i.e., `(l \/ R)` is in `formula` for every `l` in `L`). Replaces all matched biclique
/// clauses (including duplicates) with `p` binaries `(~z \/ l)` and `q` clauses `(z \/ R)`.
/// Returns `None` if invalid or no biclique (`q == 0`); otherwise `Some((new_formula, z, consumed, q))`.
pub fn define_bva(formula: &Formula, lits: &[Lit]) -> Option<(Formula, usize, usize, usize)> {
    metered_define_bva(formula, lits, &mut Work::default())
}
pub(crate) fn metered_define_bva(
    formula: &Formula,
    lits: &[Lit],
    meter: &mut Work,
) -> Option<(Formula, usize, usize, usize)> {
    if formula.unsat_on_load || lits.len() < 2 {
        return None;
    }
    let p = lits.len();
    let mut vars: Vec<usize> = Vec::with_capacity(p);
    for &l in lits {
        meter.word_ops += 1;
        let v = lit_var(l);
        if v == 0 || v > formula.num_vars || vars.contains(&v) {
            return None;
        }
        vars.push(v);
    }

    // Map canonical remainder R -> [Vec<cid>; p] so duplicate copies of (l_i \/ R) are all consumed.
    let mut by_rem: BTreeMap<Vec<Lit>, Vec<Vec<usize>>> = BTreeMap::new();
    for cid in 0..formula.num_clauses() {
        meter.word_ops += 1;
        let cl = formula.clause(cid);
        let mut matched_idx: Option<usize> = None;
        let mut multi_or_neg = false;
        for &l in cl {
            meter.word_ops += 1;
            let v = lit_var(l);
            if let Some(pos) = vars.iter().position(|&vv| {
                meter.word_ops += 1;
                vv == v
            }) {
                if l == lits[pos] && (matched_idx.is_none() || matched_idx == Some(pos)) {
                    matched_idx = Some(pos);
                } else {
                    multi_or_neg = true;
                    break;
                }
            }
        }
        if multi_or_neg {
            continue;
        }
        if let Some(idx) = matched_idx {
            let target_lit = lits[idx];
            let mut rem: Vec<Lit> = cl.iter().copied().filter(|&l| l != target_lit).collect();
            rem.sort_unstable_by(|a, b| {
                meter.word_ops += 1;
                a.cmp(b)
            });
            rem.dedup();
            meter.bytes_copied += 4 * rem.len() as u64;
            meter.tree_access_slice(by_rem.len(), rem.len() as u64);
            let slots = by_rem.entry(rem).or_insert_with(|| {
                meter.bytes_copied += 24 + 24 * p as u64;
                vec![Vec::new(); p]
            });
            slots[idx].push(cid);
            meter.bytes_copied += 8;
        }
    }

    let mut consumed = vec![false; formula.num_clauses()];
    let mut consumed_count = 0usize;
    let mut unit_lits = formula.unit_lits.clone();
    let mut z_unit_pos = false;
    let z = formula.num_vars + 1;
    let zp = lit_pos(z);
    let zn = lit_neg(zp);
    let mut rem_clauses: Vec<Vec<Lit>> = Vec::new();
    let mut q = 0usize;

    for (rem, slots) in by_rem {
        meter.word_ops += 1;
        if slots.iter().all(|s| !s.is_empty()) {
            for s in slots {
                meter.word_ops += 1;
                for cid in s {
                    meter.word_ops += 1;
                    if !consumed[cid] {
                        consumed[cid] = true;
                        consumed_count += 1;
                    }
                }
            }
            q += 1;
            if rem.is_empty() {
                if !z_unit_pos {
                    unit_lits.push(zp);
                    z_unit_pos = true;
                }
            } else {
                let mut ncl = Vec::with_capacity(rem.len() + 1);
                ncl.push(zp);
                ncl.extend_from_slice(&rem);
                rem_clauses.push(ncl);
            }
        }
    }

    if q == 0 {
        return None;
    }

    let mut lit_slab: Vec<Lit> = Vec::with_capacity(formula.lit_slab.len() + 2 * p);
    let mut clause_offs: Vec<u32> = Vec::with_capacity(formula.clause_offs.len() + p);
    clause_offs.push(0);

    for cid in 0..formula.num_clauses() {
        meter.word_ops += 1;
        if !consumed[cid] {
            lit_slab.extend_from_slice(formula.clause(cid));
            clause_offs.push(lit_slab.len() as u32);
        }
    }
    for cl in &rem_clauses {
        meter.word_ops += 1;
        lit_slab.extend_from_slice(cl);
        clause_offs.push(lit_slab.len() as u32);
    }
    for &l in lits {
        meter.word_ops += 1;
        lit_slab.extend_from_slice(&[zn, l]);
        clause_offs.push(lit_slab.len() as u32);
    }

    Some((
        Formula {
            num_vars: z,
            lit_slab,
            clause_offs,
            unit_lits,
            unsat_on_load: false,
        },
        z,
        consumed_count,
        q,
    ))
}

#[inline]
fn is_tautology(cl: &[Lit]) -> bool {
    for i in 0..cl.len() {
        let neg = lit_neg(cl[i]);
        if cl[i + 1..].contains(&neg) {
            return true;
        }
    }
    false
}

/// Extended-Resolution 3-input multiplexer / ITE definition: introduces fresh variable
/// `z = num_vars + 1` with `z <-> ITE(c, t, e) = (c /\ t) \/ (~c /\ e)` and compresses
/// matching ITE-pair clauses `(~c \/ t \/ R) /\ (c \/ e \/ R)` into `(z \/ R)` and
/// `(~c \/ ~t \/ R) /\ (c \/ ~e \/ R)` into `(~z \/ R)`.
/// Returns `None` if invalid or an immediate unit contradiction on `z` is derived; otherwise
/// `Some((new_formula, z, compressed_pairs))`.
pub fn define_ite(formula: &Formula, c: Lit, t: Lit, e: Lit) -> Option<(Formula, usize, usize)> {
    metered_define_ite(formula, c, t, e, &mut Work::default())
}
pub(crate) fn metered_define_ite(
    formula: &Formula,
    c: Lit,
    t: Lit,
    e: Lit,
    meter: &mut Work,
) -> Option<(Formula, usize, usize)> {
    if formula.unsat_on_load {
        return None;
    }
    let vc = lit_var(c);
    let vt = lit_var(t);
    let ve = lit_var(e);
    if vc == 0
        || vt == 0
        || ve == 0
        || vc > formula.num_vars
        || vt > formula.num_vars
        || ve > formula.num_vars
        || vc == vt
        || vc == ve
        || vt == ve
    {
        return None;
    }
    let z = formula.num_vars + 1;
    let zp = lit_pos(z);
    let zn = lit_neg(zp);
    let cp = c;
    let cn = lit_neg(c);
    let tp = t;
    let tn = lit_neg(t);
    let ep = e;
    let en = lit_neg(e);

    // Slots: 0 = (~c, t), 1 = (c, e), 2 = (~c, ~t), 3 = (c, ~e)
    let mut by_rem: BTreeMap<Vec<Lit>, [Option<usize>; 4]> = BTreeMap::new();
    for cid in 0..formula.num_clauses() {
        meter.word_ops += 1;
        let cl = formula.clause(cid);
        if is_tautology(cl) {
            continue;
        }
        let pairs: [(Lit, Lit, usize); 4] = [(cn, tp, 0), (cp, ep, 1), (cn, tn, 2), (cp, en, 3)];
        for (a, b, slot) in pairs {
            meter.word_ops += 1;
            if cl.contains(&a) && cl.contains(&b) {
                let mut rem: Vec<Lit> = cl.iter().copied().filter(|&l| l != a && l != b).collect();
                rem.sort_unstable_by(|a, b| {
                    meter.word_ops += 1;
                    a.cmp(b)
                });
                rem.dedup();
                meter.tree_access_slice(by_rem.len(), rem.len() as u64);
                let entry = by_rem.entry(rem).or_insert([None; 4]);
                if entry[slot].is_none() {
                    entry[slot] = Some(cid);
                }
            }
        }
    }

    let mut consumed = vec![false; formula.num_clauses()];
    let mut unit_lits = formula.unit_lits.clone();
    let mut z_sign = 0i8;
    let mut extra_clauses: Vec<Vec<Lit>> = Vec::new();
    let mut compressed_pairs = 0usize;

    for (rem, slots) in by_rem {
        meter.word_ops += 1;
        if let (Some(c0), Some(c1)) = (slots[0], slots[1]) {
            if c0 != c1 && !consumed[c0] && !consumed[c1] {
                consumed[c0] = true;
                consumed[c1] = true;
                compressed_pairs += 1;
                if rem.is_empty() {
                    if z_sign == -1 {
                        return None;
                    }
                    if z_sign == 0 {
                        z_sign = 1;
                        unit_lits.push(zp);
                    }
                } else {
                    let mut ncl = Vec::with_capacity(rem.len() + 1);
                    ncl.push(zp);
                    ncl.extend_from_slice(&rem);
                    extra_clauses.push(ncl);
                }
            }
        }
        if let (Some(c2), Some(c3)) = (slots[2], slots[3]) {
            if c2 != c3 && !consumed[c2] && !consumed[c3] {
                consumed[c2] = true;
                consumed[c3] = true;
                compressed_pairs += 1;
                if rem.is_empty() {
                    if z_sign == 1 {
                        return None;
                    }
                    if z_sign == 0 {
                        z_sign = -1;
                        unit_lits.push(zn);
                    }
                } else {
                    let mut ncl = Vec::with_capacity(rem.len() + 1);
                    ncl.push(zn);
                    ncl.extend_from_slice(&rem);
                    extra_clauses.push(ncl);
                }
            }
        }
    }

    let mut lit_slab: Vec<Lit> = Vec::with_capacity(formula.lit_slab.len() + 12);
    let mut clause_offs: Vec<u32> = Vec::with_capacity(formula.clause_offs.len() + 4);
    clause_offs.push(0);

    for cid in 0..formula.num_clauses() {
        meter.word_ops += 1;
        if !consumed[cid] {
            lit_slab.extend_from_slice(formula.clause(cid));
            clause_offs.push(lit_slab.len() as u32);
        }
    }
    for cl in &extra_clauses {
        meter.word_ops += 1;
        lit_slab.extend_from_slice(cl);
        clause_offs.push(lit_slab.len() as u32);
    }

    // Tseitin ITE clauses for z <-> (c /\ t) \/ (~c /\ e)
    let def_clauses: [[Lit; 3]; 4] = [[cn, tn, zp], [cn, tp, zn], [cp, en, zp], [cp, ep, zn]];
    for dc in &def_clauses {
        meter.word_ops += 1;
        lit_slab.extend_from_slice(dc);
        clause_offs.push(lit_slab.len() as u32);
    }

    Some((
        Formula {
            num_vars: z,
            lit_slab,
            clause_offs,
            unit_lits,
            unsat_on_load: false,
        },
        z,
        compressed_pairs,
    ))
}

// ============================================================================
// 2. Direct Lemma Injection & RUP Verification
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RupStatus {
    Rup,
    T0Verified,
    Tautology,
    Unverified,
}

impl RupStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Rup => "RUP",
            Self::T0Verified => "T0_VERIFIED",
            Self::Tautology => "TAUTOLOGY",
            Self::Unverified => "UNVERIFIED",
        }
    }
}

#[derive(Clone, Debug)]
pub struct RupCheckResult {
    pub status: RupStatus,
    pub probe_status: String,
    pub cost: u64,
    pub work: Work,
}

impl RupCheckResult {
    fn new(status: RupStatus, probe: &str, work: Work) -> Self {
        Self {
            status,
            probe_status: probe.into(),
            cost: work.mem_cost(),
            work,
        }
    }

    pub fn is_rup(&self) -> bool {
        matches!(self.status, RupStatus::Rup | RupStatus::Tautology)
    }

    pub(crate) fn move_work(&self, f: &Formula, after: Option<&Formula>) -> Work {
        let mut work = self.work;
        work += transform_work(f, after);
        work
    }
}

/// Strict RUP requires a unit-propagation conflict under the negated clause.
/// A separate T0 fallback can give additional evidence for exploratory use.
#[allow(dead_code)]
pub fn check_clause_rup(f: &Formula, lits: &[Lit]) -> RupCheckResult {
    rup_mode(f, lits, false)
}
pub(crate) fn strict_rup(f: &Formula, lits: &[Lit]) -> RupCheckResult {
    rup_mode(f, lits, true)
}
fn rup_mode(f: &Formula, lits: &[Lit], strict: bool) -> RupCheckResult {
    let mut validation = Work::default();
    let mut seen = BTreeSet::new();
    for &l in lits {
        validation.literal_reads += 1;
        validation.word_ops += 4;
        if lit_var(l) == 0 || lit_var(l) > f.num_vars {
            return RupCheckResult::new(RupStatus::Unverified, "INVALID", validation);
        }
        validation.tree_access(seen.len());
        if seen.contains(&lit_neg(l)) {
            return RupCheckResult::new(RupStatus::Tautology, "TAUTOLOGY", validation);
        }
        validation.tree_access(seen.len());
        seen.insert(l);
    }
    let neg: Vec<_> = seen.into_iter().map(lit_neg).collect();
    let Some(rf) = restrict_formula_lits(f, &neg) else {
        validation += transform_work(f, None);
        return RupCheckResult::new(RupStatus::Rup, "UNSAT(restrict)", validation);
    };
    let mut work = transform_work(f, Some(&rf));
    work += validation;
    if !rf.unit_lits.is_empty() {
        let mut trail = Trail::new(rf.num_vars);
        let mut conflict = rf.unit_lits.iter().any(|&u| trail.enqueue(u).is_err());
        if !conflict {
            // The standalone two-watch engine includes binary clauses. No
            // SCC, equivalence substitution or resolution is permitted here.
            let mut cnf = Cnf2WL::from_formula(&rf);
            conflict = matches!(cnf.propagate(&mut trail), PropResult::Conflict);
            work += cnf.work;
            work.literal_reads += rf.lit_slab.len() as u64;
            work.clause_scans += rf.num_clauses() as u64;
            work.bytes_copied += rf.payload_bytes();
        }
        work.trail_pushes += trail.len() as u64;
        if conflict {
            return RupCheckResult::new(RupStatus::Rup, "UNSAT(up)", work);
        }
    }
    if strict {
        return RupCheckResult::new(RupStatus::Unverified, "NO_CONFLICT(up)", work);
    }
    let bb = Arc::new(GlobalBlackboard::new(rf.num_vars));
    let rcfg = ReduceConfig::full()
        .with_ladder(LadderSpec::parse("none").unwrap())
        .with_fl_fss_reach(None);
    let (outcome, rstats) = reduce_with_config(&rf, &bb, rcfg);
    work += rstats.work;
    let (status, probe) = match outcome {
        ReduceOutcome::Unsat => (RupStatus::T0Verified, "UNSAT(t0)"),
        ReduceOutcome::Sat(_) => (RupStatus::Unverified, "SAT(t0)"),
        ReduceOutcome::Reduced(..) => (RupStatus::Unverified, "UNDECIDED"),
    };
    RupCheckResult::new(status, probe, work)
}

/// Add a single clause/lemma directly to `f` with automatic RUP check.
/// When `require_rup` is true, requires strict RUP or a tautology.
/// Returns `Ok((new_formula_opt, rup_result))` where `new_formula_opt == None` means immediate UNSAT.
pub fn add_lemma_clause(
    f: &Formula,
    lits: &[Lit],
    require_rup: bool,
) -> Result<(Option<Formula>, RupCheckResult), String> {
    if lits.is_empty() {
        return Err("Clause cannot be empty".to_string());
    }
    for &l in lits {
        let v = lit_var(l);
        if v == 0 || v > f.num_vars {
            return Err(format!("Literal var {v} out of range 1..={}", f.num_vars));
        }
    }
    let rup = rup_mode(f, lits, require_rup);
    if require_rup && !rup.is_rup() {
        return Err(format!(
            "Clause refused under --rup: probe returned {} (not RUP)",
            rup.probe_status
        ));
    }
    if rup.status == RupStatus::Tautology {
        return Ok((Some(f.clone()), rup));
    }
    Ok((add_clause_to_formula(f, lits), rup))
}

// ============================================================================
// 3. Surgical Resolution, HBR, Bipolar Bridge Compression & Clause Deletion
// ============================================================================

/// Resolve two clauses `cid1` and `cid2` on their unique complementary pivot literal.
/// Returns `Ok(None)` if empty resolvent or unit contradiction (immediate UNSAT).
/// Otherwise `Ok(Some((new_formula, pivot_var, resolvent, already_present)))`.
pub fn resolve_clause_pair(
    f: &Formula,
    cid1: usize,
    cid2: usize,
) -> Result<Option<(Formula, usize, Vec<Lit>, bool)>, String> {
    metered_resolve_clause_pair(f, cid1, cid2, &mut Work::default())
}

pub(crate) fn metered_resolve_clause_pair(
    f: &Formula,
    cid1: usize,
    cid2: usize,
    meter: &mut Work,
) -> Result<Option<(Formula, usize, Vec<Lit>, bool)>, String> {
    if f.unsat_on_load {
        return Ok(None);
    }
    if cid1 >= f.num_clauses() {
        return Err(format!(
            "Clause ID {cid1} out of range 0..{}",
            f.num_clauses()
        ));
    }
    if cid2 >= f.num_clauses() {
        return Err(format!(
            "Clause ID {cid2} out of range 0..{}",
            f.num_clauses()
        ));
    }
    if cid1 == cid2 {
        return Err("Cannot resolve a clause with itself".to_string());
    }
    let cl1 = f.clause(cid1);
    let cl2 = f.clause(cid2);
    meter.clause_jumps += 2;
    meter.literal_reads += (cl1.len() + cl2.len()) as u64;

    let mut pivot: Option<Lit> = None;
    for &l in cl1 {
        let nl = lit_neg(l);
        if cl2.contains(&nl) {
            if let Some(prev) = pivot {
                if lit_var(prev) != lit_var(l) {
                    return Err(
                        "Resolvent is tautological (multiple complementary literals)".to_string(),
                    );
                }
            } else {
                pivot = Some(l);
            }
        }
    }
    let Some(piv) = pivot else {
        return Err("Clauses share no complementary pivot literal".to_string());
    };
    let npiv = lit_neg(piv);
    let mut resolvent: Vec<Lit> = Vec::with_capacity(cl1.len() + cl2.len());
    for &l in cl1 {
        if l != piv && !resolvent.contains(&l) {
            resolvent.push(l);
        }
    }
    for &l in cl2 {
        if l != npiv {
            if resolvent.contains(&lit_neg(l)) {
                return Err("Resolvent is tautological".to_string());
            }
            if !resolvent.contains(&l) {
                resolvent.push(l);
            }
        }
    }
    resolvent.sort_unstable();
    if resolvent.is_empty() {
        return Ok(None);
    }
    let already = if resolvent.len() == 1 {
        f.unit_lits.contains(&resolvent[0])
    } else {
        let mut found = false;
        for cid in 0..f.num_clauses() {
            let cl = f.clause(cid);
            meter.word_ops += 1;
            if cl.len() == resolvent.len() {
                meter.clause_scans += 1;
                meter.literal_reads += cl.len() as u64;
                let mut sorted = cl.to_vec();
                sorted.sort_unstable();
                if sorted == resolvent {
                    found = true;
                    break;
                }
            }
        }
        found
    };
    if already {
        return Ok(Some((f.clone(), lit_var(piv), resolvent, true)));
    }
    let pv = lit_var(piv);
    match add_clause_to_formula(f, &resolvent) {
        None => Ok(None),
        Some(nf) => Ok(Some((nf, pv, resolvent, false))),
    }
}

/// Build literal-indexed binary adjacency sets and packed binary clause set.
/// `bin_by_lit[l]` contains all literals `u` such that `(l \/ u)` is a binary clause.
fn build_bin_adj_and_set(f: &Formula, meter: &mut Work) -> (Vec<BTreeSet<Lit>>, BTreeSet<u64>) {
    let mut bin_by_lit: Vec<BTreeSet<Lit>> = vec![BTreeSet::new(); 2 * (f.num_vars + 1)];
    let mut existing_bins: BTreeSet<u64> = BTreeSet::new();
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        meter.word_ops += 1;
        if cl.len() != 2 { continue; }
        meter.clause_scans += 1;
        meter.literal_reads += 2;
        if lit_var(cl[0]) != lit_var(cl[1]) {
            let (a, b) = (cl[0], cl[1]);
            let ai = a as usize;
            let bi = b as usize;
            if ai < bin_by_lit.len() && bi < bin_by_lit.len() {
                meter.tree_access(bin_by_lit[ai].len());
                bin_by_lit[ai].insert(b);
                meter.tree_access(bin_by_lit[bi].len());
                bin_by_lit[bi].insert(a);
                meter.tree_access(existing_bins.len());
                existing_bins.insert(pack_bin(a, b));
            }
        }
    }
    (bin_by_lit, existing_bins)
}

fn push_unit_checked(
    u: Lit,
    unit_signs: &mut [i8],
    unit_lits: &mut Vec<Lit>,
    added_units: &mut usize,
) -> bool {
    let v = lit_var(u);
    let s = if lit_is_neg(u) { -1i8 } else { 1i8 };
    if unit_signs[v] != 0 {
        unit_signs[v] == s
    } else {
        unit_signs[v] = s;
        unit_lits.push(u);
        *added_units += 1;
        true
    }
}

fn init_unit_signs(f: &Formula) -> Option<(Vec<i8>, Vec<Lit>)> {
    let mut unit_signs = vec![0i8; f.num_vars + 1];
    let mut unit_lits = Vec::with_capacity(f.unit_lits.len());
    for &u in &f.unit_lits {
        let v = lit_var(u);
        if v == 0 || v > f.num_vars {
            continue;
        }
        let s = if lit_is_neg(u) { -1i8 } else { 1i8 };
        if unit_signs[v] != 0 {
            if unit_signs[v] != s {
                return None;
            }
        } else {
            unit_signs[v] = s;
            unit_lits.push(u);
        }
    }
    Some((unit_signs, unit_lits))
}

/// Apply targeted Hyper-Binary Resolution on literal pair `(l1, l2)`:
/// for every 3-clause `(l1 v l2 v w)` and every shared binary consequent `u` with
/// `(~l1 v u)` and `(~l2 v u)`, derives `(w v u)` (or unit `u` if `w == u`).
/// Returns `Ok(None)` on immediate unit contradiction.
/// Otherwise `Ok(Some((new_formula, added_bins, added_units)))`.
pub fn apply_hbr_pair(
    f: &Formula,
    l1: Lit,
    l2: Lit,
) -> Result<Option<(Formula, usize, usize)>, String> {
    metered_apply_hbr_pair(f, l1, l2, &mut Work::default())
}

pub(crate) fn metered_apply_hbr_pair(
    f: &Formula,
    l1: Lit,
    l2: Lit,
    meter: &mut Work,
) -> Result<Option<(Formula, usize, usize)>, String> {
    if f.unsat_on_load {
        return Ok(None);
    }
    let v1 = lit_var(l1);
    let v2 = lit_var(l2);
    if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars || v1 == v2 {
        return Err("HBR requires two literals on distinct valid variables".to_string());
    }
    let (bin_by_lit, mut existing_bins) = build_bin_adj_and_set(f, meter);
    let nl1 = lit_neg(l1) as usize;
    let nl2 = lit_neg(l2) as usize;

    let mut w_set: BTreeSet<Lit> = BTreeSet::new();
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        meter.word_ops += 1;
        if cl.len() != 3 { continue; }
        meter.clause_scans += 1;
        meter.literal_reads += 3;
        if cl.contains(&l1) && cl.contains(&l2) {
            for &x in cl {
                let vx = lit_var(x);
                if vx != v1 && vx != v2 {
                    meter.tree_access(w_set.len());
                    w_set.insert(x);
                }
            }
        }
    }
    let u_set: Vec<Lit> = bin_by_lit[nl1]
        .intersection(&bin_by_lit[nl2])
        .copied()
        .filter(|&u| lit_var(u) != v1 && lit_var(u) != v2)
        .collect();

    let Some((mut unit_signs, mut unit_lits)) = init_unit_signs(f) else {
        return Ok(None);
    };
    let mut new_bins: Vec<[Lit; 2]> = Vec::new();
    let mut added_units = 0usize;

    for &w in &w_set {
        for &u in &u_set {
            if w == lit_neg(u) {
                continue;
            }
            if w == u {
                if !push_unit_checked(u, &mut unit_signs, &mut unit_lits, &mut added_units) {
                    return Ok(None);
                }
            } else {
                let packed = pack_bin(w, u);
                meter.tree_access(existing_bins.len());
                if existing_bins.insert(packed) {
                    new_bins.push([w, u]);
                }
            }
        }
    }

    let added_bins = new_bins.len();
    let mut lit_slab = f.lit_slab.clone();
    let mut clause_offs = f.clause_offs.clone();
    lit_slab.reserve(added_bins * 2);
    clause_offs.reserve(added_bins);
    for b in &new_bins {
        lit_slab.extend_from_slice(b);
        clause_offs.push(lit_slab.len() as u32);
    }

    Ok(Some((
        Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits,
            unsat_on_load: false,
        },
        added_bins,
        added_units,
    )))
}

/// Scan all clauses of length `3..=6` and derive new hyper-binary / unit consequences
/// up to `max_add` total additions. Returns `None` on immediate unit contradiction.
pub fn apply_hbr_all(f: &Formula, max_add: usize) -> Option<(Formula, usize, usize)> {
    metered_apply_hbr_all(f, max_add, &mut Work::default())
}
pub(crate) fn metered_apply_hbr_all(
    f: &Formula,
    max_add: usize,
    meter: &mut Work,
) -> Option<(Formula, usize, usize)> {
    if f.unsat_on_load {
        return None;
    }
    let (bin_by_lit, mut existing_bins) = build_bin_adj_and_set(f, meter);
    let (mut unit_signs, mut unit_lits) = init_unit_signs(f)?;
    let mut new_bins: Vec<[Lit; 2]> = Vec::new();
    let mut added_units = 0usize;

    'outer: for cid in 0..f.num_clauses() {
        meter.word_ops += 1;
        let cl = f.clause(cid);
        if !(3..=6).contains(&cl.len()) || is_tautology(cl) {
            continue;
        }
        for j in 0..cl.len() {
            meter.word_ops += 1;
            let w = cl[j];
            let mut inter: Option<Vec<Lit>> = None;
            for (i, &l) in cl.iter().enumerate() {
                meter.word_ops += 1;
                if i == j {
                    continue;
                }
                let nl = lit_neg(l) as usize;
                let adj = &bin_by_lit[nl];
                if adj.is_empty() {
                    inter = Some(Vec::new());
                    break;
                }
                inter = Some(match inter {
                    None => adj
                        .iter()
                        .copied()
                        .inspect(|_| meter.binary_edges += 1)
                        .collect(),
                    Some(prev) => prev
                        .into_iter()
                        .filter(|u| {
                            meter.binary_edges += 1;
                            meter.tree_access(adj.len());
                            adj.contains(u)
                        })
                        .collect(),
                });
                if inter.as_ref().is_some_and(|v| v.is_empty()) {
                    break;
                }
            }
            if let Some(u_list) = inter {
                for u in u_list {
                    meter.word_ops += 1;
                    if new_bins.len() + added_units >= max_add {
                        break 'outer;
                    }
                    if w == lit_neg(u) {
                        continue;
                    }
                    if w == u {
                        if !push_unit_checked(u, &mut unit_signs, &mut unit_lits, &mut added_units)
                        {
                            return None;
                        }
                    } else {
                        let packed = pack_bin(w, u);
                        meter.tree_access(existing_bins.len());
                        if existing_bins.insert(packed) {
                            new_bins.push([w, u]);
                        }
                    }
                }
            }
        }
    }

    let added_bins = new_bins.len();
    let mut lit_slab = f.lit_slab.clone();
    let mut clause_offs = f.clause_offs.clone();
    lit_slab.reserve(added_bins * 2);
    clause_offs.reserve(added_bins);
    for b in &new_bins {
        meter.word_ops += 1;
        lit_slab.extend_from_slice(b);
        clause_offs.push(lit_slab.len() as u32);
    }

    Some((
        Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits,
            unsat_on_load: false,
        },
        added_bins,
        added_units,
    ))
}

#[derive(Clone, Debug)]
pub struct BridgeCandidate {
    pub l1: Lit,
    pub l2: Lit,
    pub c_pos: usize,
    pub c_neg: usize,
    pub hbr_pairs: usize,
    pub factor_bins: usize,
    pub use_factorize: bool,
    pub d_m2_eff: f64,
}

#[derive(Clone, Debug)]
pub enum BridgeResult {
    Hbr {
        formula: Formula,
        added_bins: usize,
        added_units: usize,
        c_pos: usize,
        c_neg: usize,
    },
    Factorized {
        formula: Formula,
        z: usize,
        rewritten: usize,
        c_pos: usize,
        c_neg: usize,
    },
}

/// Apply bipolar `def-or` bridge compression on `(l1, l2)`:
/// Let `W = { w | 3-clause (l1 v l2 v w) }` (`c_pos = |W|`) and
/// `U = { u | binaries (~l1 v u) and (~l2 v u) }` (`c_neg = |U|`).
/// - If `c_pos * c_neg <= c_pos + c_neg`, emit explicit HBR binaries/units directly.
/// - Otherwise, factorize through a fresh one-sided ER variable `z => l1 v l2`,
///   rewriting every clause containing `{l1, l2}` to `(z v R)` and appending
///   `(~z v l1 v l2)` plus `(~z v u)` for each `u in U`.
pub fn apply_bridge(f: &Formula, l1: Lit, l2: Lit) -> Result<Option<BridgeResult>, String> {
    metered_apply_bridge(f, l1, l2, &mut Work::default())
}

pub(crate) fn metered_apply_bridge(f: &Formula, l1: Lit, l2: Lit, meter: &mut Work) -> Result<Option<BridgeResult>, String> {
    if f.unsat_on_load {
        return Ok(None);
    }
    let v1 = lit_var(l1);
    let v2 = lit_var(l2);
    if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars || v1 == v2 {
        return Err("bridge requires two literals on distinct valid variables".to_string());
    }
    let (bin_by_lit, _) = build_bin_adj_and_set(f, meter);
    let mut w_set: BTreeSet<Lit> = BTreeSet::new();
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        meter.word_ops += 1;
        if cl.len() != 3 { continue; }
        meter.clause_scans += 1;
        meter.literal_reads += 3;
        if cl.contains(&l1) && cl.contains(&l2) {
            for &x in cl {
                let vx = lit_var(x);
                if vx != v1 && vx != v2 {
                    meter.tree_access(w_set.len());
                    w_set.insert(x);
                }
            }
        }
    }
    let u_list: Vec<Lit> = bin_by_lit[lit_neg(l1) as usize]
        .intersection(&bin_by_lit[lit_neg(l2) as usize])
        .copied()
        .filter(|&u| lit_var(u) != v1 && lit_var(u) != v2)
        .collect();
    let c_pos = w_set.len();
    let c_neg = u_list.len();
    if c_pos == 0 || c_neg == 0 {
        return Err("No bipolar bridge for pair (requires c_+ >= 1 and c_- >= 1)".to_string());
    }
    if c_pos * c_neg <= c_pos + c_neg {
        match metered_apply_hbr_pair(f, l1, l2, meter)? {
            None => Ok(None),
            Some((formula, added_bins, added_units)) => Ok(Some(BridgeResult::Hbr {
                formula,
                added_bins,
                added_units,
                c_pos,
                c_neg,
            })),
        }
    } else {
        let Some((mut nf, z, rewritten)) = define_or_onesided(f, l1, l2) else {
            return Ok(None);
        };
        let zn = lit_neg(lit_pos(z));
        nf.lit_slab.reserve(c_neg * 2);
        nf.clause_offs.reserve(c_neg);
        for &u in &u_list {
            nf.lit_slab.extend_from_slice(&[zn, u]);
            nf.clause_offs.push(nf.lit_slab.len() as u32);
        }
        Ok(Some(BridgeResult::Factorized {
            formula: nf,
            z,
            rewritten,
            c_pos,
            c_neg,
        }))
    }
}

/// Discover top-`k` bipolar bridge candidates ranked by exact `Delta m2_eff`.
pub fn discover_bridges(f: &Formula, k: usize) -> Vec<BridgeCandidate> {
    metered_bridges(f, k, &mut Work::default(), |_| false)
}
pub(crate) fn metered_bridges(
    f: &Formula,
    k: usize,
    w: &mut Work,
    stop: impl Fn(Work) -> bool,
) -> Vec<BridgeCandidate> {
    let num_lits = 2 * (f.num_vars + 1);
    let mut bin_by_lit: Vec<BTreeSet<Lit>> = vec![BTreeSet::new(); num_lits];
    w.bytes_copied += 8 * num_lits as u64;
    let mut bin_count = 0usize;
    for cid in 0..f.num_clauses() {
        if stop(*w) {
            return Vec::new();
        }
        let mut view = crate::lit::MeteredFormula::new(f, w);
        let mut cl = view.scan_clause(cid);
        let mut len = 0usize;
        let mut l0 = 0;
        let mut l1 = 0;
        for l in cl.iter() {
            if len == 0 {
                l0 = l;
            } else if len == 1 {
                l1 = l;
            } else {
                len = 3;
                break;
            }
            len += 1;
        }
        w.word_ops += 2;
        if len == 2 && lit_var(l0) != lit_var(l1) {
            let ai = l0 as usize;
            let bi = l1 as usize;
            if ai < num_lits && bi < num_lits {
                w.tree_access(bin_by_lit[ai].len());
                if bin_by_lit[ai].insert(l1) {
                    w.bytes_copied += 4;
                }
                w.tree_access(bin_by_lit[bi].len());
                if bin_by_lit[bi].insert(l0) {
                    w.bytes_copied += 4;
                }
                bin_count += 1;
            }
        }
    }
    if bin_count == 0 {
        return Vec::new();
    }
    let base_eff = crate::reduce::metered_binary_count(f, w);
    let mut pair_w: BTreeMap<(Lit, Lit), BTreeSet<Lit>> = BTreeMap::new();

    for cid in 0..f.num_clauses() {
        if stop(*w) {
            return Vec::new();
        }
        let mut lits = [0u32; 3];
        let mut len = 0usize;
        {
            let mut view = crate::lit::MeteredFormula::new(f, w);
            let mut cl = view.scan_clause(cid);
            for l in cl.iter() {
                if len < 3 {
                    lits[len] = l;
                }
                len += 1;
                if len > 3 {
                    break;
                }
            }
        }
        w.word_ops += 2;
        if len != 3 || is_tautology(&lits) {
            continue;
        }
        lits.sort_unstable();
        w.word_ops += 6;
        if lit_var(lits[0]) == lit_var(lits[1]) || lit_var(lits[1]) == lit_var(lits[2]) {
            continue;
        }
        for (pair, other) in [
            ((lits[0], lits[1]), lits[2]),
            ((lits[0], lits[2]), lits[1]),
            ((lits[1], lits[2]), lits[0]),
        ] {
            w.tree_access(pair_w.len());
            let set = pair_w.entry(pair).or_insert_with(|| {
                w.bytes_copied += 24;
                BTreeSet::new()
            });
            w.tree_access(set.len());
            if set.insert(other) {
                w.bytes_copied += 4;
            }
        }
    }

    let mut raw: Vec<(Lit, Lit, usize, usize)> = Vec::new();
    for ((l1, l2), w_set) in pair_w {
        if stop(*w) {
            return Vec::new();
        }
        let v1 = lit_var(l1);
        let v2 = lit_var(l2);
        let c_pos = w_set.len();
        w.word_ops += 3;
        if c_pos == 0 {
            continue;
        }
        let nl1 = lit_neg(l1) as usize;
        let nl2 = lit_neg(l2) as usize;
        let s1 = &bin_by_lit[nl1];
        let s2 = &bin_by_lit[nl2];
        w.binary_edges += (s1.len() + s2.len()) as u64;
        w.word_ops += (s1.len() + s2.len()) as u64;
        let c_neg = s1
            .intersection(s2)
            .filter(|&&u| lit_var(u) != v1 && lit_var(u) != v2)
            .count();
        if c_neg >= 1 {
            w.bytes_copied += 24;
            raw.push((l1, l2, c_pos, c_neg));
        }
    }
    w.sort_work(raw.len(), 24);
    raw.sort_by(|a, b| {
        (b.2 * b.3)
            .cmp(&(a.2 * a.3))
            .then_with(|| (a.0, a.1).cmp(&(b.0, b.1)))
    });
    raw.truncate(128); // Rank a fixed shortlist regardless of output length.

    let mut out: Vec<BridgeCandidate> = Vec::with_capacity(raw.len());
    for (l1, l2, c_pos, c_neg) in raw {
        if stop(*w) {
            break;
        }
        w.word_ops += 4;
        let hbr_pairs = c_pos * c_neg;
        let factor_bins = c_pos + c_neg;
        let use_factorize = hbr_pairs > factor_bins;
        let d_m2_eff = match apply_bridge(f, l1, l2) {
            Ok(Some(BridgeResult::Hbr { formula, .. }))
            | Ok(Some(BridgeResult::Factorized { formula, .. })) => {
                *w += transform_work(f, Some(&formula));
                crate::reduce::metered_binary_count(&formula, w) - base_eff
            }
            _ => {
                *w += transform_work(f, None);
                0.0
            }
        };
        w.bytes_copied += 48;
        out.push(BridgeCandidate {
            l1,
            l2,
            c_pos,
            c_neg,
            hbr_pairs,
            factor_bins,
            use_factorize,
            d_m2_eff,
        });
    }
    w.sort_work(out.len(), 48);
    out.sort_by(|a, b| {
        b.d_m2_eff
            .total_cmp(&a.d_m2_eff)
            .then_with(|| b.hbr_pairs.cmp(&a.hbr_pairs))
            .then_with(|| (a.l1, a.l2).cmp(&(b.l1, b.l2)))
    });
    out.truncate(k.max(1));
    out
}

/// Delete clause `cid` from `f` and check whether the removed clause is RUP-redundant
/// in the remaining formula. If `require_rup` is true, refuses non-RUP deletions.
pub fn delete_clause(
    f: &Formula,
    cid: usize,
    require_rup: bool,
) -> Result<(Formula, Vec<Lit>, RupCheckResult), String> {
    delete_mode(f, cid, require_rup, require_rup)
}
pub(crate) fn delete_mode(
    f: &Formula,
    cid: usize,
    require_rup: bool,
    strict: bool,
) -> Result<(Formula, Vec<Lit>, RupCheckResult), String> {
    if cid >= f.num_clauses() {
        return Err(format!(
            "Clause ID {cid} out of range 0..{}",
            f.num_clauses()
        ));
    }
    let removed = f.clause(cid).to_vec();
    let mut lit_slab: Vec<Lit> = Vec::with_capacity(f.lit_slab.len().saturating_sub(removed.len()));
    let mut clause_offs: Vec<u32> = Vec::with_capacity(f.clause_offs.len().saturating_sub(1));
    clause_offs.push(0);
    for i in 0..f.num_clauses() {
        if i == cid {
            continue;
        }
        lit_slab.extend_from_slice(f.clause(i));
        clause_offs.push(lit_slab.len() as u32);
    }
    let nf = Formula {
        num_vars: f.num_vars,
        lit_slab,
        clause_offs,
        unit_lits: f.unit_lits.clone(),
        unsat_on_load: f.unsat_on_load,
    };
    let rup = rup_mode(&nf, &removed, strict);
    if require_rup && !rup.is_rup() {
        return Err(format!(
            "Clause deletion refused under --rup: clause {cid} is not RUP ({})",
            rup.probe_status
        ));
    }
    Ok((nf, removed, rup))
}

// ============================================================================
// 4. Autarky Check
// ============================================================================

/// Returns `true` iff assigning all literals in `lits` true is a sound autarky of `f`:
/// consistent, does not falsify any unit literal, and touches no clause without satisfying it.
pub fn is_autarky(f: &Formula, lits: &[Lit]) -> bool {
    let mut assigned = vec![0i8; f.num_vars + 1];
    for &l in lits {
        let v = lit_var(l);
        if v == 0 || v > f.num_vars {
            return false;
        }
        let s = if lit_is_neg(l) { -1i8 } else { 1i8 };
        if assigned[v] != 0 && assigned[v] != s {
            return false;
        }
        assigned[v] = s;
    }
    for &u in &f.unit_lits {
        let v = lit_var(u);
        if v <= f.num_vars {
            let s = if lit_is_neg(u) { -1i8 } else { 1i8 };
            if assigned[v] == -s {
                return false;
            }
        }
    }
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let mut falsified = false;
        let mut satisfied = false;
        for &l in cl {
            let v = lit_var(l);
            if v <= f.num_vars {
                let s = if lit_is_neg(l) { -1i8 } else { 1i8 };
                if assigned[v] == s {
                    satisfied = true;
                    break;
                } else if assigned[v] == -s {
                    falsified = true;
                }
            }
        }
        if falsified && !satisfied {
            return false;
        }
    }
    true
}

// ============================================================================
// 5. Generalized k-XOR & Cardinality Constraints
// ============================================================================

fn append_xor_exact_clauses(
    lit_slab: &mut Vec<Lit>,
    clause_offs: &mut Vec<u32>,
    vars: &[usize],
    odd: bool,
) -> usize {
    let k = vars.len();
    let target_parity = u32::from(odd);
    let total = 1u32 << k;
    let mut added = 0usize;
    // Bit i of mask is 1 => literal i is negated, so the clause forbids x_i == ((mask >> i) & 1).
    // Forbidden assignment parity is mask.count_ones() & 1. Forbid all masks whose parity != odd.
    for mask in 0..total {
        if (mask.count_ones() & 1) != target_parity {
            for (i, &v) in vars.iter().enumerate() {
                let lit = if (mask & (1 << i)) != 0 {
                    lit_neg(lit_pos(v))
                } else {
                    lit_pos(v)
                };
                lit_slab.push(lit);
            }
            clause_offs.push(lit_slab.len() as u32);
            added += 1;
        }
    }
    added
}

/// Append a generalized `k`-XOR parity constraint `x_{v_1} ^ ... ^ x_{v_k} == odd` to `f`.
/// - `k == 2`: 2 binary clauses, 0 aux vars.
/// - `k == 3`: delegates to `add_xor3_parity` (4 3-clauses, 0 aux vars).
/// - `k == 4`: 8 4-clauses (directly recognized by `WatchedXor`), 0 aux vars.
/// - `k >= 5`: Tseitin 3-XOR chain with `k - 3` fresh auxiliary variables (`4 * (k - 2)` 3-clauses).
/// Returns `Ok(Some((new_formula, aux_vars, clauses_added)))` or `Ok(None)` if `f` is already UNSAT.
pub fn add_xor_parity(
    f: &Formula,
    vars: &[usize],
    odd: bool,
) -> Result<Option<(Formula, Vec<usize>, usize)>, String> {
    if vars.len() < 2 {
        return Err("XOR constraint requires at least 2 variables".to_string());
    }
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    for &v in vars {
        if v == 0 || v > f.num_vars {
            return Err(format!("Variable {v} out of range 1..={}", f.num_vars));
        }
        if !seen.insert(v) {
            return Err(format!("Duplicate variable {v} in XOR constraint"));
        }
    }
    if f.unsat_on_load {
        return Ok(None);
    }
    let k = vars.len();
    if k == 3 {
        return Ok(add_xor3_parity(f, vars[0], vars[1], vars[2], odd).map(|nf| (nf, Vec::new(), 4)));
    }
    if k == 2 || k == 4 {
        let mut nf = f.clone();
        let added = append_xor_exact_clauses(&mut nf.lit_slab, &mut nf.clause_offs, vars, odd);
        return Ok(Some((nf, Vec::new(), added)));
    }
    // k >= 5: chain of 3-XORs with k - 3 aux variables z_0..z_{k-4}
    let n_aux = k - 3;
    let mut aux_vars = Vec::with_capacity(n_aux);
    let mut nf = f.clone();
    for i in 0..n_aux {
        aux_vars.push(f.num_vars + 1 + i);
    }
    nf.num_vars = f.num_vars + n_aux;
    let mut added = 0usize;
    // Block 0: v_0 ^ v_1 ^ z_0 == 0
    added += append_xor_exact_clauses(
        &mut nf.lit_slab,
        &mut nf.clause_offs,
        &[vars[0], vars[1], aux_vars[0]],
        false,
    );
    // Intermediate blocks: z_{i-1} ^ v_{i+1} ^ z_i == 0
    for i in 1..n_aux {
        added += append_xor_exact_clauses(
            &mut nf.lit_slab,
            &mut nf.clause_offs,
            &[aux_vars[i - 1], vars[i + 1], aux_vars[i]],
            false,
        );
    }
    // Final block: z_{k-4} ^ v_{k-2} ^ v_{k-1} == odd
    added += append_xor_exact_clauses(
        &mut nf.lit_slab,
        &mut nf.clause_offs,
        &[aux_vars[n_aux - 1], vars[k - 2], vars[k - 1]],
        odd,
    );
    Ok(Some((nf, aux_vars, added)))
}

pub(crate) fn validate_distinct_lits(f: &Formula, lits: &[Lit], label: &str) -> Result<(), String> {
    if lits.len() < 2 {
        return Err(format!("{label} requires at least 2 literals"));
    }
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    for &l in lits {
        let v = lit_var(l);
        if v == 0 || v > f.num_vars {
            return Err(format!("Literal var {v} out of range 1..={}", f.num_vars));
        }
        if !seen.insert(v) {
            return Err(format!("Duplicate variable {v} in {label}"));
        }
    }
    Ok(())
}

/// Append an AtMost-`bound` cardinality constraint `sum(lits) <= bound` to `f`.
/// Uses direct encoding for trivial cases and a triangular Sinz sequential counter otherwise.
/// Returns `Ok(Some((new_formula, aux_vars, clauses_added)))` or `Ok(None)` on immediate UNSAT.
pub fn add_at_most_k(
    f: &Formula,
    lits: &[Lit],
    bound: usize,
) -> Result<Option<(Formula, Vec<usize>, usize)>, String> {
    validate_distinct_lits(f, lits, "AtMost-k")?;
    if f.unsat_on_load {
        return Ok(None);
    }
    let k = lits.len();
    if bound >= k {
        return Ok(Some((f.clone(), Vec::new(), 0)));
    }
    if bound == 0 {
        let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
        return Ok(restrict_formula_lits(f, &neg).map(|nf| (nf, Vec::new(), 0)));
    }
    if bound == k - 1 {
        let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
        return Ok(add_clause_to_formula(f, &neg).map(|nf| (nf, Vec::new(), 1)));
    }
    if bound == 1 && k <= 6 {
        let mut nf = f.clone();
        let mut added = 0usize;
        for i in 0..k {
            for j in (i + 1)..k {
                nf.lit_slab
                    .extend_from_slice(&[lit_neg(lits[i]), lit_neg(lits[j])]);
                nf.clause_offs.push(nf.lit_slab.len() as u32);
                added += 1;
            }
        }
        return Ok(Some((nf, Vec::new(), added)));
    }

    // Triangular Sinz sequential counter:
    // s[i][j] (1-indexed j in 1..=(i+1).min(bound)) for i in 0..(k - 1).
    let mut next_var = f.num_vars + 1;
    let mut aux_vars: Vec<usize> = Vec::new();
    let mut s: Vec<Vec<Lit>> = Vec::with_capacity(k - 1);
    for i in 0..(k - 1) {
        let cols = (i + 1).min(bound);
        let mut row = Vec::with_capacity(cols + 1);
        row.push(0); // dummy index 0
        for _ in 1..=cols {
            let v = next_var;
            next_var += 1;
            aux_vars.push(v);
            row.push(lit_pos(v));
        }
        s.push(row);
    }

    let mut nf = f.clone();
    nf.num_vars = next_var - 1;
    let mut added = 0usize;

    let mut push_cl = |cl: &[Lit]| {
        nf.lit_slab.extend_from_slice(cl);
        nf.clause_offs.push(nf.lit_slab.len() as u32);
        added += 1;
    };

    for i in 0..(k - 1) {
        let nli = lit_neg(lits[i]);
        // Base: l_i -> s[i][1]
        push_cl(&[nli, s[i][1]]);
        if i > 0 {
            let prev_cols = i.min(bound);
            // Carry: s[i-1][j] -> s[i][j]
            for j in 1..=prev_cols {
                push_cl(&[lit_neg(s[i - 1][j]), s[i][j]]);
            }
            // Increment: l_i /\ s[i-1][j-1] -> s[i][j]
            let cur_cols = (i + 1).min(bound);
            for j in 2..=cur_cols {
                push_cl(&[nli, lit_neg(s[i - 1][j - 1]), s[i][j]]);
            }
            // Overflow guard: ~(l_i /\ s[i-1][bound])
            if i >= bound {
                push_cl(&[nli, lit_neg(s[i - 1][bound])]);
            }
        }
    }
    // Final overflow guard for l_{k-1}
    push_cl(&[lit_neg(lits[k - 1]), lit_neg(s[k - 2][bound])]);

    Ok(Some((nf, aux_vars, added)))
}

/// Append an AtLeast-`bound` cardinality constraint `sum(lits) >= bound` to `f`.
/// Delegates to `add_at_most_k` on negated literals with bound `k - bound`.
pub fn add_at_least_k(
    f: &Formula,
    lits: &[Lit],
    bound: usize,
) -> Result<Option<(Formula, Vec<usize>, usize)>, String> {
    validate_distinct_lits(f, lits, "AtLeast-k")?;
    if f.unsat_on_load {
        return Ok(None);
    }
    let k = lits.len();
    if bound == 0 {
        return Ok(Some((f.clone(), Vec::new(), 0)));
    }
    if bound > k {
        return Ok(None);
    }
    let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
    add_at_most_k(f, &neg, k - bound)
}

// ============================================================================
// 6. Connected Components & Structural Cut Analysis
// ============================================================================

#[derive(Clone, Debug)]
pub struct ComponentInfo {
    pub id: usize,
    pub vars: usize,
    pub clauses: usize,
    pub bins: usize,
    pub sample_vars: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct ComponentsReport {
    pub active_vars: usize,
    pub total_clauses: usize,
    pub num_components: usize,
    pub disconnected: bool,
    pub largest_var_frac: f64,
    pub components: Vec<ComponentInfo>,
}

struct Dsu {
    work: Work,
    parent: Vec<usize>,
    rank: Vec<u8>,
}

impl Dsu {
    fn new(n: usize) -> Self {
        Self {
            work: Work {
                bytes_copied: 9 * (n + 1) as u64,
                ..Default::default()
            },
            parent: (0..=n).collect(),
            rank: vec![0u8; n + 1],
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        self.work.word_ops += 1;
        while self.parent[x] != x {
            self.work.word_ops += 3;
            self.work.bytes_copied += 8;
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return;
        }
        if self.rank[ra] < self.rank[rb] {
            self.work.bytes_copied += 8;
            self.parent[ra] = rb;
        } else if self.rank[ra] > self.rank[rb] {
            self.work.bytes_copied += 8;
            self.parent[rb] = ra;
        } else {
            self.work.bytes_copied += 8;
            self.parent[rb] = ra;
            self.rank[ra] += 1;
        }
    }
}

fn analyze_components_with_mask(
    f: &Formula,
    excluded: &[bool],
    meter: &mut Work,
) -> ComponentsReport {
    let n = f.num_vars;
    let mut active = vec![false; n + 1];
    let mut dsu = Dsu::new(n);

    for &u in &f.unit_lits {
        meter.literal_reads += 1;
        let v = lit_var(u);
        if v >= 1 && v <= n && !excluded[v] {
            active[v] = true;
        }
    }
    for cid in 0..f.num_clauses() {
        meter.clause_scans += 1;
        let cl = f.clause(cid);
        let mut first_v: Option<usize> = None;
        for &l in cl {
            meter.literal_reads += 1;
            meter.word_ops += 3;
            let v = lit_var(l);
            if v >= 1 && v <= n && !excluded[v] {
                active[v] = true;
                if let Some(fv) = first_v {
                    dsu.union(fv, v);
                } else {
                    first_v = Some(v);
                }
            }
        }
    }

    let mut comp_vars: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut active_vars = 0usize;
    for v in 1..=n {
        if active[v] {
            active_vars += 1;
            let r = dsu.find(v);
            meter.tree_access(comp_vars.len());
            comp_vars.entry(r).or_default().push(v);
        }
    }

    let mut comp_clauses: BTreeMap<usize, usize> = BTreeMap::new();
    let mut comp_bins: BTreeMap<usize, usize> = BTreeMap::new();
    let mut total_clauses = 0usize;

    for &u in &f.unit_lits {
        meter.literal_reads += 1;
        let v = lit_var(u);
        if v >= 1 && v <= n && !excluded[v] {
            let r = dsu.find(v);
            meter.tree_access(comp_clauses.len());
            *comp_clauses.entry(r).or_insert(0) += 1;
            total_clauses += 1;
        }
    }
    for cid in 0..f.num_clauses() {
        meter.clause_scans += 1;
        let cl = f.clause(cid);
        if let Some(&l) = cl.iter().find(|&&l| {
            meter.literal_reads += 1;
            meter.word_ops += 2;
            let v = lit_var(l);
            v >= 1 && v <= n && !excluded[v]
        }) {
            let r = dsu.find(lit_var(l));
            meter.tree_access(comp_clauses.len());
            *comp_clauses.entry(r).or_insert(0) += 1;
            total_clauses += 1;
            if cl.len() == 2 {
                let v0 = lit_var(cl[0]);
                let v1 = lit_var(cl[1]);
                if v0 >= 1 && v0 <= n && v1 >= 1 && v1 <= n && !excluded[v0] && !excluded[v1] {
                    meter.tree_access(comp_bins.len());
                    *comp_bins.entry(r).or_insert(0) += 1;
                }
            }
        }
    }

    let mut components: Vec<ComponentInfo> = comp_vars
        .into_iter()
        .map(|(r, mut vars)| {
            vars.sort_unstable();
            let vcount = vars.len();
            vars.truncate(8);
            meter.tree_access(comp_clauses.len());
            meter.tree_access(comp_bins.len());
            ComponentInfo {
                id: 0,
                vars: vcount,
                clauses: comp_clauses.get(&r).copied().unwrap_or(0),
                bins: comp_bins.get(&r).copied().unwrap_or(0),
                sample_vars: vars,
            }
        })
        .collect();
    components.sort_by(|a, b| b.vars.cmp(&a.vars).then_with(|| b.clauses.cmp(&a.clauses)));
    for (idx, c) in components.iter_mut().enumerate() {
        c.id = idx;
    }

    let num_components = components.len();
    let disconnected = num_components > 1;
    let largest_var_frac = if active_vars > 0 && !components.is_empty() {
        components[0].vars as f64 / active_vars as f64
    } else {
        0.0
    };

    *meter += dsu.work;
    meter.bytes_copied += 2 * (n + 1) as u64;
    meter.word_ops += n as u64;
    ComponentsReport {
        active_vars,
        total_clauses,
        num_components,
        disconnected,
        largest_var_frac,
        components,
    }
}

/// Report connected components of the clause-variable primal graph of `f`.
pub fn analyze_components(f: &Formula) -> ComponentsReport {
    let excluded = vec![false; f.num_vars + 1];
    analyze_components_with_mask(f, &excluded, &mut Work::default())
}

/// Analyze how removing `cut_vars` partitions the clause-variable primal graph of `f`.
pub fn analyze_structural_cut(
    f: &Formula,
    cut_vars: &[usize],
) -> (ComponentsReport, ComponentsReport) {
    metered_cut(f, cut_vars, &mut Work::default())
}
pub(crate) fn metered_cut(
    f: &Formula,
    cut_vars: &[usize],
    meter: &mut Work,
) -> (ComponentsReport, ComponentsReport) {
    let before = analyze_components_with_mask(f, &vec![false; f.num_vars + 1], meter);
    let mut excluded = vec![false; f.num_vars + 1];
    for &v in cut_vars {
        if v >= 1 && v <= f.num_vars {
            excluded[v] = true;
        }
    }
    let after = analyze_components_with_mask(f, &excluded, meter);
    (before, after)
}

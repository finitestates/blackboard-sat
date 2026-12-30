#![allow(dead_code)]
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::Mutex;

use crate::lit::{
    lit_is_neg, lit_neg, lit_pos, lit_var, pack_bin, unpack_bin, CardStab, Lit, XorCut,
};

pub const BB_BIN_CAP: usize = 512;
pub const BB_STAB_CAP: usize = 32;
pub const BB_XOR_CAP: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublishRes {
    AlreadyKnown,
    Published,
    GlobalUnsat,
}

/// Strictly O(n) shared blackboard for 100% globally entailed (level-0) facts.
/// Deadlock-free invariant: never hold two mutexes simultaneously, and drop any mutex
/// before calling `publish_unit`, `publish_bin`, or `publish_equiv`.
pub struct GlobalBlackboard {
    vals: Vec<AtomicU8>,
    unit_log: Vec<AtomicU32>,
    unit_log_len: AtomicUsize,
    epoch: AtomicUsize,
    global_unsat: AtomicBool,

    bins: Vec<AtomicU64>,
    bin_log: Vec<AtomicU64>,
    bin_log_len: AtomicUsize,

    equiv_rep: Vec<AtomicU32>,
    equiv_log: Vec<AtomicU64>,
    equiv_log_len: AtomicUsize,

    stabs: Mutex<Vec<CardStab>>,
    stab_len: AtomicUsize,
    xors: Mutex<Vec<XorCut>>,
    xor_len: AtomicUsize,
}

impl GlobalBlackboard {
    pub fn new(num_vars: usize) -> Self {
        let mut vals = Vec::with_capacity(num_vars + 1);
        let mut unit_log = Vec::with_capacity(num_vars + 1);
        let mut equiv_rep = Vec::with_capacity(num_vars + 1);
        let mut equiv_log = Vec::with_capacity(num_vars + 1);
        for _ in 0..=num_vars {
            vals.push(AtomicU8::new(0));
            unit_log.push(AtomicU32::new(0));
            equiv_rep.push(AtomicU32::new(0));
            equiv_log.push(AtomicU64::new(0));
        }
        let mut bins = Vec::with_capacity(BB_BIN_CAP);
        let mut bin_log = Vec::with_capacity(BB_BIN_CAP);
        for _ in 0..BB_BIN_CAP {
            bins.push(AtomicU64::new(0));
            bin_log.push(AtomicU64::new(0));
        }
        Self {
            vals,
            unit_log,
            unit_log_len: AtomicUsize::new(0),
            epoch: AtomicUsize::new(0),
            global_unsat: AtomicBool::new(false),
            bins,
            bin_log,
            bin_log_len: AtomicUsize::new(0),
            equiv_rep,
            equiv_log,
            equiv_log_len: AtomicUsize::new(0),
            stabs: Mutex::new(Vec::with_capacity(BB_STAB_CAP)),
            stab_len: AtomicUsize::new(0),
            xors: Mutex::new(Vec::with_capacity(64)),
            xor_len: AtomicUsize::new(0),
        }
    }

    /// Resets the blackboard in-place for single-threaded per-node reuse (zero allocations).
    /// Only touches entries that were actually written since the last reset.
    pub fn reset(&self, max_var: usize) {
        let ulen = self.unit_log_len.load(Ordering::Relaxed);
        let blen = self.bin_log_len.load(Ordering::Relaxed);
        let elen = self.equiv_log_len.load(Ordering::Relaxed);
        let slen = self.stab_len.load(Ordering::Relaxed);
        let xlen = self.xor_len.load(Ordering::Relaxed);
        let unsat = self.global_unsat.load(Ordering::Relaxed);

        if ulen == 0 && blen == 0 && elen == 0 && slen == 0 && xlen == 0 && !unsat {
            return;
        }

        let _ = max_var;
        if ulen > 0 || elen > 0 {
            for i in 0..self.vals.len() {
                self.vals[i].store(0, Ordering::Relaxed);
                self.equiv_rep[i].store(0, Ordering::Relaxed);
            }
        }
        self.unit_log_len.store(0, Ordering::Relaxed);
        self.equiv_log_len.store(0, Ordering::Relaxed);

        if blen > 0 {
            for slot in &self.bins {
                slot.store(0, Ordering::Relaxed);
            }
            self.bin_log_len.store(0, Ordering::Relaxed);
        }
        if slen > 0 {
            self.stabs.lock().unwrap().clear();
            self.stab_len.store(0, Ordering::Relaxed);
        }
        if xlen > 0 {
            self.xors.lock().unwrap().clear();
            self.xor_len.store(0, Ordering::Relaxed);
        }
        self.global_unsat.store(false, Ordering::Relaxed);
        self.epoch.store(0, Ordering::Relaxed);
    }

    #[inline]
    pub fn is_unsat(&self) -> bool {
        self.global_unsat.load(Ordering::Acquire)
    }

    #[inline]
    pub fn mark_unsat(&self) {
        self.global_unsat.store(true, Ordering::Release);
        self.epoch.fetch_add(1, Ordering::Release);
    }

    #[inline]
    pub fn epoch(&self) -> usize {
        self.epoch.load(Ordering::Acquire)
    }

    #[inline]
    pub fn find_equiv_rep(&self, mut lit: Lit) -> Lit {
        // Strictly acyclic (`var(rep) < var(v)`), so this terminates in at most `num_vars` steps.
        loop {
            let v = lit_var(lit);
            if v >= self.equiv_rep.len() {
                break;
            }
            let raw = self.equiv_rep[v].load(Ordering::Acquire);
            if raw == 0 {
                break;
            }
            let rep = raw - 1;
            debug_assert!(lit_var(rep) < v);
            lit = if lit_is_neg(lit) { lit_neg(rep) } else { rep };
        }
        lit
    }

    #[inline]
    pub fn eval_lit(&self, lit: Lit) -> i8 {
        let rep = self.find_equiv_rep(lit);
        let v = lit_var(rep);
        if v >= self.vals.len() {
            return 0;
        }
        let val = self.vals[v].load(Ordering::Acquire);
        if val == 0 {
            return 0;
        }
        let is_pos = val == 1;
        if is_pos != lit_is_neg(rep) {
            1
        } else {
            -1
        }
    }

    /// Publishes a globally entailed unit literal `lit`.
    pub fn publish_unit(&self, mut lit: Lit) -> PublishRes {
        loop {
            if self.is_unsat() {
                return PublishRes::GlobalUnsat;
            }
            lit = self.find_equiv_rep(lit);
            let v = lit_var(lit);
            if v == 0 || v >= self.vals.len() {
                return PublishRes::AlreadyKnown;
            }
            let want: u8 = if lit_is_neg(lit) { 2 } else { 1 };
            match self.vals[v].compare_exchange(0, want, Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => {
                    let idx = self.unit_log_len.fetch_add(1, Ordering::AcqRel);
                    if idx < self.unit_log.len() {
                        self.unit_log[idx].store(lit, Ordering::Release);
                    }
                    self.epoch.fetch_add(1, Ordering::Release);
                    // Race-free recheck: if `equiv_rep[v]` was concurrently installed, push unit to root.
                    let raw = self.equiv_rep[v].load(Ordering::SeqCst);
                    if raw != 0 {
                        let rep = raw - 1;
                        let next_lit = if lit_is_neg(lit) { lit_neg(rep) } else { rep };
                        if self.publish_unit(next_lit) == PublishRes::GlobalUnsat {
                            return PublishRes::GlobalUnsat;
                        }
                    }
                    return PublishRes::Published;
                }
                Err(existing) => {
                    if existing == want {
                        let raw = self.equiv_rep[v].load(Ordering::SeqCst);
                        if raw != 0 {
                            let rep = raw - 1;
                            lit = if lit_is_neg(lit) { lit_neg(rep) } else { rep };
                            continue;
                        }
                        return PublishRes::AlreadyKnown;
                    } else {
                        self.mark_unsat();
                        return PublishRes::GlobalUnsat;
                    }
                }
            }
        }
    }

    /// Publishes a globally entailed equivalence `a <-> b` with acyclic orientation `var(rep) < var(v)`.
    pub fn publish_equiv(&self, mut a: Lit, mut b: Lit) -> PublishRes {
        loop {
            if self.is_unsat() {
                return PublishRes::GlobalUnsat;
            }
            a = self.find_equiv_rep(a);
            b = self.find_equiv_rep(b);
            if a == b {
                return PublishRes::AlreadyKnown;
            }
            if a == lit_neg(b) {
                self.mark_unsat();
                return PublishRes::GlobalUnsat;
            }
            // If either side is already globally assigned, self-strengthen to unit!
            let ea = self.eval_lit(a);
            let eb = self.eval_lit(b);
            if ea != 0 {
                let target = if ea > 0 { b } else { lit_neg(b) };
                return self.publish_unit(target);
            }
            if eb != 0 {
                let target = if eb > 0 { a } else { lit_neg(a) };
                return self.publish_unit(target);
            }
            let (hi, lo) = if lit_var(a) > lit_var(b) {
                (a, b)
            } else {
                (b, a)
            };
            let v = lit_var(hi);
            let rep = if lit_is_neg(hi) { lit_neg(lo) } else { lo };
            let encoded = rep + 1;
            match self.equiv_rep[v].compare_exchange(0, encoded, Ordering::SeqCst, Ordering::SeqCst)
            {
                Ok(_) => {
                    let idx = self.equiv_log_len.fetch_add(1, Ordering::AcqRel);
                    if idx < self.equiv_log.len() {
                        self.equiv_log[idx].store(pack_bin(lit_pos(v), rep), Ordering::Release);
                    }
                    self.epoch.fetch_add(1, Ordering::Release);
                    // Race-free recheck: if `vals[v]` was concurrently assigned, forward to `rep`.
                    let cur_val = self.vals[v].load(Ordering::SeqCst);
                    if cur_val != 0 {
                        let target = if cur_val == 1 { rep } else { lit_neg(rep) };
                        if self.publish_unit(target) == PublishRes::GlobalUnsat {
                            return PublishRes::GlobalUnsat;
                        }
                    }
                    return PublishRes::Published;
                }
                Err(_) => continue,
            }
        }
    }

    /// Publishes a globally entailed binary clause `(a \/ b)`.
    pub fn publish_bin(&self, a: Lit, b: Lit) -> PublishRes {
        if self.is_unsat() {
            return PublishRes::GlobalUnsat;
        }
        let a = self.find_equiv_rep(a);
        let b = self.find_equiv_rep(b);
        if a == lit_neg(b) {
            return PublishRes::AlreadyKnown; // tautology
        }
        if a == b {
            return self.publish_unit(a);
        }
        let ea = self.eval_lit(a);
        let eb = self.eval_lit(b);
        if ea > 0 || eb > 0 {
            return PublishRes::AlreadyKnown;
        }
        if ea < 0 && eb < 0 {
            self.mark_unsat();
            return PublishRes::GlobalUnsat;
        }
        if ea < 0 {
            return self.publish_unit(b);
        }
        if eb < 0 {
            return self.publish_unit(a);
        }

        let packed = pack_bin(a, b);
        let neg_packed = pack_bin(lit_neg(a), lit_neg(b));
        let res_a_packed = pack_bin(a, lit_neg(b));
        let res_b_packed = pack_bin(lit_neg(a), b);
        let mut saw_neg = false;
        let mut force_a = false;
        let mut force_b = false;
        let cur_len = self.bin_log_len.load(Ordering::Acquire).min(BB_BIN_CAP);
        for i in 0..cur_len {
            let entry = self.bins[i].load(Ordering::Acquire);
            if entry == packed {
                return PublishRes::AlreadyKnown;
            }
            if entry == neg_packed {
                saw_neg = true;
            }
            if entry == res_a_packed {
                force_a = true;
            }
            if entry == res_b_packed {
                force_b = true;
            }
        }
        // 1-step binary resolution: `(a \/ b)` + `(a \/ ~b)` => `a` (and symmetric for `b`).
        if force_a {
            let ra = self.publish_unit(a);
            if ra == PublishRes::GlobalUnsat || !force_b {
                return ra;
            }
        }
        if force_b {
            return self.publish_unit(b);
        }
        // `(a \/ b)` and `(~a \/ ~b)` together imply `a <-> ~b`!
        if saw_neg {
            return self.publish_equiv(a, lit_neg(b));
        }

        let idx = self.bin_log_len.fetch_add(1, Ordering::AcqRel);
        if idx < BB_BIN_CAP {
            self.bins[idx].store(packed, Ordering::Release);
            self.bin_log[idx].store(packed, Ordering::Release);
            self.epoch.fetch_add(1, Ordering::Release);
            PublishRes::Published
        } else {
            PublishRes::AlreadyKnown
        }
    }

    /// Publishes a globally entailed XOR constraint (single mutex, dropped before any unit/equiv call).
    pub fn publish_xor(&self, cut: XorCut) -> PublishRes {
        if self.is_unsat() {
            return PublishRes::GlobalUnsat;
        }
        let mut vars = [0u32; 8];
        let mut k = 0usize;
        let mut rhs = cut.rhs & 1;
        for i in 0..(cut.k as usize) {
            let v = cut.vars[i] as usize;
            let rep = self.find_equiv_rep(lit_pos(v));
            if lit_is_neg(rep) {
                rhs ^= 1;
            }
            let ev = self.eval_lit(lit_pos(lit_var(rep)));
            if ev != 0 {
                if ev > 0 {
                    rhs ^= 1;
                }
            } else {
                vars[k] = lit_var(rep) as u32;
                k += 1;
            }
        }
        let norm = XorCut::canonical(vars, k, rhs);
        match norm.k {
            0 => {
                if norm.rhs != 0 {
                    self.mark_unsat();
                    PublishRes::GlobalUnsat
                } else {
                    PublishRes::AlreadyKnown
                }
            }
            1 => {
                let v = norm.vars[0] as usize;
                let u = if norm.rhs != 0 {
                    lit_pos(v)
                } else {
                    lit_neg(lit_pos(v))
                };
                self.publish_unit(u)
            }
            2 => {
                let a = lit_pos(norm.vars[0] as usize);
                let b = lit_pos(norm.vars[1] as usize);
                let target_b = if norm.rhs != 0 { lit_neg(b) } else { b };
                self.publish_equiv(a, target_b)
            }
            _ => {
                let mut guard = self.xors.lock().unwrap();
                if guard.len() >= BB_XOR_CAP || guard.iter().any(|x| x == &norm) {
                    return PublishRes::AlreadyKnown;
                }
                guard.push(norm);
                let new_len = guard.len();
                drop(guard);
                self.xor_len.store(new_len, Ordering::Release);
                self.epoch.fetch_add(1, Ordering::Release);
                PublishRes::Published
            }
        }
    }

    /// Publishes a globally entailed cardinality stabbing plane.
    pub fn publish_stab(&self, stab: CardStab) -> PublishRes {
        if self.is_unsat() {
            return PublishRes::GlobalUnsat;
        }
        let mut guard = self.stabs.lock().unwrap();
        if guard.len() >= BB_STAB_CAP || guard.iter().any(|s| s == &stab) {
            return PublishRes::AlreadyKnown;
        }
        guard.push(stab);
        let new_len = guard.len();
        drop(guard);
        self.stab_len.store(new_len, Ordering::Release);
        self.epoch.fetch_add(1, Ordering::Release);
        PublishRes::Published
    }

    pub fn read_units_since(&self, cursor: &mut usize, out: &mut Vec<Lit>) {
        let len = self
            .unit_log_len
            .load(Ordering::Acquire)
            .min(self.unit_log.len());
        while *cursor < len {
            let l = self.unit_log[*cursor].load(Ordering::Acquire);
            if l == 0 {
                break;
            }
            out.push(l);
            *cursor += 1;
        }
    }

    pub fn read_bins_since(&self, cursor: &mut usize, out: &mut Vec<(Lit, Lit)>) {
        let len = self.bin_log_len.load(Ordering::Acquire).min(BB_BIN_CAP);
        while *cursor < len {
            let p = self.bin_log[*cursor].load(Ordering::Acquire);
            if p == 0 {
                break;
            }
            out.push(unpack_bin(p));
            *cursor += 1;
        }
    }

    pub fn read_equivs_since(&self, cursor: &mut usize, out: &mut Vec<(Lit, Lit)>) {
        let len = self
            .equiv_log_len
            .load(Ordering::Acquire)
            .min(self.equiv_log.len());
        while *cursor < len {
            let p = self.equiv_log[*cursor].load(Ordering::Acquire);
            if p == 0 {
                break;
            }
            out.push(unpack_bin(p));
            *cursor += 1;
        }
    }

    pub fn read_xors_since(&self, cursor: &mut usize, out: &mut Vec<XorCut>) {
        let len = self.xor_len.load(Ordering::Acquire);
        if *cursor >= len {
            return;
        }
        let guard = self.xors.lock().unwrap();
        while *cursor < guard.len() {
            out.push(guard[*cursor]);
            *cursor += 1;
        }
    }

    pub fn read_stabs_since(&self, cursor: &mut usize, out: &mut Vec<CardStab>) {
        let len = self.stab_len.load(Ordering::Acquire);
        if *cursor >= len {
            return;
        }
        let guard = self.stabs.lock().unwrap();
        while *cursor < guard.len() {
            out.push(guard[*cursor].clone());
            *cursor += 1;
        }
    }

    pub fn stats_summary(&self) -> (usize, usize, usize, usize, usize) {
        (
            self.unit_log_len
                .load(Ordering::Relaxed)
                .min(self.unit_log.len()),
            self.bin_log_len.load(Ordering::Relaxed).min(BB_BIN_CAP),
            self.equiv_log_len
                .load(Ordering::Relaxed)
                .min(self.equiv_log.len()),
            self.xor_len.load(Ordering::Relaxed),
            self.stab_len.load(Ordering::Relaxed),
        )
    }
}

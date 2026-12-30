use crate::lit::{lit_is_neg, lit_neg, lit_sign_i8, lit_var, Lit};

/// Bit 0 of `deps: u128` is reserved as the sound overflow sentinel (for depth >= 128).
/// Bits `1..=127` represent exact membership of decision levels `1..=127`.
pub const DEP_OVERFLOW: u128 = 1u128;

/// Returns the sound over-approximation dependency mask for all decision levels `1..=lvl`.
#[inline(always)]
pub fn all_levels_mask(lvl: usize) -> u128 {
    if lvl == 0 {
        0
    } else if lvl >= 128 {
        DEP_OVERFLOW
    } else if lvl == 127 {
        !DEP_OVERFLOW
    } else {
        ((1u128 << lvl) - 1) << 1
    }
}

/// Returns the highest decision level bit set in `mask` (requires `mask != 0` and `(mask & DEP_OVERFLOW) == 0`).
#[inline(always)]
pub fn mask_highest_level(mask: u128) -> usize {
    debug_assert!(mask != 0 && (mask & DEP_OVERFLOW) == 0);
    127 - (mask.leading_zeros() as usize)
}

/// Strictly O(1)-per-variable explanation of why a literal is on `Trail`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// Decision literal (at `level_lim[lvl - 1]`) or level-0 unit.
    Decision,
    /// Unit propagation from static CNF clause `cid` in `Cnf2WL::lit_slab`.
    Clause(u32),
    /// Direct binary implication `u -> l` (from `BinaryGraph` or `WatchedAmo` clique).
    Binary(Lit),
    /// Parity propagation from `WatchedXor` row `rid`.
    XorRow(u32),
    /// Exact level-dependency certificate stored in `Trail::deps[v]`
    /// (used for discarded ephemeral 1-UIPs, Tier-3 exits, and probe-forced units).
    DepMask,
}

/// Exact conflict source for ephemeral 1-UIP analysis (zero heap allocation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConflictInfo {
    None,
    Clause(u32),
    Binary(Lit, Lit),
    XorRow(u32),
    AllDecisions,
}

/// Single source of truth for the current partial assignment.
/// Strictly O(n) memory; every assigned variable `v` carries an exact logical dependency
/// certificate `deps[v]: u128` satisfying:
///     `F /\_{k in deps[v]} dec_k  |=  val(v)`
pub struct Trail {
    pub num_vars: usize,
    /// `0` = unassigned, `+1` = true, `-1` = false.
    pub vals: Vec<i8>,
    /// Last assigned polarity for phase saving (`+1` or `-1`, `0` if never assigned).
    pub saved_phase: Vec<i8>,
    /// Assigned literals in chronological order.
    pub lits: Vec<Lit>,
    /// Decision level at which each variable was assigned (`u32::MAX` if unassigned).
    pub levels: Vec<u32>,
    /// Exact propagation reason for each assigned variable.
    pub reasons: Vec<Reason>,
    /// Exact subset of decision levels `1..=127` (or `DEP_OVERFLOW`) logically entailing `vals[v]`.
    pub deps: Vec<u128>,
    /// Trail length before each decision level > 0.
    level_lim: Vec<usize>,
    /// Conflict source set whenever a propagator or enqueue detects a contradiction.
    pub last_conflict: ConflictInfo,
}

impl Trail {
    pub fn new(num_vars: usize) -> Self {
        Self {
            num_vars,
            vals: vec![0i8; num_vars + 1],
            saved_phase: vec![0i8; num_vars + 1],
            lits: Vec::with_capacity(num_vars),
            levels: vec![u32::MAX; num_vars + 1],
            reasons: vec![Reason::Decision; num_vars + 1],
            deps: vec![0u128; num_vars + 1],
            level_lim: Vec::with_capacity(num_vars),
            last_conflict: ConflictInfo::None,
        }
    }

    #[inline(always)]
    pub fn decision_level(&self) -> usize {
        self.level_lim.len()
    }

    /// Returns the unique decision literal at decision level `lvl` (`1 <= lvl <= decision_level()`).
    #[inline(always)]
    pub fn decision_lit(&self, lvl: usize) -> Lit {
        debug_assert!(lvl >= 1 && lvl <= self.level_lim.len());
        self.lits[self.level_lim[lvl - 1]]
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.lits.len()
    }

    #[inline(always)]
    pub fn is_complete(&self) -> bool {
        self.lits.len() == self.num_vars
    }

    /// Evaluates a literal under the current trail: `+1` (true), `-1` (false), `0` (unassigned).
    #[inline(always)]
    pub fn eval(&self, lit: Lit) -> i8 {
        let v = self.vals[lit_var(lit)];
        if lit_is_neg(lit) {
            -v
        } else {
            v
        }
    }

    /// Assigns `lit` to true at the current decision level with an explicit `Reason` and exact `dep_mask`.
    /// Returns `Ok(true)` if newly assigned, `Ok(false)` if already true, `Err(())` on conflict.
    #[inline(always)]
    pub fn enqueue_with_dep(
        &mut self,
        lit: Lit,
        reason: Reason,
        dep_mask: u128,
    ) -> Result<bool, ()> {
        let v = lit_var(lit);
        let s = lit_sign_i8(lit);
        let cur = self.vals[v];
        if cur != 0 {
            if cur == s {
                return Ok(false);
            } else {
                self.last_conflict = match reason {
                    Reason::Clause(cid) => ConflictInfo::Clause(cid),
                    Reason::Binary(u) => ConflictInfo::Binary(lit_neg(u), lit),
                    Reason::XorRow(rid) => ConflictInfo::XorRow(rid),
                    Reason::Decision | Reason::DepMask => ConflictInfo::AllDecisions,
                };
                return Err(());
            }
        }
        self.vals[v] = s;
        self.saved_phase[v] = s;
        let lvl = self.level_lim.len();
        self.levels[v] = lvl as u32;
        if lvl == 0 {
            self.reasons[v] = Reason::Decision;
            self.deps[v] = 0;
        } else {
            self.reasons[v] = reason;
            self.deps[v] = dep_mask;
        }
        self.lits.push(lit);
        Ok(true)
    }

    /// Convenience wrapper for level-0 units or sound all-decisions deductions.
    #[inline(always)]
    pub fn enqueue(&mut self, lit: Lit) -> Result<bool, ()> {
        let lvl = self.level_lim.len();
        if lvl == 0 {
            self.enqueue_with_dep(lit, Reason::Decision, 0)
        } else {
            self.enqueue_with_dep(lit, Reason::DepMask, all_levels_mask(lvl))
        }
    }

    /// Starts a new decision level and enqueues the decision literal with exact singleton mask `1 << lvl`.
    #[inline]
    pub fn new_decision(&mut self, lit: Lit) -> Result<(), ()> {
        self.level_lim.push(self.lits.len());
        let lvl = self.level_lim.len();
        let mask = if lvl >= 128 {
            DEP_OVERFLOW
        } else {
            1u128 << lvl
        };
        self.enqueue_with_dep(lit, Reason::Decision, mask)
            .map(|_| ())
    }

    /// Rewinds the trail back to `target_level`, saving unassigned phases and returning new length.
    #[inline]
    pub fn backtrack_to(&mut self, target_level: usize) -> usize {
        self.last_conflict = ConflictInfo::None;
        if target_level >= self.level_lim.len() {
            return self.lits.len();
        }
        let lim = self.level_lim[target_level];
        self.level_lim.truncate(target_level);
        while self.lits.len() > lim {
            let l = self.lits.pop().unwrap();
            let v = lit_var(l);
            self.saved_phase[v] = self.vals[v];
            self.vals[v] = 0;
            self.levels[v] = u32::MAX;
            self.reasons[v] = Reason::Decision;
            self.deps[v] = 0;
        }
        lim
    }

    /// Extracts a complete `0/1` model (`model[v] = 1` if true, `0` if false/unassigned).
    pub fn extract_model(&self) -> Vec<u8> {
        let mut m = vec![0u8; self.num_vars + 1];
        for v in 1..=self.num_vars {
            m[v] = if self.vals[v] > 0 { 1 } else { 0 };
        }
        m
    }
}

use crate::lit::{lit_is_neg, lit_neg, lit_pos, lit_var, Lit};
use crate::prop::xor::WatchedXor;
use crate::trail::Trail;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetIsland {
    TwoSat,
    Horn,
    DualHorn,
    RenHorn,
    Xor,
}

/// True Backdoor-to-Schaefer Brancher (strictly O(n) pre-allocated scratch, zero heap allocations).
/// 1. Measures the exact active non-Schaefer residual size across all polynomial islands:
///      - 2-SAT:          active clauses with >= 3 unassigned literals
///      - Horn:           active clauses with >= 2 unassigned positive literals
///      - Dual-Horn:      active clauses with >= 2 unassigned negative literals
///      - Renamable-Horn: active clauses with >= 2 unassigned positive-after-`ren_flip` literals
///      - XOR:            active clauses not covered by `WatchedXor`
/// 2. Locks onto the nearest Schaefer island `I*` (requiring a Horn-family residual to be
///    meaningfully tighter than 2-SAT before dropping opposite-polarity scoring).
/// 3. Scores ONLY variables inside `R_{I*}` by how strongly they collapse `R_{I*}`
///    (preferring shortest residual clauses so the residual hits 0 as fast as possible).
pub struct BackdoorBrancher {
    num_vars: usize,
    pos_w: Vec<u32>,
    neg_w: Vec<u32>,
    touched: Vec<usize>,
    scored: Vec<(u64, usize, Lit)>,
}

impl BackdoorBrancher {
    pub fn new(num_vars: usize) -> Self {
        Self {
            num_vars,
            pos_w: vec![0; num_vars + 1],
            neg_w: vec![0; num_vars + 1],
            touched: Vec::with_capacity(num_vars),
            scored: Vec::with_capacity(num_vars),
        }
    }

    fn score_candidates(
        &mut self,
        trail: &Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
        xor: &WatchedXor,
        ren_flip: &[u8],
    ) -> TargetIsland {
        for &v in &self.touched {
            self.pos_w[v] = 0;
            self.neg_w[v] = 0;
        }
        self.touched.clear();
        self.scored.clear();

        let num_clauses = cnf_offs.len().saturating_sub(1);
        let has_xor = !xor.is_empty();

        // Pass 1: Measure exact non-Schaefer residual size for each island.
        let mut d_2sat = 0usize;
        let mut d_horn = 0usize;
        let mut d_dual = 0usize;
        let mut d_ren = 0usize;
        let mut d_xor = 0usize;

        for cid in 0..num_clauses {
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            let mut unass = 0u32;
            let mut pos_cnt = 0u32;
            let mut neg_cnt = 0u32;
            let mut ren_pos_cnt = 0u32;
            let mut sat = false;

            for &l in &cnf_lit_slab[s..e] {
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
                    if is_neg == (ren_flip[lit_var(l)] != 0) {
                        ren_pos_cnt += 1;
                    }
                }
            }
            if sat || unass == 0 {
                continue;
            }
            if unass >= 3 {
                d_2sat += 1;
            }
            if pos_cnt >= 2 {
                d_horn += 1;
            }
            if neg_cnt >= 2 {
                d_dual += 1;
            }
            if ren_pos_cnt >= 2 {
                d_ren += 1;
            }
            if has_xor && !xor.is_clause_covered(cid) {
                d_xor += 1;
            }
        }

        // Select the nearest non-empty Schaefer island.
        // Pick the tightest Horn-family island, but only switch from 2-SAT to one-sided Horn
        // polarity scoring when the Horn residual is genuinely tight (<= 24 or <= half of d_2sat).
        let mut target = TargetIsland::TwoSat;
        let mut best_d = if d_2sat > 0 { d_2sat } else { usize::MAX };

        let mut best_horn_island = TargetIsland::Horn;
        let mut best_horn_d = if d_horn > 0 { d_horn } else { usize::MAX };
        if d_dual > 0 && d_dual < best_horn_d {
            best_horn_d = d_dual;
            best_horn_island = TargetIsland::DualHorn;
        }
        if d_ren > 0 && d_ren < best_horn_d {
            best_horn_d = d_ren;
            best_horn_island = TargetIsland::RenHorn;
        }

        if best_horn_d < best_d && (best_horn_d <= 24 || best_horn_d * 2 <= best_d) {
            best_d = best_horn_d;
            target = best_horn_island;
        }
        if has_xor && d_xor > 0 && d_xor < best_d {
            target = TargetIsland::Xor;
        }

        // Pass 2: Score ONLY variables inside the target residual `R_{target}`.
        for cid in 0..num_clauses {
            if target == TargetIsland::Xor && xor.is_clause_covered(cid) {
                continue;
            }
            let s = cnf_offs[cid] as usize;
            let e = cnf_offs[cid + 1] as usize;
            let mut unass = 0u32;
            let mut pos_cnt = 0u32;
            let mut neg_cnt = 0u32;
            let mut ren_pos_cnt = 0u32;
            let mut sat = false;

            for &l in &cnf_lit_slab[s..e] {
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
                    if is_neg == (ren_flip[lit_var(l)] != 0) {
                        ren_pos_cnt += 1;
                    }
                }
            }
            if sat || unass == 0 {
                continue;
            }

            let in_residual = match target {
                TargetIsland::TwoSat => unass >= 3,
                TargetIsland::Horn => pos_cnt >= 2,
                TargetIsland::DualHorn => neg_cnt >= 2,
                TargetIsland::RenHorn => ren_pos_cnt >= 2,
                TargetIsland::Xor => !xor.is_clause_covered(cid),
            };
            if !in_residual {
                continue;
            }

            // Shorter residual clauses are closer to collapsing (2-lit Horn/Dual/RenHorn gets highest weight).
            let key_len = match target {
                TargetIsland::Horn => pos_cnt,
                TargetIsland::DualHorn => neg_cnt,
                TargetIsland::RenHorn => ren_pos_cnt,
                _ => unass,
            };
            let w: u32 = match key_len {
                1 | 2 => 32,
                3 => 16,
                4 => 8,
                _ => 4,
            };

            for &l in &cnf_lit_slab[s..e] {
                if trail.eval(l) != 0 {
                    continue;
                }
                let v = lit_var(l);
                let is_neg = lit_is_neg(l);
                // For Horn-family islands, only score literals that actually reduce the non-Horn count.
                if target == TargetIsland::Horn && is_neg {
                    continue;
                }
                if target == TargetIsland::DualHorn && !is_neg {
                    continue;
                }
                if target == TargetIsland::RenHorn && (is_neg != (ren_flip[v] != 0)) {
                    continue;
                }
                if self.pos_w[v] == 0 && self.neg_w[v] == 0 {
                    self.touched.push(v);
                }
                if is_neg {
                    self.neg_w[v] = self.neg_w[v].saturating_add(w);
                } else {
                    self.pos_w[v] = self.pos_w[v].saturating_add(w);
                }
            }
        }

        for &v in &self.touched {
            if trail.vals[v] != 0 {
                continue;
            }
            let pw = self.pos_w[v] as u64;
            let nw = self.neg_w[v] as u64;
            let score = pw * nw * 4 + pw + nw + 1;
            let lit = if pw >= nw {
                lit_pos(v)
            } else {
                lit_neg(lit_pos(v))
            };
            self.scored.push((score, v, lit));
        }

        target
    }

    /// Computes nearest Schaefer island and its residual variable count, filling `out`
    /// with up to `k` highest-scoring backdoor candidates (pure structural scoring, zero floats).
    pub fn top_k_with_island(
        &mut self,
        trail: &Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
        xor: &WatchedXor,
        ren_flip: &[u8],
        k: usize,
        out: &mut Vec<Lit>,
    ) -> (TargetIsland, usize) {
        out.clear();
        let target = self.score_candidates(trail, cnf_lit_slab, cnf_offs, xor, ren_flip);
        let residual_vars = self.scored.len();

        if self.scored.is_empty() {
            for v in 1..=self.num_vars {
                if trail.vals[v] == 0 {
                    out.push(lit_pos(v));
                    if out.len() >= k {
                        break;
                    }
                }
            }
            return (target, 0);
        }

        let take = k.min(self.scored.len());
        if self.scored.len() <= 32 {
            self.scored
                .sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        } else {
            self.scored
                .select_nth_unstable_by(take - 1, |a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            self.scored[..take].sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        }
        for i in 0..take {
            out.push(self.scored[i].2);
        }
        (target, residual_vars)
    }

    pub fn pick_branch_lit(
        &mut self,
        trail: &Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
        xor: &WatchedXor,
        ren_flip: &[u8],
    ) -> Option<Lit> {
        self.score_candidates(trail, cnf_lit_slab, cnf_offs, xor, ren_flip);
        if let Some(&(_, _, best_lit)) = self
            .scored
            .iter()
            .max_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)))
        {
            return Some(best_lit);
        }
        for v in 1..=self.num_vars {
            if trail.vals[v] == 0 {
                return Some(lit_pos(v));
            }
        }
        None
    }

    /// Fills `out` with up to `k` highest-scoring Nearest-Island Backdoor candidates.
    pub fn top_k_candidates(
        &mut self,
        trail: &Trail,
        cnf_lit_slab: &[Lit],
        cnf_offs: &[u32],
        xor: &WatchedXor,
        ren_flip: &[u8],
        k: usize,
        out: &mut Vec<Lit>,
    ) {
        let _ = self.top_k_with_island(trail, cnf_lit_slab, cnf_offs, xor, ren_flip, k, out);
    }
}

#![allow(dead_code)]
/// Literal encoding: `2 * var` for positive `+var`, `2 * var + 1` for negative `-var`.
/// Variables are 1-indexed (`1..=num_vars`); `0` is reserved as invalid/sentinel.
pub type Lit = u32;

pub const LIT_NONE: Lit = 0;

#[inline(always)]
pub fn lit_pos(var: usize) -> Lit {
    (var as u32) << 1
}

#[inline(always)]
pub fn lit_neg(lit: Lit) -> Lit {
    lit ^ 1
}

#[inline(always)]
pub fn lit_var(lit: Lit) -> usize {
    (lit >> 1) as usize
}

#[inline(always)]
pub fn lit_is_neg(lit: Lit) -> bool {
    (lit & 1) != 0
}

#[inline(always)]
pub fn lit_sign_i8(lit: Lit) -> i8 {
    if lit_is_neg(lit) { -1 } else { 1 }
}

#[inline(always)]
pub fn lit_from_dimacs(signed: i32) -> Lit {
    debug_assert!(signed != 0);
    let v = signed.unsigned_abs() as usize;
    if signed > 0 { lit_pos(v) } else { lit_neg(lit_pos(v)) }
}

#[inline(always)]
pub fn lit_to_dimacs(lit: Lit) -> i32 {
    let v = lit_var(lit) as i32;
    if lit_is_neg(lit) { -v } else { v }
}

#[inline(always)]
pub fn pack_bin(a: Lit, b: Lit) -> u64 {
    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
    ((lo as u64) << 32) | (hi as u64)
}

#[inline(always)]
pub fn unpack_bin(packed: u64) -> (Lit, Lit) {
    ((packed >> 32) as Lit, (packed & 0xFFFF_FFFF) as Lit)
}

/// Compact GF(2) XOR constraint over up to 8 variables: `x_0 ^ ... ^ x_{k-1} = rhs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct XorCut {
    pub vars: [u32; 8],
    pub k: u8,
    pub rhs: u8,
}

impl XorCut {
    pub fn canonical(mut vars: [u32; 8], mut k: usize, mut rhs: u8) -> Self {
        rhs &= 1;
        vars[..k].sort_unstable();
        // Cancel duplicate variables mod 2
        let mut out = 0usize;
        let mut i = 0usize;
        while i < k {
            if i + 1 < k && vars[i] == vars[i + 1] {
                i += 2;
            } else {
                vars[out] = vars[i];
                out += 1;
                i += 1;
            }
        }
        k = out;
        for slot in vars.iter_mut().skip(k) {
            *slot = 0;
        }
        Self { vars, k: k as u8, rhs }
    }
}

/// Weighted cardinality stabbing plane: `sum_{(l, w)} w * [l is true] <= cap`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CardStab {
    pub terms: Vec<(Lit, u32)>,
    pub cap: u32,
}

/// Immutable parsed CNF formula stored in a flat O(L) literal slab.
#[derive(Clone, Debug)]
pub struct Formula {
    pub num_vars: usize,
    pub lit_slab: Vec<Lit>,
    pub clause_offs: Vec<u32>, // length = num_clauses + 1
    pub unit_lits: Vec<Lit>,
    pub unsat_on_load: bool,
}

impl Formula {
    pub fn num_clauses(&self) -> usize {
        self.clause_offs.len().saturating_sub(1)
    }

    pub fn input_lits(&self) -> usize {
        self.lit_slab.len() + self.unit_lits.len()
    }

    pub fn active_vars(&self) -> usize {
        let mut seen = vec![false; self.num_vars + 1];
        let mut count = 0usize;
        for &u in &self.unit_lits {
            let v = lit_var(u);
            if v < seen.len() && !seen[v] {
                seen[v] = true;
                count += 1;
            }
        }
        for &l in &self.lit_slab {
            let v = lit_var(l);
            if v < seen.len() && !seen[v] {
                seen[v] = true;
                count += 1;
            }
        }
        count
    }

    pub fn to_dimacs(&self) -> String {
        let mut out = String::new();
        let total_clauses = self.unit_lits.len() + self.num_clauses();
        out.push_str(&format!("p cnf {} {}\n", self.num_vars, total_clauses));
        for &u in &self.unit_lits {
            out.push_str(&format!("{} 0\n", lit_to_dimacs(u)));
        }
        for cid in 0..self.num_clauses() {
            for &l in self.clause(cid) {
                out.push_str(&format!("{} ", lit_to_dimacs(l)));
            }
            out.push_str("0\n");
        }
        out
    }

    #[inline]
    pub fn clause(&self, cid: usize) -> &[Lit] {
        let s = self.clause_offs[cid] as usize;
        let e = self.clause_offs[cid + 1] as usize;
        &self.lit_slab[s..e]
    }

    pub fn parse_dimacs(text: &str) -> Result<Self, String> {
        let mut num_vars = 0usize;
        let mut lit_slab: Vec<Lit> = Vec::new();
        let mut clause_offs: Vec<u32> = vec![0];
        let mut unit_lits: Vec<Lit> = Vec::new();
        let mut unsat_on_load = false;
        let mut cur: Vec<Lit> = Vec::new();

        for line in text.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('c') {
                continue;
            }
            if trimmed.starts_with('%') {
                break;
            }
            if trimmed.starts_with('p') {
                let parts: Vec<&str> = trimmed.split_whitespace().collect();
                if parts.len() >= 4 && parts[1] == "cnf" {
                    num_vars = parts[2].parse::<usize>().map_err(|e| e.to_string())?;
                }
                continue;
            }
            for tok in trimmed.split_whitespace() {
                let val: i32 = tok.parse().map_err(|e| format!("bad token '{tok}': {e}"))?;
                if val == 0 {
                    // Canonicalize clause: sort, dedup, check tautology
                    cur.sort_unstable();
                    cur.dedup();
                    let mut taut = false;
                    for w in cur.windows(2) {
                        if lit_var(w[0]) == lit_var(w[1]) && w[0] != w[1] {
                            taut = true;
                            break;
                        }
                    }
                    if !taut {
                        match cur.len() {
                            0 => unsat_on_load = true,
                            1 => unit_lits.push(cur[0]),
                            _ => {
                                lit_slab.extend_from_slice(&cur);
                                clause_offs.push(lit_slab.len() as u32);
                            }
                        }
                    }
                    cur.clear();
                } else {
                    let v = val.unsigned_abs() as usize;
                    if v > num_vars {
                        num_vars = v;
                    }
                    cur.push(lit_from_dimacs(val));
                }
            }
        }
        // Flush trailing clause if file omitted final 0
        if !cur.is_empty() {
            cur.sort_unstable();
            cur.dedup();
            let taut = cur.windows(2).any(|w| lit_var(w[0]) == lit_var(w[1]) && w[0] != w[1]);
            if !taut {
                if cur.len() == 1 {
                    unit_lits.push(cur[0]);
                } else {
                    lit_slab.extend_from_slice(&cur);
                    clause_offs.push(lit_slab.len() as u32);
                }
            }
        }

        Ok(Self {
            num_vars,
            lit_slab,
            clause_offs,
            unit_lits,
            unsat_on_load,
        })
    }

    /// Independent O(L) model checker: `model[v] == 1` (true) or `0` (false).
    pub fn verify_model(&self, model: &[u8]) -> bool {
        if self.unsat_on_load || model.len() <= self.num_vars {
            return false;
        }
        for &u in &self.unit_lits {
            let v = lit_var(u);
            let val = model[v] != 0;
            if val == lit_is_neg(u) {
                return false;
            }
        }
        for cid in 0..self.num_clauses() {
            let mut sat = false;
            for &l in self.clause(cid) {
                let v = lit_var(l);
                let val = model[v] != 0;
                if val != lit_is_neg(l) {
                    sat = true;
                    break;
                }
            }
            if !sat {
                return false;
            }
        }
        true
    }
}

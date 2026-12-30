//! Node-local state indexed by the residual formula. Never used as a proof.
use super::*;
pub(super) type Parts = Arc<Vec<(Arc<Formula>, Vec<usize>)>>;
#[derive(Clone, Default)]
pub(super) struct Extra {
    pub(super) cursor: Option<(i64, i64)>, // clause and next sequential literal
    pub candidate: Option<Candidate>,
    parts: Option<Parts>,
    largest: (usize, usize, usize),
    pub active: Option<Arc<Vec<i64>>>,
    pub bitmap: Arc<Vec<bool>>,
}
impl Extra {
    // One open streamed body per residual. A fresh position zero starts
    // another visit. A gap cannot silently reuse a previous sequential read.
    pub(super) fn literal_access(&mut self, cid: i64, pos: i64, linear: bool, w: &mut Work) {
        if linear && pos == 0 {
            w.clause_scans += 1;
        } else if !linear || self.cursor != Some((cid, pos)) {
            w.clause_jumps += 1;
        }
        self.cursor = linear.then_some((cid, pos + 1));
    }

    pub fn parts(&mut self, f: &Formula, w: &mut Work) -> Parts {
        if let Some(parts) = &self.parts {
            w.word_ops += 1;
            return parts.clone();
        }
        let parts: Parts = Arc::new(
            crate::parallel::split_connected_components_orig(f, w)
                .unwrap_or_default()
                .into_iter()
                .map(|(f, vs)| (Arc::new(f), vs))
                .collect(),
        );
        if parts.is_empty() {
            let n = self.active(f, w).len();
            self.largest = (usize::from(n > 0), n, f.input_lits());
        } else {
            self.largest.0 = parts.len();
            for (sub, vs) in parts.iter() {
                w.word_ops += 2;
                self.largest.1 = self.largest.1.max(vs.len());
                self.largest.2 = self.largest.2.max(sub.input_lits());
            }
        }
        self.parts = Some(parts.clone());
        parts
    }
    pub fn summary(&mut self, key: &str, f: &Formula, w: &mut Work) -> i64 {
        self.parts(f, w);
        w.word_ops += 1;
        (match key {
            "largest_component_n" => self.largest.1,
            "largest_component_lits" => self.largest.2,
            _ => self.largest.0,
        }) as i64
    }
    pub fn active(&mut self, f: &Formula, w: &mut Work) -> Arc<Vec<i64>> {
        w.word_ops += 1;
        if let Some(v) = &self.active {
            return v.clone();
        }
        let mut seen = vec![false; f.num_vars + 1];
        w.bytes_copied += seen.len() as u64;
        crate::lit::MeteredFormula::new(f, w).mark_active(&mut seen);
        w.word_ops += seen.len() as u64;
        self.bitmap = Arc::new(seen);
        let ids: Vec<_> = self
            .bitmap
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(i, v)| v.then_some(i as i64))
            .collect();
        w.bytes_copied += 8 * ids.len() as u64;
        let ids = Arc::new(ids);
        self.active = Some(ids.clone());
        ids
    }
}
pub(super) fn compact(parts: &Parts, n: usize, w: &mut Work) -> Parts {
    let mut map = vec![0; n + 1];
    w.bytes_copied += 8 * (n + 1) as u64;
    Arc::new(
        parts
            .iter()
            .map(|(source, ids)| {
                for (i, &v) in ids.iter().enumerate() {
                    map[v] = i + 1;
                }
                w.bytes_copied += 16 * ids.len() as u64 + source.payload_bytes();
                w.word_ops += ids.len() as u64;
                let mut f = (**source).clone();
                f.num_vars = ids.len();
                for l in f.lit_slab.iter_mut().chain(&mut f.unit_lits) {
                    let x = lit_pos(map[lit_var(*l)]);
                    *l = if lit_is_neg(*l) { lit_neg(x) } else { x };
                    w.word_ops += 4;
                    w.literal_reads += 1;
                    w.literal_writes += 1;
                    w.bytes_copied += 4;
                }
                (Arc::new(f), ids.clone())
            })
            .collect(),
    )
}

// One occurrence per (variable, clause). A two-bit polarity mask handles
// duplicate literals and tautologies without transient make/break events.
#[derive(Clone)]
pub(super) struct Candidate {
    pub model: Vec<u8>,
    occ: Vec<Vec<(usize, u8)>>,
    count: Vec<usize>,
    bad: Vec<usize>,
    position: Vec<usize>,
    clauses: usize,
}
impl Candidate {
    fn add_bad(&mut self, c: usize, w: &mut Work) {
        self.position[c] = self.bad.len();
        self.bad.push(c);
        w.bytes_copied += 16;
        w.word_ops += 2;
    }
    pub fn new(f: &Formula, model: Vec<u8>, w: &mut Work) -> Self {
        let n = model.len();
        let m = f.num_clauses() + f.unit_lits.len();
        let mut state = Self {
            model,
            occ: vec![vec![]; n],
            count: vec![0; m],
            bad: vec![],
            position: vec![0; m],
            clauses: f.num_clauses(),
        };
        w.bytes_copied += (8 * n + 16 * m) as u64;
        for c in 0..m {
            let clause = if c < state.clauses {
                f.clause(c)
            } else {
                std::slice::from_ref(&f.unit_lits[c - state.clauses])
            };
            w.clause_scans += 1;
            for &l in clause {
                let v = lit_var(l);
                let list = &mut state.occ[v];
                if list.last().is_none_or(|&(id, _)| id != c) {
                    list.push((c, 0));
                    w.bytes_copied += 9;
                }
                let mask = &mut list.last_mut().unwrap().1;
                let bit = 1 << u8::from(!lit_is_neg(l));
                w.literal_reads += 1;
                w.word_ops += 8;
                if *mask & bit == 0 && bit == 1 << state.model[v] {
                    state.count[c] += 1;
                    w.bytes_copied += 8;
                }
                *mask |= bit;
                w.bytes_copied += 1;
            }
            w.word_ops += 1;
            if state.count[c] == 0 {
                state.add_bad(c, w)
            }
        }
        state
    }
    fn check(&self, v: i64) -> Result<usize, String> {
        if v < 1 || v as usize >= self.model.len() {
            return Err("Candidate variable out of range".into());
        }
        Ok(v as usize)
    }
    pub fn query(&self, key: &str, i: i64, w: &mut Work) -> Result<i64, String> {
        w.word_ops += 3;
        if key == "candidate_unsat" {
            return Ok(self.bad.len() as i64);
        }
        if key == "candidate_unsat_clause" {
            let &id = self
                .bad
                .get(i as usize)
                .ok_or("Unsatisfied index out of range")?;
            return Ok(if id < self.clauses {
                id as i64
            } else {
                -1 - (id - self.clauses) as i64
            });
        }
        let v = self.check(i)?;
        if key == "candidate_value" {
            return Ok(self.model[v] as i64);
        }
        let mut score = 0;
        for &(c, mask) in &self.occ[v] {
            w.watch_visits += 1;
            w.word_ops += 5;
            if mask == 3 {
                continue;
            }
            let loses = mask == 1 << self.model[v];
            if (key == "candidate_break" && loses && self.count[c] == 1)
                || (key == "candidate_make" && !loses && self.count[c] == 0)
            {
                score += 1;
            }
        }
        Ok(score)
    }
    pub fn flip(&mut self, i: i64, w: &mut Work) -> Result<(), String> {
        let v = self.check(i)?;
        self.model[v] ^= 1;
        w.word_ops += 3;
        w.bytes_copied += 1;
        for j in 0..self.occ[v].len() {
            let (c, mask) = self.occ[v][j];
            w.watch_visits += 1;
            w.word_ops += 5;
            if mask == 3 {
                continue;
            }
            w.bytes_copied += 8;
            if mask == 1 << self.model[v] {
                self.count[c] += 1;
                if self.count[c] == 1 {
                    let k = self.position[c];
                    self.bad.swap_remove(k);
                    if k < self.bad.len() {
                        self.position[self.bad[k]] = k;
                        w.bytes_copied += 16;
                    }
                    w.word_ops += 3;
                }
            } else {
                self.count[c] -= 1;
                if self.count[c] == 0 {
                    self.add_bad(c, w)
                }
            }
        }
        Ok(())
    }
}

impl Program {
    pub(super) fn extra_op(
        &mut self,
        ctx: &Context,
        op: &str,
        args: &str,
    ) -> Result<(), StepError> {
        let mut w = Work::default();
        match op {
            "candidate-init" => {
                let mut it = args.split_whitespace();
                let source = match it.next() {
                    Some("scratch") => None,
                    Some("table") => Some(it.next().ok_or("Expected table name")?),
                    _ => return Err("Expected scratch or table NAME".into()),
                };
                let (lo, hi) = it
                    .collect::<Vec<_>>()
                    .join(" ")
                    .split_once("..")
                    .map(|(a, b)| (a.to_string(), b.to_string()))
                    .ok_or("Expected LO..HI")?;
                let lo = self.integer(ctx, &lo)?;
                if self.stopped {
                    return Ok(());
                }
                let hi = self.integer(ctx, &hi)?;
                if self.stopped {
                    return Ok(());
                }
                if lo < 0
                    || hi < lo
                    || hi >= memory::MAX_ARRAY_LEN as i64
                    || hi - lo + 1 != self.formula.num_vars as i64
                {
                    return Err("Expected one candidate entry per variable".into());
                }
                let mut model = vec![0];
                w.bytes_copied += 1;
                for i in lo..=hi {
                    let x = match source {
                        Some(t) => self.memory.table_get(t, i, &mut w)?,
                        None => memory::scratch_get(&self.scratch, i, &mut w)?,
                    };
                    model.push(u8::from(x > 0));
                    w.bytes_copied += 1;
                    w.word_ops += 2;
                }
                self.extra.candidate = Some(Candidate::new(&self.formula, model, &mut w));
            }
            "candidate-flip" => {
                let v = self.integer(ctx, args)?;
                if self.stopped {
                    return Ok(());
                }
                self.extra
                    .candidate
                    .as_mut()
                    .ok_or("Run candidate-init first")?
                    .flip(v, &mut w)?;
            }
            "candidate-verify" => {
                if !args.is_empty() {
                    return Err("candidate-verify takes no arguments".into());
                }
                let c = self
                    .extra
                    .candidate
                    .as_ref()
                    .ok_or("Run candidate-init first")?;
                if crate::lit::MeteredFormula::new(&self.formula, &mut w).verify(&c.model) {
                    w.bytes_copied += c.model.len() as u64;
                    self.model = Some(c.model.clone());
                    self.terminal = Some("SAT");
                    self.steps.push("candidate-verify:sat".into());
                } else {
                    self.bill_work(ctx, op, w);
                    return Err(StepError::Target(
                        "unsat_model",
                        "Candidate failed verification".into(),
                    ));
                }
            }
            "decay" => {
                if self.in_probe {
                    return Err("decay cannot write persistent tables in probe".into());
                }
                let (t, ratio) = args
                    .split_once(char::is_whitespace)
                    .ok_or("Expected table.NAME A/B")?;
                let name = t.strip_prefix("table.").ok_or("Expected table.NAME")?;
                let (a, b) = ratio.split_once('/').ok_or("Expected ratio A/B")?;
                let a = self.integer(ctx, a)?;
                if self.stopped {
                    return Ok(());
                }
                let b = self.integer(ctx, b)?;
                if self.stopped {
                    return Ok(());
                }
                let len = self.memory.table_len(name, &mut w)?;
                let mut start = 0;
                while start < len {
                    let count = (len - start)
                        .min(64)
                        .min(self.compute_fuel.min(self.bulk.fuel) as i64);
                    if count == 0 {
                        self.bill_work(ctx, op, w);
                        if !self.stopped {
                            self.stopped = true;
                            self.stop_reason = Some("compute_fuel");
                        }
                        return Ok(());
                    }
                    self.compute_fuel = self.compute_fuel.min(self.bulk.fuel) - count as usize;
                    self.memory
                        .decay(name, a, b, start, start + count, &mut w, false)?;
                    start += count;
                    if start < len {
                        self.bill_work(ctx, op, std::mem::take(&mut w));
                        if self.stopped {
                            return Ok(());
                        }
                    }
                }
            }
            _ => unreachable!(),
        }
        self.binding_writes += 1;
        self.bill_work(ctx, op, w);
        Ok(())
    }
}

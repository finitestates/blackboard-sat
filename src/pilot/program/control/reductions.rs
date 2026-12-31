//! Streaming scalar reductions. Only the best K scores survive a visit.
use super::*;
use expr::{Domain, ReduceBody, ReduceKind::*, Reduction, MAX_KEYS};
use std::ops::RangeInclusive;

enum Cursor<'a> {
    Active(Arc<Vec<i64>>, usize),
    Range(RangeInclusive<i64>),
    Clause(std::slice::Iter<'a, crate::lit::Lit>),
    // Reborrow by index so the body can use the same cache, even recursively.
    Occ(i64, usize),
}
impl Cursor<'_> {
    fn next(&mut self, ctx: &mut Expr<'_, '_>) -> Result<Option<i64>, String> {
        Ok(match self {
            Self::Active(ids, i) => {
                let x = ids.get(*i).copied();
                *i += 1;
                x
            }
            Self::Range(r) => r.next(),
            Self::Clause(lits) => lits.next().map(|&l| crate::lit::lit_to_dimacs(l) as i64),
            Self::Occ(l, i) => {
                let occ = ctx.ensure_occ()?;
                let lists = if *l > 0 { &occ.pos_occ } else { &occ.neg_occ };
                let x = lists[l.unsigned_abs() as usize].get(*i).copied();
                *i += 1;
                x.map(i64::from)
            }
        })
    }
}

impl<'a, 'b> Expr<'a, 'b> {
    fn cursor(&mut self, domain: &Domain) -> Result<Cursor<'b>, String> {
        if let Domain::Range(lo, hi) = domain {
            let lo = self.eval(lo)?;
            let hi = self.eval(hi)?;
            if lo <= hi
                && hi
                    .checked_sub(lo)
                    .and_then(|d| d.checked_add(1))
                    .is_none_or(|n| n > MAX_FOR_ITERS as i64)
            {
                return Err("Reduction range exceeds 65536 elements".into());
            }
            return Ok(Cursor::Range(lo..=hi));
        }
        if self.hook_mode {
            return Err("Formula reduction is unavailable in Hook".into());
        }
        let f = self.env.formula.ok_or("Missing formula")?;
        Ok(match domain {
            Domain::Active => Cursor::Active(
                self.env
                    .extra
                    .as_mut()
                    .ok_or("Missing node")?
                    .active(f, &mut self.work),
                0,
            ),
            Domain::Clauses => Cursor::Range(0..=f.num_clauses() as i64 - 1),
            Domain::Clause(cid) => {
                let cid = self.eval(cid)?;
                if cid < 0 || cid as usize >= f.num_clauses() {
                    return Err("Clause ID out of range".into());
                }
                Cursor::Clause(f.clause(cid as usize).iter())
            }
            Domain::Occ(lit) => {
                let l = self.eval(lit)?;
                if l == 0 || l.unsigned_abs() > f.num_vars as u64 {
                    return Err("Occurrence literal out of range".into());
                }
                Cursor::Occ(l, 0)
            }
            Domain::Range(..) => unreachable!(),
        })
    }

    pub(super) fn eval_reduce(&mut self, r: &Reduction) -> Result<i64, String> {
        let keys = match &r.body {
            ReduceBody::Single(x) => std::slice::from_ref(x.as_ref()),
            ReduceBody::Tuple(keys) => keys.as_slice(),
        };
        // One local scope per reduction. Bounds see the enclosing topic.
        let mut vars = self.vars.clone();
        vars.insert(r.var.clone(), 0);
        if self.validate_only {
            match &r.domain {
                Domain::Range(lo, hi) => {
                    self.eval(lo)?;
                    self.eval(hi)?;
                }
                Domain::Occ(x) | Domain::Clause(x) => {
                    self.eval(x)?;
                }
                _ => {}
            }
            for e in r.filter.iter().map(Box::as_ref).chain(keys) {
                self.scoped(e, &vars, self.depth)?;
            }
            return Ok(0);
        }
        let mut cursor = self.cursor(&r.domain)?;
        let mut result = i64::from(r.kind == All);
        let mut seen = false;
        let mut best = None;
        let mut best_keys = [None; MAX_KEYS];
        let mut top: Vec<(i64, [i64; MAX_KEYS])> = Vec::new();
        if r.rank > 1 {
            top.reserve_exact(r.rank + 1)
        }
        while let Some(elem) = cursor.next(self)? {
            self.reduction_step()?;
            self.work.tick(1);
            *vars.get_mut(&r.var).unwrap() = elem;
            if let Some(pred) = &r.filter {
                if self.scoped(pred, &vars, self.depth)? == 0 {
                    continue;
                }
            }
            if matches!(r.kind, ArgMax | ArgMin) {
                if r.rank > 1 {
                    let mut scores = [0; MAX_KEYS];
                    for (slot, key) in scores.iter_mut().zip(keys) {
                        *slot = self.scoped(key, &vars, self.depth)?;
                    }
                    let i = top.partition_point(|(_, old)| {
                        if r.kind == ArgMax {
                            *old >= scores
                        } else {
                            *old <= scores
                        }
                    });
                    if i < r.rank {
                        top.insert(i, (elem, scores));
                        if top.len() > r.rank {
                            top.pop();
                        }
                    }
                } else if let Some(incumbent) = best {
                    // Equal prefixes remain valid. A better key invalidates
                    // only the still-unevaluated suffix of this candidate.
                    for (i, key) in keys.iter().enumerate() {
                        let old = match best_keys[i] {
                            Some(v) => v,
                            None => {
                                *vars.get_mut(&r.var).unwrap() = incumbent;
                                let v = self.scoped(key, &vars, self.depth)?;
                                *vars.get_mut(&r.var).unwrap() = elem;
                                best_keys[i] = Some(v);
                                v
                            }
                        };
                        let new = self.scoped(key, &vars, self.depth)?;
                        if new == old {
                            continue;
                        }
                        if (new > old) == (r.kind == ArgMax) {
                            best = Some(elem);
                            best_keys[i] = Some(new);
                            best_keys[i + 1..].fill(None);
                        }
                        break;
                    }
                } else {
                    best = Some(elem);
                    best_keys[0] = Some(self.scoped(&keys[0], &vars, self.depth)?);
                }
                continue;
            }
            let x = self.scoped(&keys[0], &vars, self.depth)?;
            match r.kind {
                Sum => result = result.checked_add(x).ok_or("Active sum overflow")?,
                Count => result += i64::from(x != 0),
                MaxVal => result = if seen { result.max(x) } else { x },
                MinVal => result = if seen { result.min(x) } else { x },
                All if x == 0 => return Ok(0),
                Any if x != 0 => return Ok(1),
                All | Any => {}
                ArgMax | ArgMin => unreachable!(),
            }
            seen = true;
        }
        Ok(if r.rank > 1 {
            top.get(r.rank - 1).map_or(0, |x| x.0)
        } else {
            best.unwrap_or(result)
        })
    }
}

//! Streaming scalar reductions. Only the best K scores survive a visit.
use super::*;
use expr::{Domain, ReduceBody, ReduceKind::*, Reduction};
use std::ops::RangeInclusive;

pub(super) enum Cursor<'a> {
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
    pub(super) fn cursor(&mut self, domain: &Domain, args: &[i64]) -> Result<Cursor<'b>, String> {
        if self.validate_only {
            return Ok(Cursor::Range(0..=0));
        }
        if let Domain::Range(..) = domain {
            return Ok(Cursor::Range(args[0]..=args[1]));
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
            Domain::Clauses => Cursor::Range(0..=f.indexed_count() as i64 - 1),
            Domain::Clause(_) => {
                let cid = args[0];
                if cid < 0 || cid as usize >= f.indexed_count() {
                    return Err("Clause ID out of range".into());
                }
                Cursor::Clause(f.indexed_clause(cid as usize).iter())
            }
            Domain::Occ(_) => {
                let l = args[0];
                if l == 0 || l.unsigned_abs() > f.num_vars() as u64 {
                    return Err("Occurrence literal out of range".into());
                }
                Cursor::Occ(l, 0)
            }
            Domain::Range(..) => unreachable!(),
        })
    }
}

use std::cmp::Ordering;
use std::collections::BinaryHeap;

// The worst retained candidate is at the root. Later equal scores lose.
#[derive(Eq, PartialEq)]
struct Candidate {
    scores: Vec<i64>,
    ordinal: u64,
    elem: i64,
    maximize: bool,
}
impl Ord for Candidate {
    fn cmp(&self, other: &Self) -> Ordering {
        let order = self.scores.cmp(&other.scores);
        (if self.maximize {
            order.reverse()
        } else {
            order
        })
        .then(self.ordinal.cmp(&other.ordinal))
    }
}
impl PartialOrd for Candidate {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

enum Stage {
    Visit,
    Filter,
    Score,
    Old,
    New,
}
pub(super) enum Action {
    Evaluate(usize, i64),
    Done(i64),
}
pub(super) struct Fold<'a> {
    pub code: &'a [expr::Node],
    spec: &'a Reduction,
    cursor: Cursor<'a>,
    elem: i64,
    acc: i64,
    seen: u64,
    stage: Stage,
    index: usize,
    prefix: Vec<i64>,
    heap: BinaryHeap<Candidate>,
    pub slots: usize,
}
impl<'a> Fold<'a> {
    pub fn new(code: &'a [expr::Node], spec: &'a Reduction, cursor: Cursor<'a>) -> Self {
        Self {
            code,
            spec,
            cursor,
            elem: 0,
            acc: i64::from(spec.kind == All),
            seen: 0,
            stage: Stage::Visit,
            index: 0,
            prefix: vec![],
            heap: BinaryHeap::new(),
            slots: 0,
        }
    }
    fn append(&mut self, value: i64, space: usize) -> Result<(), String> {
        if self.prefix.len() == self.prefix.capacity() {
            let growth = self.prefix.len().max(1);
            machine::admit(self.slots + growth, space)?;
            self.prefix
                .try_reserve_exact(growth)
                .map_err(|_| "Key allocation failed")?;
            self.slots += growth;
        }
        self.prefix.push(value);
        Ok(())
    }
    pub fn advance(
        &mut self,
        ctx: &mut Expr<'_, '_>,
        x: i64,
        space: usize,
    ) -> Result<Action, String> {
        use Action::*;
        use Stage::*;
        let r = self.spec;
        let keys = match &r.body {
            ReduceBody::Single(k) => std::slice::from_ref(k),
            ReduceBody::Tuple(v) => v.as_slice(),
        };
        let max = r.kind == ArgMax;
        loop {
            match self.stage {
                Visit => {
                    let Some(v) = self.cursor.next(ctx)? else {
                        return Ok(Done(if r.rank == 1 {
                            self.acc
                        } else if self.heap.len() == r.rank {
                            self.heap.peek().unwrap().elem
                        } else {
                            0
                        }));
                    };
                    if !ctx.validate_only {
                        ctx.reduction_step()?;
                        ctx.work.tick(1)
                    }
                    self.elem = v;
                    if let Some(pred) = r.filter {
                        self.stage = Filter;
                        return Ok(Evaluate(pred, v));
                    }
                }
                Filter if x == 0 && !ctx.validate_only => {
                    self.stage = Visit;
                    continue;
                }
                Filter => {}
                Old => {
                    self.append(x, space)?;
                    self.stage = New;
                    return Ok(Evaluate(keys[self.index], self.elem));
                }
                New => {
                    let i = self.index;
                    if self.seen == 0 {
                        self.acc = self.elem;
                        self.append(x, space)?;
                        self.seen = 1;
                    } else if x == self.prefix[i] {
                        self.index += 1;
                        if self.index < keys.len() {
                            return Ok(self.compare_key(keys));
                        }
                    } else if (x > self.prefix[i]) == max {
                        self.acc = self.elem;
                        self.prefix[i] = x;
                        // Truncation keeps the backing allocation charged.
                        self.prefix.truncate(i + 1)
                    }
                    self.stage = Visit;
                    continue;
                }
                Score => {
                    if ctx.validate_only {
                        self.index += 1;
                        if self.index < keys.len() {
                            return Ok(Evaluate(keys[self.index], 0));
                        }
                        return Ok(Done(0));
                    }
                    match r.kind {
                        Sum => self.acc = self.acc.checked_add(x).ok_or("Active sum overflow")?,
                        Count => {
                            self.acc = self
                                .acc
                                .checked_add(i64::from(x != 0))
                                .ok_or("Count overflow")?
                        }
                        MaxVal => self.acc = if self.seen > 0 { self.acc.max(x) } else { x },
                        MinVal => self.acc = if self.seen > 0 { self.acc.min(x) } else { x },
                        All if x == 0 => return Ok(Done(0)),
                        Any if x != 0 => return Ok(Done(1)),
                        All | Any => {}
                        ArgMax | ArgMin => {
                            self.append(x, space)?;
                            self.index += 1;
                            if self.index < keys.len() {
                                return Ok(Evaluate(keys[self.index], self.elem));
                            }
                            let n = self.heap.len();
                            if r.rank > 16 || keys.len() > 8 {
                                ctx.work
                                    .tick(keys.len() as u64 * (1 + (n + 1).ilog2() as u64));
                            }
                            let candidate = Candidate {
                                scores: std::mem::take(&mut self.prefix),
                                ordinal: self.seen,
                                elem: self.elem,
                                maximize: max,
                            };
                            if n < r.rank {
                                if n == self.heap.capacity() {
                                    let growth = n.max(1).min(r.rank - n);
                                    machine::admit(self.slots + growth, space)?;
                                    self.heap
                                        .try_reserve_exact(growth)
                                        .map_err(|_| "Rank allocation failed")?;
                                    self.slots += growth;
                                }
                                self.heap.push(candidate);
                            } else {
                                let mut worst = self.heap.peek_mut().unwrap();
                                if candidate < *worst {
                                    *worst = candidate
                                }
                                self.slots -= keys.len().next_power_of_two();
                            }
                        }
                    }
                    self.seen += 1;
                    self.stage = Visit;
                    continue;
                }
            }
            self.index = 0;
            if matches!(r.kind, ArgMax | ArgMin) && r.rank == 1 && !ctx.validate_only {
                return Ok(self.compare_key(keys));
            }
            self.stage = Score;
            return Ok(Evaluate(keys[0], self.elem));
        }
    }
    fn compare_key(&mut self, keys: &[usize]) -> Action {
        let old = self.seen != 0 && self.index == self.prefix.len();
        self.stage = if old { Stage::Old } else { Stage::New };
        Action::Evaluate(keys[self.index], if old { self.acc } else { self.elem })
    }
}

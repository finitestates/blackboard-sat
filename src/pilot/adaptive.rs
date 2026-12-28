//! Per-formula scratch and charged policy operations. Logical byte sizes are
//! independent of the host pointer width. No scratch survives a formula change.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Scratch {
    pub cone: Option<Arc<Cone>>,
    pub cut: Option<(Vec<usize>, usize, usize)>,
    pub groups: Option<Arc<Groups>>,
}
pub(super) struct Groups {
    pub degree: Vec<usize>,
    pub sets: Vec<Vec<Lit>>,
}
pub(super) struct Cone {
    pub seeds: Vec<usize>,
    pub hops: usize,
    pub dist: Vec<u8>,
    pub selected: Vec<bool>,
    pub vars: Vec<bool>,
    pub clauses: usize,
    pub size: usize,
}
impl Cone {
    pub fn matches(&self, spec: &FlLocalSpec, w: &mut Work) -> bool {
        w.word_ops += 2 + spec.seeds.len() as u64;
        self.hops == spec.hops && self.seeds == spec.seeds
    }
    pub fn build(f: &Formula, spec: &FlLocalSpec, w: &mut Work) -> Self {
        let (dist, mut selected, _) = flight::neighborhood(f, spec, w);
        let (vars, clauses) = flight::cone_counts(f, spec, w, &dist, &mut selected);
        let size = vars.iter().filter(|&&v| v).count();
        w.word_ops += vars.len() as u64 + 1;
        w.bytes_copied += 8 * spec.seeds.len() as u64 + 24;
        Self {
            seeds: spec.seeds.clone(),
            hops: spec.hops,
            dist,
            selected,
            vars,
            clauses,
            size,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Sample {
    pub conflicts: u64,
    pub forced: u64,
    pub ticks: u64,
    pub removed: u64,
}
#[derive(Clone, Default)]
pub(super) struct Window(pub Arc<Vec<Sample>>, pub usize);
impl Window {
    pub fn push(&mut self, s: Sample) -> Work {
        // Explicit copy on first write in each node. Keep sibling histories immutable.
        let mut w = Work {
            word_ops: 2,
            bytes_copied: 32,
            ..Default::default()
        };
        if Arc::get_mut(&mut self.0).is_none() {
            w.bytes_copied += 32 * self.0.len() as u64;
            let mut next = Vec::with_capacity(32);
            next.extend_from_slice(&self.0);
            self.0 = Arc::new(next);
        }
        let v = Arc::make_mut(&mut self.0);
        if v.len() == 32 {
            v[self.1] = s;
            self.1 = (self.1 + 1) % 32;
            w.word_ops += 2;
        } else {
            v.push(s);
        }
        w
    }
    pub fn metric(&self, name: &str, w: &mut Work) -> f64 {
        if name == "recent_probe_calls" {
            return self.0.len() as f64;
        }
        w.word_ops += self.0.len() as u64;
        self.0
            .iter()
            .map(|s| match name {
                "recent_probe_conflicts" => s.conflicts,
                "recent_probe_forced" => s.forced,
                "recent_probe_ticks" => s.ticks,
                "recent_probe_lits_removed" => s.removed,
                _ => unreachable!(),
            } as f64)
            .sum()
    }
}

pub(super) fn order(f: &Formula, choices: &mut [Lit], mode: &str) -> Work {
    let k = choices.len() as u64;
    let mut w = Work::default();
    if mode == "reverse" {
        choices.reverse();
        w.word_ops = k / 2;
        w.bytes_copied = 8 * (k / 2);
        return w;
    }
    let mut score = vec![0u64; 2 * (f.num_vars + 1)];
    w.bytes_copied = 8 * score.len() as u64;
    w.literal_reads = f.input_lits() as u64;
    for &l in f.lit_slab.iter().chain(&f.unit_lits) {
        score[l as usize] += 1;
        w.word_ops += 1;
    }
    let mut keys = Vec::with_capacity(choices.len());
    for &l in choices.iter() {
        let opp = score[lit_neg(l) as usize];
        w.word_ops += 2;
        keys.push(if mode == "degree" {
            u64::MAX - (opp + score[l as usize])
        } else {
            opp
        });
    }
    w.bytes_copied += 8 * k;
    // Stable insertion sort. A verified k-way choice already has k(k-1)/2 edges.
    for i in 1..choices.len() {
        let mut j = i;
        while j > 0 {
            w.word_ops += 1;
            if keys[j - 1] <= keys[j] {
                break;
            }
            keys.swap(j - 1, j);
            choices.swap(j - 1, j);
            w.bytes_copied += 24;
            w.word_ops += 1;
            j -= 1;
        }
    }
    w
}

impl Groups {
    pub fn pick(&self, sel: &str, index: usize, w: &mut Work) -> Option<SelectorValue> {
        // Sort lightweight keys, never clones of the discovered clauses.
        // Charge a deterministic comparison bound independent of the host sort.
        if sel == "@top-eo-var" {
            let mut counts = vec![0usize; self.degree.len()];
            for g in &self.sets {
                w.word_ops += g.len() as u64;
                for &l in g {
                    counts[lit_var(l)] += 1;
                }
            }
            let mut vars: Vec<_> = (1..counts.len()).filter(|&v| counts[v] > 0).collect();
            w.bytes_copied += 8 * (counts.len() + vars.len()) as u64;
            w.word_ops += counts.len() as u64;
            rank_work(w, vars.len(), 8);
            vars.sort_unstable_by_key(|&v| (std::cmp::Reverse(counts[v]), v));
            return vars.get(index).copied().map(SelectorValue::Var);
        }
        let mut order = Vec::with_capacity(self.sets.len());
        for (i, g) in self.sets.iter().enumerate() {
            let pressure = if sel == "@tightest-eo" {
                w.word_ops += g.len() as u64;
                g.iter().map(|&l| self.degree[lit_var(l)]).sum::<usize>()
            } else {
                0
            };
            order.push((g.len(), std::cmp::Reverse(pressure), i));
        }
        w.bytes_copied += 24 * order.len() as u64;
        rank_work(w, order.len(), 24);
        order.sort_unstable();
        let g = &self.sets[order.get(index)?.2];
        w.word_ops += g.len() as u64;
        w.bytes_copied += 8 * g.len() as u64;
        Some(SelectorValue::Lits(
            g.iter().map(|&l| lit_to_dimacs(l) as i64).collect(),
        ))
    }
}
pub(super) fn rank_work(w: &mut Work, n: usize, width: u64) {
    let moves = n as u64 * (n.max(1).ilog2() as u64 + 1);
    w.word_ops += moves;
    w.bytes_copied += moves * width;
}

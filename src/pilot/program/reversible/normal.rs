//! Binary implication graph and selector storage shared across policy nodes.
use super::*;
use std::cmp::Reverse;

#[derive(Default, Clone, Copy)]
struct Vertex {
    index: usize,
    low: usize,
    next: usize,
    comp: usize,
    rep: Lit,
}

pub(super) struct PilotScratch {
    pub sym: symmetry::SymScratch,
    vertices: Vec<Vertex>,
    stack: Vec<usize>,
    path: Vec<usize>,
    edges: Vec<(Lit, Lit)>,
    binaries: Vec<(Lit, Lit, usize)>,
    ids: Vec<usize>,
    scores: Vec<(u64, u64)>,
    cands: Vec<Lit>,
    pairs: Vec<(Lit, Lit)>,
    pub seen: Vec<bool>,
    pub queue: Vec<usize>,
    pub row: Vec<Lit>,
}
fn pair(a: Lit, b: Lit) -> (Lit, Lit) {
    (a.min(b), a.max(b))
}

impl PilotScratch {
    pub fn new(n: usize, m: usize) -> Self {
        let size = 2 * (n + 1);
        Self {
            sym: Default::default(),
            vertices: Vec::new(),
            stack: Vec::new(),
            path: Vec::new(),
            edges: Vec::with_capacity(2 * m),
            binaries: Vec::new(),
            ids: Vec::new(),
            scores: vec![(0, 0); size],
            cands: Vec::with_capacity(size),
            pairs: Vec::new(),
            seen: vec![false; n + 1],
            queue: Vec::with_capacity(n),
            row: Vec::with_capacity(n),
        }
    }

    pub fn metrics(&mut self, b: &impl BoardView) -> [i64; 3] {
        self.seen.fill(false);
        let mut vars = 0;
        let mut lits = 0;
        for &l in b.active_cnf().flatten() {
            lits += 1;
            if !std::mem::replace(&mut self.seen[lit_var(l)], true) {
                vars += 1;
            }
        }
        [vars, b.active_clause_count() as i64, lits]
    }

    pub fn ranked(&mut self, b: &impl BoardView, jw: bool, i: usize) -> Option<Lit> {
        self.scores.fill((0, 0));
        self.cands.clear();
        for c in b.active_cnf() {
            for &l in c {
                let key = if jw { l } else { lit_pos(lit_var(l)) };
                let s = &mut self.scores[key as usize];
                if s.0 == 0 {
                    self.cands.push(key);
                }
                if jw {
                    s.0 += 1 << 16usize.saturating_sub(c.len());
                } else {
                    s.0 += 1;
                    s.1 += u64::from(c.len() == 2);
                }
            }
        }
        if i >= self.cands.len() {
            return None;
        }
        let (_, l, _) = self
            .cands
            .select_nth_unstable_by_key(i, |&l| (Reverse(self.scores[l as usize]), l));
        Some(*l)
    }

    pub fn top_pair(&mut self, b: &impl BoardView, limit: usize) -> Option<(Lit, Lit)> {
        self.pairs.clear();
        self.pairs.reserve(3 * limit);
        for c in b.active_cnf().take(limit) {
            if matches!(c.len(), 2 | 3) {
                for (i, &a) in c.iter().enumerate() {
                    for &v in &c[..i] {
                        if lit_var(a) != lit_var(v) {
                            self.pairs.push(pair(a, v));
                        }
                    }
                }
            }
        }
        self.pairs.sort_unstable();
        self.pairs
            .chunk_by(|a, b| a == b)
            .max_by_key(|g| (g.len(), Reverse(g[0])))
            .map(|g| g[0])
    }

    pub fn tightest(&mut self, b: &impl BoardView) -> Option<Vec<Lit>> {
        self.edges.clear();
        self.scores.fill((0, 0));
        for c in b.active_cnf() {
            if let &[a, v] = c {
                self.edges.push(pair(lit_neg(a), lit_neg(v)));
            }
            for &l in c {
                self.scores[lit_var(l)].0 += 1;
            }
        }
        if self.edges.is_empty() {
            return None;
        }
        self.edges.sort_unstable();
        self.cands.clear();
        let mut best = None;
        for c in b.active_cnf() {
            if c.len() < 2
                || !c.iter().enumerate().all(|(i, &a)| {
                    c[..i].iter().all(|&v| {
                        lit_var(a) != lit_var(v) && self.edges.binary_search(&pair(a, v)).is_ok()
                    })
                })
            {
                continue;
            }
            let score = (
                c.len(),
                Reverse(c.iter().map(|&l| self.scores[lit_var(l)].0).sum::<u64>()),
            );
            if best.is_some_and(|s| s < score) {
                continue;
            }
            self.row.clear();
            self.row.extend_from_slice(c);
            self.row.sort_unstable();
            if best != Some(score) || self.row < self.cands {
                self.cands.clone_from(&self.row);
                best = Some(score);
            }
        }
        best.map(|_| self.cands.clone())
    }

    // Iterative Tarjan. A discovered vertex with component zero is on stack.
    // Components are numbered as they finish, sinks first.
    fn components(&mut self, b: &impl BoardView) -> bool {
        self.edges.clear();
        let mut binary = true;
        for c in b.active_cnf() {
            if let &[a, v] = c {
                self.edges.extend([(lit_neg(a), v), (lit_neg(v), a)]);
            } else {
                binary = false;
            }
        }
        self.edges.sort_unstable();
        let end = 2 * (b.num_vars() + 1);
        self.vertices.clear();
        self.vertices.resize(end, Vertex::default());
        self.stack.reserve(end);
        self.path.reserve(end);
        let (mut index, mut comp) = (0, 0);
        for root in 2..end {
            if self.vertices[root].index != 0 {
                continue;
            }
            self.path.push(root);
            while let Some(&v) = self.path.last() {
                let node = &mut self.vertices[v];
                if node.index == 0 {
                    index += 1;
                    node.index = index;
                    node.low = index;
                    node.next = self.edges.partition_point(|&(a, _)| (a as usize) < v);
                    self.stack.push(v);
                }
                if let Some(&(_, w)) = self.edges.get(node.next).filter(|&&(a, _)| a as usize == v)
                {
                    node.next += 1;
                    let w = w as usize;
                    let child = self.vertices[w];
                    if child.index == 0 {
                        self.path.push(w);
                    } else if child.comp == 0 {
                        self.vertices[v].low = self.vertices[v].low.min(child.index);
                    }
                    continue;
                }
                let low = node.low;
                if low == node.index {
                    comp += 1;
                    loop {
                        let u = self.stack.pop().unwrap();
                        self.vertices[u].comp = comp;
                        if u == v {
                            break;
                        }
                    }
                }
                self.path.pop();
                if let Some(&p) = self.path.last() {
                    self.vertices[p].low = self.vertices[p].low.min(low);
                }
            }
        }
        binary
    }
}

impl Session<'_> {
    fn compact(&mut self) -> ResultStep<Flow> {
        let s = &mut self.scratch;
        s.binaries.clear();
        s.edges.clear();
        s.ids.clear();
        s.binaries.reserve(self.board.indexed_count());
        s.ids.reserve(self.board.indexed_count());
        for (i, c) in self.board.active_cnf().enumerate() {
            if let &[a, b] = c {
                let (x, y) = pair(a, b);
                s.binaries.push((x, y, i));
                s.edges.extend([(a, b), (b, a)]);
            }
        }
        s.binaries.sort_unstable();
        for g in s.binaries.chunk_by(|a, b| (a.0, a.1) == (b.0, b.1)) {
            s.ids.extend(g[1..].iter().map(|t| t.2));
        }
        s.ids.sort_unstable();
        for &id in s.ids.iter().rev() {
            self.board.hide_indexed(id);
        }
        s.edges.sort_unstable();
        for &(a, b) in &s.edges {
            if (a == b || s.edges.binary_search(&(a, lit_neg(b))).is_ok())
                && !self.board.propagate(Some(a), &mut self.stats)
            {
                return Ok(Flow::Answer(None));
            }
        }
        Ok(Flow::Next)
    }

    fn scc(&mut self, solve: bool) -> ResultStep<Flow> {
        let binary = self.scratch.components(&self.board);
        let nodes = &mut self.scratch.vertices;
        for v in 1..=self.board.num_vars() {
            let p = 2 * v;
            let (a, b) = (nodes[p].comp, nodes[p + 1].comp);
            if a == b {
                return Ok(Flow::Answer(None));
            }
            if nodes[a].rep == 0 {
                nodes[a].rep = p as Lit;
                nodes[b].rep = (p + 1) as Lit;
            }
        }
        if binary && solve {
            let mut m = vec![0; self.board.num_vars() + 1];
            for (v, out) in m.iter_mut().enumerate().skip(1) {
                *out = u8::from(nodes[2 * v].comp < nodes[2 * v + 1].comp);
            }
            return self.finish(m);
        }
        for v in 1..=self.board.num_vars() {
            let rep = nodes[nodes[2 * v].comp].rep;
            if lit_var(rep) == v || self.board.assigned(lit_pos(v)).is_some() {
                continue;
            }
            if let Some(value) = self.board.assigned(rep) {
                if !self
                    .board
                    .propagate(Some(lit_pos(v) ^ u32::from(!value)), &mut self.stats)
                {
                    return Ok(Flow::Answer(None));
                }
            } else if self
                .board
                .subst_step_fwd(v as u32, lit_to_dimacs(rep))
                .map_err(|_| miss("subst_rejected"))?
                .conflict
            {
                return Ok(Flow::Answer(None));
            }
        }
        Ok(Flow::Next)
    }

    pub fn normalize(&mut self, op: &str, args: &str) -> ResultStep<Flow> {
        let mode = match (op, args.trim()) {
            ("normalize", "" | "t0") | ("pass", "t0") => "t0",
            ("compact", "" | "plain") | ("normalize", "compact" | "compact plain") => "compact",
            ("scc", "" | "equiv") | ("normalize", "scc" | "scc equiv") => "scc",
            ("scc", "solve") | ("normalize", "scc solve") => "solve",
            _ => return Err("Unknown reversible normalization".into()),
        };
        loop {
            let before = self.scratch.metrics(&self.board);
            self.charge(before[1] as u64)?;
            if matches!(mode, "compact" | "t0") {
                let flow = self.compact()?;
                if mode == "compact" || !matches!(flow, Flow::Next) {
                    return Ok(flow);
                }
                if before != self.scratch.metrics(&self.board) {
                    continue;
                }
            }
            let flow = self.scc(mode == "solve")?;
            if mode != "t0"
                || !matches!(flow, Flow::Next)
                || before == self.scratch.metrics(&self.board)
            {
                return Ok(flow);
            }
        }
    }
}

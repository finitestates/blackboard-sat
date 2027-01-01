//! Verified variable permutations. A lexicographic maximum in each orbit
//! satisfies the new clauses. Projection simply drops fresh prefix flags.
use super::*;
use std::cmp::Ordering;

// Explicit heap operations keep comparison and movement charges independent
// of the standard library's sorting algorithm and the host pointer size.
fn sort<T>(a: &mut [T], _bytes: u64, cmp: impl Fn(&T, &T, &mut Work) -> Ordering, w: &mut Work) {
    let mut steps = a.len() as u64;
    let sift = |a: &mut [T], mut root: usize, end: usize, steps: &mut u64, w: &mut Work| {
        while 2 * root + 1 < end {
            let mut child = 2 * root + 1;
            *steps += 1;
            if child + 1 < end && cmp(&a[child], &a[child + 1], w).is_lt() {
                child += 1;
            }
            if !cmp(&a[root], &a[child], w).is_lt() {
                break;
            }
            a.swap(root, child);
            root = child;
        }
    };
    for root in (0..a.len() / 2).rev() {
        sift(a, root, a.len(), &mut steps, w);
    }
    for end in (1..a.len()).rev() {
        a.swap(0, end);
        sift(a, 0, end, &mut steps, w);
    }
    w.tick(steps);
}
fn literal(a: &Lit, b: &Lit, _w: &mut Work) -> Ordering {
    a.cmp(b)
}
fn clause(a: &[Lit], b: &[Lit], w: &mut Work) -> Ordering {
    w.tick(1);
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

pub(super) fn apply(f: &Formula, args: &str) -> Result<SeqStepOutcome, String> {
    Ok(apply_with_work(f, args).0?)
}

pub(super) fn apply_with_work(
    f: &Formula,
    args: &str,
) -> (Result<SeqStepOutcome, StepError>, Work) {
    let mut w = Work::default();
    let res = apply_inner(f, args, &mut w);
    (res, w)
}

type VarSig = (u32, u32, u32, u32, u32, u32, u64, u64, u64, u64);

#[derive(Default)]
pub(super) struct Rows {
    lits: Vec<Lit>,
    spans: Vec<(usize, usize)>,
}
impl Rows {
    fn reset(&mut self, m: usize, l: usize) {
        self.lits.clear();
        self.spans.clear();
        self.spans.reserve(m);
        self.lits.reserve(l);
    }
    fn push(&mut self, row: impl IntoIterator<Item = Lit>, w: &mut Work) {
        let start = self.lits.len();
        self.lits.extend(row);
        sort(&mut self.lits[start..], 4, literal, w);
        self.spans.push((start, self.lits.len()));
    }
    fn order(&mut self, w: &mut Work) {
        let l = &self.lits;
        sort(
            &mut self.spans,
            24,
            |&(a, b), &(c, d), w| clause(&l[a..b], &l[c..d], w),
            w,
        );
    }
    fn get(&self, i: usize) -> &[Lit] {
        let (a, b) = self.spans[i];
        &self.lits[a..b]
    }
    fn same(&self, b: &Self, w: &mut Work) -> bool {
        (0..self.spans.len()).all(|i| clause(self.get(i), b.get(i), w).is_eq())
    }
}
// Generated cycles have length 2..=8. Zero padding sorts like a shorter
// slice, since all variable IDs are positive.
type Cycle = [usize; 8];
fn swap_cycle(a: usize, b: usize) -> Cycle {
    [a.min(b), a.max(b), 0, 0, 0, 0, 0, 0]
}
#[derive(Default)]
pub(super) struct SymScratch {
    original: Rows,
    image: Rows,
    local: Rows,
    local_image: Rows,
    sigs: Vec<VarSig>,
    active: Vec<bool>,
    vars: Vec<usize>,
    groups: Vec<(usize, usize)>,
    perm: Vec<usize>,
    occ: Vec<(usize, usize)>,
    unit_mask: Vec<u8>,
    touched: Vec<usize>,
    cycles: Vec<Cycle>,
    tried: Vec<Cycle>,
    ranges: Vec<(usize, usize)>,
    used: Vec<bool>,
    seeds: Vec<(usize, usize)>,
    pairs: Vec<(Lit, Lit)>,
}
fn build_original_and_sigs(
    f: &impl crate::reversible::BoardView,
    w: &mut Work,
    s: &mut SymScratch,
) {
    let n = f.num_vars();
    let SymScratch {
        original,
        sigs,
        active,
        ..
    } = s;
    active.clear();
    active.resize(n + 1, false);
    sigs.clear();
    sigs.resize(n + 1, Default::default());
    original.reset(
        f.indexed_count() + f.separate_units().len(),
        f.active_lit_count() + f.separate_units().len(),
    );
    let mut scanned = (n + 1) as u64;
    for row in (0..f.indexed_count())
        .map(|id| f.indexed_clause(id))
        .chain(f.separate_units().iter().map(std::slice::from_ref))
    {
        let len = row.len();
        scanned += 1 + len as u64;
        for &l in row {
            let v = lit_var(l);
            active[v] = true;
            if lit_is_neg(l) {
                sigs[v].1 += 1;
                sigs[v].7 += len as u64;
                if len == 2 {
                    sigs[v].3 += 1;
                } else if len == 3 {
                    sigs[v].5 += 1;
                }
            } else {
                sigs[v].0 += 1;
                sigs[v].6 += len as u64;
                if len == 2 {
                    sigs[v].2 += 1;
                } else if len == 3 {
                    sigs[v].4 += 1;
                }
            }
        }
        original.push(row.iter().copied(), w);
    }
    w.tick(scanned);
    // Second quick pass over binary clauses to fold partner degrees into each signature.
    for id in 0..f.indexed_count() {
        let row = f.indexed_clause(id);
        if let &[a, b] = row {
            let (va, vb) = (lit_var(a), lit_var(b));
            let da = (sigs[va].0 + sigs[va].1) as u64;
            let db = (sigs[vb].0 + sigs[vb].1) as u64;
            if lit_is_neg(a) {
                sigs[va].9 += db;
            } else {
                sigs[va].8 += db;
            }
            if lit_is_neg(b) {
                sigs[vb].9 += da;
            } else {
                sigs[vb].8 += da;
            }
        }
    }
    w.tick(f.indexed_count() as u64);
    original.order(w);
    w.tick(n as u64);
}

pub(super) fn has_binary_exclusion(original: &Rows, x: Lit, y: Lit, w: &mut Work) -> bool {
    let exclusion = [lit_neg(x.min(y)), lit_neg(x.max(y))];
    w.tick(1);
    let (mut lo, mut hi) = (0, original.spans.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match clause(original.get(mid), &exclusion, w) {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return true,
        }
    }
    false
}

fn verify_cycles(
    f: &impl crate::reversible::BoardView,
    original: &Rows,
    cycles: &[Cycle],
    perm: &mut Vec<usize>,
    image: &mut Rows,
    w: &mut Work,
) -> bool {
    perm.clear();
    perm.resize(f.num_vars() + 1, 0);
    w.tick(perm.len() as u64);
    for c in cycles {
        let cyc = &c[..c.iter().position(|&v| v == 0).unwrap_or(8)];
        for i in 0..cyc.len() {
            let u = cyc[i];
            if perm[u] != 0 {
                return false;
            }
            perm[u] = cyc[(i + 1) % cyc.len()];
        }
        w.tick(cyc.len() as u64);
    }
    image.reset(original.spans.len(), original.lits.len());
    let mut scanned = 0u64;
    for row in (0..f.indexed_count())
        .map(|id| f.indexed_clause(id))
        .chain(f.separate_units().iter().map(std::slice::from_ref))
    {
        scanned += 1 + row.len() as u64;
        image.push(
            row.iter().map(|&l| {
                let v = perm[lit_var(l)];
                if v == 0 {
                    l
                } else {
                    lit_pos(v) | (l & 1)
                }
            }),
            w,
        );
    }
    w.tick(scanned);
    image.order(w);
    original.same(image, w)
}

fn discover_symmetry(
    f: &impl crate::reversible::BoardView,
    compact: bool,
    prefix_len: Option<usize>,
    limit: usize,
    w: &mut Work,
    s: &mut SymScratch,
) -> Result<(), StepError> {
    build_original_and_sigs(f, w, s);
    let SymScratch {
        original,
        image,
        local,
        local_image,
        sigs,
        active,
        vars,
        groups,
        perm,
        occ,
        unit_mask,
        touched,
        cycles: cycs,
        tried,
        ranges,
        used,
        seeds: seed_pairs,
        pairs,
    } = s;
    let n = f.num_vars();
    vars.clear();
    vars.reserve(n);
    vars.extend((1..=n).filter(|&v| active[v]));
    vars.sort_unstable_by_key(|&v| (sigs[v], v));
    groups.clear();
    let mut start = 0;
    while start < vars.len() {
        let mut end = start + 1;
        while end < vars.len() && sigs[vars[start]] == sigs[vars[end]] {
            end += 1;
        }
        if end - start >= 2 {
            groups.push((start, end));
        }
        start = end;
    }
    groups.sort_unstable_by_key(|&(a, _)| vars[a]);
    w.tick(n as u64);
    if groups.is_empty() {
        return Err(StepError::Target(
            "no_symmetry",
            format!("No verified symmetry found within limit={limit}"),
        ));
    }

    tried.clear();
    tried.reserve((4 * n).min(512));
    ranges.clear();
    ranges.reserve(32);
    cycs.clear();
    cycs.reserve(n / 2);
    used.resize(n + 1, false);
    pairs.clear();
    pairs.reserve(n);
    let mut checks = 0;
    let mut test_cycles = |norm: &mut Vec<Cycle>, checks: &mut usize, w: &mut Work| -> Option<()> {
        if norm.is_empty() || *checks >= limit {
            return None;
        }
        norm.sort_unstable();
        if ranges.iter().any(|&(a, b)| tried[a..b] == norm[..]) {
            return None;
        }
        let start = tried.len();
        tried.extend_from_slice(norm);
        ranges.push((start, tried.len()));
        pairs.clear();
        pairs.extend(norm.iter().flat_map(|c| {
            c.windows(2)
                .take_while(|p| p[1] != 0)
                .map(|p| (lit_pos(p[0]), lit_pos(p[1])))
        }));
        if let Some(k) = prefix_len {
            if k > pairs.len() || (compact && k > 8) {
                return None;
            }
        }
        if compact {
            let check_n = prefix_len.unwrap_or_else(|| pairs.len().min(8));
            if !pairs[..check_n]
                .iter()
                .all(|&(x, y)| has_binary_exclusion(original, x, y, w))
            {
                return None;
            }
        }
        *checks += 1;
        if verify_cycles(f, original, norm, perm, image, w) {
            Some(())
        } else {
            None
        }
    };

    // Build compact per-variable incidence lists so direct 2-variable transpositions
    // can be checked in O(deg(u) log deg(u)) without starving Pass 2/3 block checks.
    occ.clear();
    occ.reserve(original.lits.len());
    unit_mask.clear();
    unit_mask.resize(n + 1, 0);
    for id in 0..f.indexed_count() {
        for &l in f.indexed_clause(id) {
            occ.push((lit_var(l), id));
        }
    }
    occ.sort_unstable();
    for &u in f.separate_units() {
        unit_mask[lit_var(u)] |= if lit_is_neg(u) { 2 } else { 1 };
    }
    w.tick((n + 1) as u64 + f.active_lit_count() as u64);
    let incidence = |v| &occ[occ.partition_point(|p| p.0 < v)..occ.partition_point(|p| p.0 <= v)];
    let mut local_transposition_ok = |u: usize, v: usize, w: &mut Work| -> bool {
        let (a, b) = (incidence(u), incidence(v));
        if unit_mask[u] != unit_mask[v] || a.len() != b.len() {
            w.tick(1);
            return false;
        }
        touched.clear();
        touched.reserve(a.len() + b.len());
        touched.extend(a.iter().chain(b).map(|p| p.1));
        touched.sort_unstable();
        touched.dedup();
        let len = touched
            .iter()
            .map(|&id| f.indexed_clause(id).len())
            .sum::<usize>();
        local.reset(touched.len(), len);
        local_image.reset(touched.len(), len);
        for &id in touched.iter() {
            let row = f.indexed_clause(id);
            local.push(row.iter().copied(), w);
            local_image.push(
                row.iter().map(|&l| match lit_var(l) {
                    x if x == u => lit_pos(v) | (l & 1),
                    x if x == v => lit_pos(u) | (l & 1),
                    _ => l,
                }),
                w,
            );
        }
        w.tick((touched.len() + len) as u64);
        local.order(w);
        local_image.order(w);
        local.same(local_image, w)
    };
    // Pass 1: direct 2-variable transpositions (u:v), pre-filtered locally in O(deg).
    let mut direct_probes = 0usize;
    let direct_cap = limit;
    for &(lo, hi) in groups.iter() {
        let g = &vars[lo..hi];
        for i in 0..g.len().min(6) {
            for j in (i + 1)..g.len().min(6) {
                if checks >= limit || direct_probes >= direct_cap {
                    break;
                }
                direct_probes += 1;
                if local_transposition_ok(g[i], g[j], w) {
                    cycs.clear();
                    cycs.push(swap_cycle(g[i], g[j]));
                    if let Some(()) = test_cycles(cycs, &mut checks, w) {
                        return Ok(());
                    }
                }
            }
        }
    }

    // Pass 2a: strided and contiguous k-cycles (3 <= k <= 8), e.g. 3-color cycles (Schur/VdW/Grötzsch)
    // and cyclic pigeon/hole shifts (PHP). Tried before 2-swaps because a k-cycle breaks a larger orbit.
    for &(lo, hi) in groups.iter().take(4) {
        let g = &vars[lo..hi];
        if checks >= limit || g.len() < 3 {
            break;
        }
        let u0 = g[0];
        let d = g[1] - u0;
        let mut base = [0; 8];
        base[0] = u0;
        let mut k = 1;
        let mut next_v = u0 + d;
        while k < 8 && next_v <= n && active[next_v] && sigs[next_v] == sigs[u0] {
            base[k] = next_v;
            k += 1;
            next_v = next_v.saturating_add(d);
        }
        let base_cyc = &base[..k];
        if k < 3 {
            continue;
        }
        // Contiguous block k-cycle (stride 1 when d >= 2), e.g. PHP cyclic shift across H holes.
        if d >= 2 {
            cycs.clear();
            used.fill(false);
            for off in 0..d {
                let mut c = [0; 8];
                let mut ok = true;
                for (i, &base) in base_cyc.iter().enumerate() {
                    let v = base + off;
                    if v > n || !active[v] || sigs[v] != sigs[base_cyc[0] + off] || used[v] {
                        ok = false;
                        break;
                    }
                    c[i] = v;
                }
                if !ok {
                    break;
                }
                for &v in &c[..k] {
                    used[v] = true;
                }
                cycs.push(c);
            }
            w.tick((cycs.len() * k) as u64 + 1);
            if !cycs.is_empty() {
                if let Some(()) = test_cycles(cycs, &mut checks, w) {
                    return Ok(());
                }
            }
        }
        // Strided block k-cycle (stride s > 1), e.g. 3-color cycle 1:2:3 4:5:6 ... across all vertices/ints.
        let span = (k - 1) * d;
        let mut strides = [0; 3];
        let mut count = 0;
        for x in (u0 + 1)..=n.saturating_sub(span) {
            if base_cyc.contains(&x) || !active[x] {
                continue;
            }
            if (1..k).all(|j| active[x + j * d] && sigs[x + j * d] == sigs[x]) {
                let s = x - u0;
                if s > 1 && !strides.contains(&s) {
                    strides[count] = s;
                    count += 1;
                    if count >= 2 {
                        break;
                    }
                }
            }
        }
        for &s in &strides[..count] {
            if checks >= limit {
                break;
            }
            cycs.clear();
            used.fill(false);
            let mut a = u0;
            let mut steps = 0u64;
            while a + span <= n {
                if active[a]
                    && (0..k).all(|j| {
                        let v = a + j * d;
                        active[v] && sigs[v] == sigs[a] && !used[v]
                    })
                {
                    let mut c = [0; 8];
                    for j in 0..k {
                        c[j] = a + j * d;
                    }
                    for &v in &c[..k] {
                        used[v] = true;
                    }
                    cycs.push(c);
                }
                steps += k as u64;
                a += s;
            }
            w.tick(steps);
            if cycs.len() >= 2 {
                if let Some(()) = test_cycles(cycs, &mut checks, w) {
                    return Ok(());
                }
            }
        }
    }

    // Pass 2b: uniform-stride block involutions (e.g. PHP pigeon/hole swaps, graph-coloring color swaps).
    seed_pairs.clear();
    seed_pairs.reserve(n);
    for &(lo, hi) in groups.iter() {
        let g = &vars[lo..hi];
        for j in 1..g.len().min(4) {
            seed_pairs.push((g[0], g[j]));
        }
    }
    for &(u, v) in seed_pairs.iter() {
        if checks >= limit {
            break;
        }
        let d = v - u;
        // Contiguous block swap (stride 1), e.g. pigeon p <-> p+1 across H holes.
        if d >= 2 {
            cycs.clear();
            used.fill(false);
            for k in 0..d {
                let (a, b) = (u + k, v + k);
                if b > n || !active[a] || !active[b] || sigs[a] != sigs[b] || used[a] || used[b] {
                    break;
                }
                used[a] = true;
                used[b] = true;
                cycs.push(swap_cycle(a, b));
            }
            w.tick(cycs.len() as u64 + 1);
            if cycs.len() >= 2 {
                if let Some(()) = test_cycles(cycs, &mut checks, w) {
                    return Ok(());
                }
            }
        }
        // Strided block swap (stride s > 1), e.g. color 0 <-> 1 across all vertices (s=3) or hole swaps (s=H).
        let mut strides = [0; 3];
        let mut count = 0;
        for x in (u + 1)..=n.saturating_sub(d) {
            if x != v && active[x] && active[x + d] && sigs[x] == sigs[x + d] {
                let s = x - u;
                if s > 1 && !strides.contains(&s) {
                    strides[count] = s;
                    count += 1;
                    if count >= 3 {
                        break;
                    }
                }
            }
        }
        for &s in &strides[..count] {
            if checks >= limit {
                break;
            }
            cycs.clear();
            used.fill(false);
            let mut a = u;
            let mut steps = 0u64;
            while a + d <= n {
                let b = a + d;
                if active[a] && active[b] && sigs[a] == sigs[b] && !used[a] && !used[b] {
                    used[a] = true;
                    used[b] = true;
                    cycs.push(swap_cycle(a, b));
                }
                steps += 1;
                a += s;
            }
            w.tick(steps);
            if cycs.len() >= 2 {
                if let Some(()) = test_cycles(cycs, &mut checks, w) {
                    return Ok(());
                }
            }
        }
    }

    // Pass 3a: intra-block mirror / reflection involutions (e.g. N-Queens horizontal reflection).
    for &(u, v) in seed_pairs.iter() {
        if checks >= limit {
            break;
        }
        let span = v - u + 1;
        if span >= 4 && span <= n {
            let mut row_ok = true;
            for k in 0..(span / 2) {
                let (a, b) = (u + k, v - k);
                if !active[a] || !active[b] || sigs[a] != sigs[b] {
                    row_ok = false;
                    break;
                }
            }
            if row_ok {
                cycs.clear();
                used.fill(false);
                let mut base = u;
                let mut steps = 0u64;
                while base + span - 1 <= n {
                    let offset = cycs.len();
                    let mut ok = true;
                    for k in 0..(span / 2) {
                        let (a, b) = (base + k, base + span - 1 - k);
                        if !active[a] || !active[b] || sigs[a] != sigs[b] || used[a] || used[b] {
                            ok = false;
                            break;
                        }
                        cycs.push(swap_cycle(a, b));
                    }
                    if !ok {
                        cycs.truncate(offset);
                        break;
                    }
                    for pair in &cycs[offset..] {
                        used[pair[0]] = true;
                        used[pair[1]] = true;
                    }
                    base += span;
                    steps += span as u64;
                }
                w.tick(steps);
                if cycs.len() >= 2 {
                    if let Some(()) = test_cycles(cycs, &mut checks, w) {
                        return Ok(());
                    }
                }
            }
        }
    }

    // Pass 3b: block-reversal mirrors (e.g. palindromic reversal i <-> N+1-i in Van der Waerden).
    if let Some(&(lo, hi)) = groups.first() {
        let first_g = &vars[lo..hi];
        let u = first_g[0];
        for &v in first_g.iter().rev().take(4) {
            if checks >= limit || v <= u {
                break;
            }
            let bw = n.saturating_sub(v) + u;
            if (1..=16).contains(&bw) && (v - u) % bw == 0 {
                let num_blocks = (v - u) / bw + 1;
                if num_blocks >= 2 {
                    cycs.clear();
                    used.fill(false);
                    for blk in 0..(num_blocks / 2) {
                        let lo = u + blk * bw;
                        let hi = v - blk * bw;
                        for c in 0..bw {
                            let (a, b) = (lo + c, hi + c);
                            if a <= n
                                && b <= n
                                && a != b
                                && active[a]
                                && active[b]
                                && sigs[a] == sigs[b]
                                && !used[a]
                                && !used[b]
                            {
                                used[a] = true;
                                used[b] = true;
                                cycs.push(swap_cycle(a, b));
                            }
                        }
                    }
                    w.tick(((num_blocks / 2) * bw) as u64);
                    if cycs.len() >= 2 {
                        if let Some(()) = test_cycles(cycs, &mut checks, w) {
                            return Ok(());
                        }
                    }
                }
            }
        }
    }

    Err(StepError::Target(
        "no_symmetry",
        format!("No verified symmetry found within limit={limit}"),
    ))
}

pub(super) fn discover_pair(
    f: &impl crate::reversible::BoardView,
    limit: usize,
    w: &mut Work,
) -> Option<(usize, usize)> {
    discover_pair_in(f, limit, w, &mut SymScratch::default())
}
pub(super) fn discover_pair_in(
    f: &impl crate::reversible::BoardView,
    limit: usize,
    w: &mut Work,
    s: &mut SymScratch,
) -> Option<(usize, usize)> {
    discover_symmetry(f, false, None, limit, w, s).ok()?;
    s.pairs.first().map(|&(a, b)| (lit_var(a), lit_var(b)))
}
pub(super) struct VerifiedSymmetry<'a> {
    pub pairs: &'a [(Lit, Lit)],
    pub original: &'a Rows,
    pub compact: bool,
}
pub(super) fn verified_pairs<'a>(
    f: &impl crate::reversible::BoardView,
    args: &str,
    w: &mut Work,
    s: &'a mut SymScratch,
) -> Result<VerifiedSymmetry<'a>, StepError> {
    let mut cycles = args.split_whitespace().peekable();
    let mut prefix_len: Option<usize> = None;
    let mut compact = false;
    let mut mode_seen = false;
    let mut blocks: Option<(usize, usize)> = None;
    let mut skip_blocks: Option<usize> = None;
    let mut limit_opt: Option<usize> = None;
    while let Some(&tok) = cycles.peek() {
        if let Some(n) = tok.strip_prefix("prefix=") {
            if prefix_len.is_some() {
                return Err("Duplicate prefix= option in sym-break".into());
            }
            let k = n
                .parse::<usize>()
                .ok()
                .filter(|&k| k > 0)
                .ok_or("Expected positive prefix length")?;
            prefix_len = Some(k);
            cycles.next();
        } else if let Some(m) = tok.strip_prefix("mode=") {
            if mode_seen {
                return Err("Duplicate mode= option in sym-break".into());
            }
            mode_seen = true;
            match m {
                "compact" => compact = true,
                "auto" => {}
                _ => return Err("Expected sym-break mode=compact or mode=auto".into()),
            }
            cycles.next();
        } else if let Some(spec) = tok.strip_prefix("blocks=") {
            if blocks.is_some() {
                return Err("Duplicate blocks= option in sym-break".into());
            }
            let (cnt_s, stride_s) = spec
                .split_once('x')
                .ok_or("Expected blocks=COUNTxSTRIDE (e.g. blocks=45x4)")?;
            let cnt = cnt_s
                .parse::<usize>()
                .ok()
                .filter(|&k| k > 0)
                .ok_or("Expected positive block count in blocks=COUNTxSTRIDE")?;
            let stride = stride_s
                .parse::<usize>()
                .ok()
                .filter(|&k| k > 0)
                .ok_or("Expected positive stride in blocks=COUNTxSTRIDE")?;
            blocks = Some((cnt, stride));
            cycles.next();
        } else if let Some(s) = tok.strip_prefix("skip=") {
            if skip_blocks.is_some() {
                return Err("Duplicate skip= option in sym-break".into());
            }
            let k = s
                .parse::<usize>()
                .map_err(|_| "Expected non-negative integer in skip=K")?;
            skip_blocks = Some(k);
            cycles.next();
        } else if let Some(s) = tok.strip_prefix("limit=") {
            if limit_opt.is_some() {
                return Err("Duplicate limit= option in sym-break".into());
            }
            let k = s
                .parse::<usize>()
                .ok()
                .filter(|&k| (1..=256).contains(&k))
                .ok_or("Expected sym-break limit=1..256")?;
            limit_opt = Some(k);
            cycles.next();
        } else {
            break;
        }
    }
    w.tick(1);
    if skip_blocks.is_some() && blocks.is_none() {
        return Err("sym-break skip= requires blocks=COUNTxSTRIDE".into());
    }
    let auto = ["auto"];
    let explicit: Vec<&str>;
    let templates: &[&str] = if cycles.peek() == Some(&"auto") && cycles.clone().count() == 1 {
        &auto
    } else {
        explicit = cycles.collect();
        &explicit
    };
    if templates.is_empty() {
        return Err("Expected sym-break A:B [C:D ...] or sym-break auto".into());
    }
    if templates.len() == 1 && templates[0] == "auto" {
        if blocks.is_some() || skip_blocks.is_some() {
            return Err("sym-break auto cannot be combined with blocks= or skip=".into());
        }
        if compact && prefix_len.is_some_and(|k| k > 8) {
            return Err("sym-break mode=compact supports at most 8 comparisons".into());
        }
        discover_symmetry(f, compact, prefix_len, limit_opt.unwrap_or(32), w, s)?
    } else {
        if limit_opt.is_some() {
            return Err("sym-break limit= requires sym-break auto".into());
        }
        let mut perm = vec![0usize; f.num_vars() + 1];
        let mut active = vec![false; perm.len()];
        let mut pairs = Vec::new();
        let (cnt, stride) = blocks.unwrap_or((1, 1));
        let skip = skip_blocks.unwrap_or(0);
        if skip >= cnt {
            return Err("sym-break skip= must be less than block count".into());
        }
        // Each cycle needs at least two distinct variables. Bound the work
        // before expansion and stream offsets without a count-sized allocation.
        w.tick((perm.len() + templates.len()) as u64);
        if cnt > f.num_vars() / 2 / templates.len()
            || (cnt - 1)
                .checked_mul(stride)
                .is_none_or(|off| off >= f.num_vars())
        {
            return Err("sym-break block expansion exceeds formula capacity".into());
        }
        for b in (skip..cnt).chain(0..skip) {
            let off = b * stride;
            for &cycle in templates {
                let mut first = None;
                let mut prev = None;
                for part in cycle.split(':') {
                    let base = part
                        .parse::<usize>()
                        .ok()
                        .filter(|&v| v > 0)
                        .ok_or("sym-break expects positive in-range cycles such as 1:2 3:4")?;
                    let v = base
                        .checked_add(off)
                        .filter(|&v| v > 0 && v <= f.num_vars())
                        .ok_or("sym-break expects positive in-range cycles such as 1:2 3:4")?;
                    if perm[v] != 0 {
                        return Err("sym-break requires disjoint cycles".into());
                    }
                    perm[v] = v;
                    if let Some(u) = prev {
                        perm[u] = v;
                        pairs.push((lit_pos(u), lit_pos(v)));
                    }
                    first.get_or_insert(v);
                    prev = Some(v);
                }
                if prev == first {
                    return Err("sym-break cycles must move at least two variables".into());
                }
                perm[prev.unwrap()] = first.unwrap();
            }
        }
        w.tick(pairs.len() as u64 + 1);
        if pairs.is_empty() {
            return Err("Expected sym-break A:B [C:D ...]".into());
        }
        // Fail fast on out-of-range prefix or compact-mode cap before O(L log L) verification.
        if let Some(n) = prefix_len {
            if n > pairs.len() {
                return Err("Prefix exceeds nonredundant comparison count".into());
            }
            if compact && n > 8 {
                return Err("sym-break mode=compact supports at most 8 comparisons".into());
            }
        }
        let original = &mut s.original;
        let image = &mut s.image;
        for rows in [&mut *original, &mut *image] {
            rows.reset(f.active_clause_count(), f.active_lit_count());
        }
        let mut scanned = 0u64;
        for row in (0..f.indexed_count())
            .map(|id| f.indexed_clause(id))
            .chain(f.separate_units().iter().map(std::slice::from_ref))
        {
            scanned += 1 + row.len() as u64;

            original.push(row.iter().copied(), w);
            image.push(
                row.iter().map(|&l| {
                    let v = lit_var(l);
                    active[v] = true;
                    if perm[v] == 0 {
                        l
                    } else {
                        lit_pos(perm[v]) | (l & 1)
                    }
                }),
                w,
            );
        }
        w.tick(scanned + perm.len() as u64);
        if perm.iter().zip(active).any(|(&v, seen)| v != 0 && !seen) {
            return Err(StepError::Target(
                "inactive",
                "sym-break requires active variables".into(),
            ));
        }
        original.order(w);
        image.order(w);
        if !original.same(image, w) {
            return Err(StepError::Target(
                "permutation",
                format!(
                    "sym-break permutation does not preserve the formula (verification work {})",
                    w.to_json_object()
                ),
            ));
        }
        s.pairs = pairs;
    };
    let pairs = &mut s.pairs;
    let original = &s.original;
    // Truncate only AFTER checking the full permutation. Comparing just a
    // prefix still admits a maximum of every orbit.
    if let Some(n) = prefix_len {
        pairs.truncate(n);
    } else if compact && pairs.len() > 8 {
        pairs.truncate(8);
    }
    Ok(VerifiedSymmetry {
        pairs,
        original,
        compact,
    })
}

fn apply_inner(f: &Formula, args: &str, w: &mut Work) -> Result<SeqStepOutcome, StepError> {
    let mut scratch = SymScratch::default();
    let VerifiedSymmetry {
        pairs,
        original,
        compact,
    } = verified_pairs(f, args, w, &mut scratch)?;
    // The last coordinate of each cycle is redundant if the others agree.
    // With equal prefixes, require x >= y. Force the next prefix flag when
    // both are false or both true. A strict win can set all later flags false.
    let count = pairs.len();
    if count - 1 > (i32::MAX as usize).saturating_sub(f.num_vars)
        || count > (u32::MAX as usize - f.lit_slab.len()) / 9
    {
        return Err("sym-break exceeds formula capacity".into());
    }
    // For mutually exclusive coordinates the first true literal must be
    // on the left. Bound the quadratic direct encoding to short prefixes.
    if count <= 8
        && pairs
            .iter()
            .all(|&(x, y)| has_binary_exclusion(original, x, y, w))
    {
        let mut out = f.clone();
        w.tick((pairs.len() + f.unit_lits.len()) as u64);
        for (i, &(_, y)) in pairs.iter().enumerate() {
            if i == 0 {
                for &u in &f.unit_lits {
                    if u == y {
                        *w += transform_work(f, Some(&out));
                        return Ok(SeqStepOutcome::Terminal("UNSAT", *w, "sym-break".into()));
                    }
                }
                out.unit_lits.push(lit_neg(y));
            } else {
                out.lit_slab.extend(pairs[..i].iter().map(|&(x, _)| x));
                out.lit_slab.push(lit_neg(y));
                out.clause_offs.push(out.lit_slab.len() as u32);
            }
        }
        *w += transform_work(f, Some(&out));
        return Ok(SeqStepOutcome::Next(out, *w, "sym-break".into()));
    }
    if compact {
        return Err(StepError::Target(
            "missing_exclusion",
            "sym-break mode=compact requires binary exclusions for every compared pair".into(),
        ));
    }
    let mut out = f.clone();
    let mut prefix = None;
    for (i, (x, y)) in pairs.iter().copied().enumerate() {
        let mut append = |a, b| {
            if let Some(g) = prefix {
                out.lit_slab.push(lit_neg(g));
            }
            out.lit_slab.extend([a, b]);
            out.clause_offs.push(out.lit_slab.len() as u32);
        };
        append(x, lit_neg(y));
        if i + 1 < count {
            out.num_vars += 1;
            let next = lit_pos(out.num_vars);
            append(x, next);
            append(lit_neg(y), next);
            prefix = Some(next);
        }
    }
    w.tick(count as u64);
    *w += transform_work(f, Some(&out));
    Ok(SeqStepOutcome::Next(out, *w, "sym-break".into()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn permutation_lex_constraint_projects_exactly() {
        let f = Formula::parse_dimacs("p cnf 5 2\n1 2 3 4 5 0\n-1 -2 -3 -4 -5 0\n").unwrap();
        for (cycles, order, image) in [
            ("1:2", vec![1, 2], vec![2, 1]),
            ("2:4 3:1", vec![2, 4, 3, 1], vec![4, 2, 1, 3]),
            ("4:3:5 1:2", vec![4, 3, 5, 1, 2], vec![3, 5, 4, 2, 1]),
            ("1:2:3:4:5", vec![1, 2, 3, 4, 5], vec![2, 3, 4, 5, 1]),
        ] {
            let SeqStepOutcome::Next(g, w, _) = apply(&f, cycles).unwrap() else {
                panic!()
            };
            assert!(w.ticks > (f.input_lits() + g.input_lits()) as u64);
            for mask in 0usize..32 {
                let bits = |i: usize| ((mask >> (i - 1)) & 1) as u8;
                let mut model = vec![0; g.num_vars + 1];
                for i in 1..=5 {
                    model[i] = bits(i);
                }
                let expected = f.verify_model(&model)
                    && order
                        .iter()
                        .copied()
                        .map(bits)
                        .ge(image.iter().copied().map(bits));
                let found = (0usize..1 << (g.num_vars - 5)).any(|aux| {
                    for i in 6..=g.num_vars {
                        model[i] = ((aux >> (i - 6)) & 1) as u8;
                    }
                    g.verify_model(&model)
                });
                assert_eq!(expected, found, "{cycles}, mask {mask}");
            }
        }
    }
    #[test]
    fn compact_prefix_requires_full_symmetry_and_explicit_exclusions() {
        let f = Formula::parse_dimacs("p cnf 6 3\n-1 -2 0\n-4 -3 0\n-5 -6 0\n").unwrap();
        for k in 1..=3 {
            let SeqStepOutcome::Next(g, _, _) =
                apply(&f, &format!("prefix={k} 1:2 3:4 5:6")).unwrap()
            else {
                panic!()
            };
            assert_eq!(g.num_vars, 6);
            for bits in 0..64 {
                let m: Vec<u8> = (0..=6).map(|i| ((bits << 1 >> i) & 1) as u8).collect();
                let lhs = (0..k).map(|i| m[i * 2 + 1]);
                let rhs = (0..k).map(|i| m[i * 2 + 2]);
                assert_eq!(g.verify_model(&m), f.verify_model(&m) && lhs.ge(rhs));
            }
        }
        assert!(apply(&f, "prefix=1 1:2 3:5").is_err());
        assert!(apply(&f, "prefix=0 1:2").is_err());
        assert!(apply(&f, "prefix=2 1:2").is_err());
    }

    #[test]
    fn verification_checks_signs_units_duplicates_and_bounds() {
        for cnf in [
            "p cnf 2 1\n1 -2 0\n",
            "p cnf 2 2\n1 2 0\n1 0\n",
            "p cnf 3 3\n1 3 0\n2 3 0\n1 3 0\n",
        ] {
            assert!(apply(&Formula::parse_dimacs(cnf).unwrap(), "1:2").is_err());
        }
        let f = Formula::parse_dimacs("p cnf 4 2\n1 3 0\n3 2 0\n").unwrap();
        assert!(apply(&f, "1:2").is_ok());
        for bad in ["", "1", "0:1", "1:1", "1:2 2:3", "1:4", "1:5", "1:-2", "1:"] {
            assert!(apply(&f, bad).is_err(), "{bad}");
        }
    }
}

#[cfg(test)]
mod scratch_tests {
    use super::*;
    #[test]
    fn reused_scratch_preserves_order_and_work() {
        let mut scratch = SymScratch::default();
        for text in [
            "p cnf 3 2\n1 2 3 0\n-1 -2 0",
            "p cnf 2 1\n1 2 0",
            "p cnf 2 1\n1 -2 0",
            "p cnf 3 2\n1 2 3 0\n-1 -2 0",
        ] {
            let f = Formula::parse_dimacs(text).unwrap();
            let (mut a, mut b) = (Work::default(), Work::default());
            let fresh = discover_pair(&f, 32, &mut a);
            let reused = discover_pair_in(&f, 32, &mut b, &mut scratch);
            assert_eq!((fresh, a.ticks), (reused, b.ticks));
            if !text.contains("1 -2 0") || f.num_vars == 3 {
                assert_eq!(fresh, Some((1, 2)))
            }
        }
    }
}

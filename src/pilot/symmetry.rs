//! Verified variable permutations. A lexicographic maximum in each orbit
//! satisfies the new clauses. Projection simply drops fresh prefix flags.
use super::*;
use std::cmp::Ordering;

// Explicit heap operations keep comparison and movement charges independent
// of the standard library's sorting algorithm and the host pointer size.
fn sort<T>(a: &mut [T], bytes: u64, cmp: fn(&T, &T, &mut Work) -> Ordering, w: &mut Work) {
    let swap = |a: &mut [T], i, j, w: &mut Work| {
        a.swap(i, j);
        w.bytes_copied += 2 * bytes;
        if bytes == 4 {
            w.literal_reads += 2;
            w.literal_writes += 2;
        }
    };
    let sift = |a: &mut [T], mut root: usize, end: usize, w: &mut Work| {
        while 2 * root + 1 < end {
            let mut child = 2 * root + 1;
            w.word_ops += 4;
            if child + 1 < end && cmp(&a[child], &a[child + 1], w).is_lt() {
                child += 1;
            }
            if !cmp(&a[root], &a[child], w).is_lt() {
                break;
            }
            swap(a, root, child, w);
            root = child;
        }
    };
    for root in (0..a.len() / 2).rev() {
        sift(a, root, a.len(), w);
    }
    for end in (1..a.len()).rev() {
        swap(a, 0, end, w);
        sift(a, 0, end, w);
    }
    w.word_ops += 2 * a.len() as u64;
}
fn literal(a: &Lit, b: &Lit, w: &mut Work) -> Ordering {
    w.literal_reads += 2;
    w.word_ops += 1;
    a.cmp(b)
}
fn clause(a: &[Lit], b: &[Lit], w: &mut Work) -> Ordering {
    w.word_ops += 1;
    let len = a.len().cmp(&b.len());
    if len != Ordering::Equal {
        return len;
    }
    for (x, y) in a.iter().zip(b) {
        let ord = literal(x, y, w);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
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

fn build_original_and_sigs(
    f: &Formula,
    w: &mut Work,
) -> (Vec<Vec<Lit>>, Vec<bool>, Vec<VarSig>) {
    let n = f.num_vars;
    let mut active = vec![false; n + 1];
    let mut pos_cnt = vec![0u32; n + 1];
    let mut neg_cnt = vec![0u32; n + 1];
    let mut pos_len2 = vec![0u32; n + 1];
    let mut neg_len2 = vec![0u32; n + 1];
    let mut pos_len3 = vec![0u32; n + 1];
    let mut neg_len3 = vec![0u32; n + 1];
    let mut pos_sum = vec![0u64; n + 1];
    let mut neg_sum = vec![0u64; n + 1];
    let mut bin_pos = vec![0u64; n + 1];
    let mut bin_neg = vec![0u64; n + 1];
    w.bytes_copied += 57 * (n + 1) as u64;

    let mut original = Vec::with_capacity(f.num_clauses() + f.unit_lits.len());
    for row in (0..f.num_clauses())
        .map(|id| f.clause(id))
        .chain(f.unit_lits.iter().map(std::slice::from_ref))
    {
        w.clause_visits += 1;
        let mut a = row.to_vec();
        let len = row.len();
        for &l in row {
            let v = lit_var(l);
            active[v] = true;
            if lit_is_neg(l) {
                neg_cnt[v] += 1;
                neg_sum[v] += len as u64;
                if len == 2 {
                    neg_len2[v] += 1;
                } else if len == 3 {
                    neg_len3[v] += 1;
                }
            } else {
                pos_cnt[v] += 1;
                pos_sum[v] += len as u64;
                if len == 2 {
                    pos_len2[v] += 1;
                } else if len == 3 {
                    pos_len3[v] += 1;
                }
            }
        }
        w.literal_reads += len as u64;
        w.literal_writes += len as u64;
        w.word_ops += 5 * len as u64;
        w.bytes_copied += 4 * len as u64 + 24;
        sort(&mut a, 4, literal, w);
        original.push(a);
    }
    // Second quick pass over binary clauses to fold partner degrees into each signature.
    for id in 0..f.num_clauses() {
        let row = f.clause(id);
        if let &[a, b] = row {
            w.clause_visits += 1;
            w.literal_reads += 2;
            w.word_ops += 6;
            let (va, vb) = (lit_var(a), lit_var(b));
            let da = (pos_cnt[va] + neg_cnt[va]) as u64;
            let db = (pos_cnt[vb] + neg_cnt[vb]) as u64;
            if lit_is_neg(a) {
                bin_neg[va] += db;
            } else {
                bin_pos[va] += db;
            }
            if lit_is_neg(b) {
                bin_neg[vb] += da;
            } else {
                bin_pos[vb] += da;
            }
        }
    }
    sort(&mut original, 24, |a, b, w| clause(a, b, w), w);
    let mut sigs = vec![(0, 0, 0, 0, 0, 0, 0, 0, 0, 0); n + 1];
    for v in 1..=n {
        w.word_ops += 2;
        sigs[v] = (
            pos_cnt[v],
            neg_cnt[v],
            pos_len2[v],
            neg_len2[v],
            pos_len3[v],
            neg_len3[v],
            pos_sum[v],
            neg_sum[v],
            bin_pos[v],
            bin_neg[v],
        );
    }
    (original, active, sigs)
}

fn has_binary_exclusion(original: &[Vec<Lit>], x: Lit, y: Lit, w: &mut Work) -> bool {
    let exclusion = [lit_neg(x.min(y)), lit_neg(x.max(y))];
    w.literal_reads += 2;
    w.literal_writes += 2;
    w.bytes_copied += 8;
    w.word_ops += 3;
    let (mut lo, mut hi) = (0, original.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        w.word_ops += 4;
        w.clause_visits += 1;
        match clause(&original[mid], &exclusion, w) {
            Ordering::Less => lo = mid + 1,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return true,
        }
    }
    false
}

fn verify_cycles(
    f: &Formula,
    original: &[Vec<Lit>],
    cycles: &[Vec<usize>],
    w: &mut Work,
) -> bool {
    let mut perm = vec![0usize; f.num_vars + 1];
    w.bytes_copied += 8 * perm.len() as u64;
    for cyc in cycles {
        if cyc.len() < 2 {
            return false;
        }
        for i in 0..cyc.len() {
            let u = cyc[i];
            let v = cyc[(i + 1) % cyc.len()];
            if u == 0 || v == 0 || u == v || u > f.num_vars || v > f.num_vars || perm[u] != 0 {
                return false;
            }
            perm[u] = v;
            w.word_ops += 4;
        }
    }
    let mut image = Vec::with_capacity(original.len());
    for row in (0..f.num_clauses())
        .map(|id| f.clause(id))
        .chain(f.unit_lits.iter().map(std::slice::from_ref))
    {
        w.clause_visits += 1;
        let mut b = Vec::with_capacity(row.len());
        for &l in row {
            let v = lit_var(l);
            b.push(if perm[v] == 0 {
                l
            } else {
                lit_pos(perm[v]) | (l & 1)
            });
        }
        let n = row.len() as u64;
        w.literal_reads += n;
        w.literal_writes += n;
        w.word_ops += 3 * n;
        w.bytes_copied += 4 * n + 24;
        sort(&mut b, 4, literal, w);
        image.push(b);
    }
    sort(&mut image, 24, |a, b, w| clause(a, b, w), w);
    for (a, b) in original.iter().zip(&image) {
        w.clause_visits += 2;
        if !clause(a, b, w).is_eq() {
            return false;
        }
    }
    true
}

fn discover_symmetry(
    f: &Formula,
    compact: bool,
    prefix_len: Option<usize>,
    limit: usize,
    w: &mut Work,
) -> Result<(Vec<(Lit, Lit)>, Vec<Vec<Lit>>), StepError> {
    let (original, active, sigs) = build_original_and_sigs(f, w);
    let mut buckets: BTreeMap<VarSig, Vec<usize>> = BTreeMap::new();
    for v in 1..=f.num_vars {
        if active[v] {
            buckets.entry(sigs[v]).or_default().push(v);
            w.word_ops += 2;
        }
    }
    let mut groups: Vec<Vec<usize>> = buckets.into_values().filter(|g| g.len() >= 2).collect();
    groups.sort_unstable_by_key(|g| g[0]);
    if groups.is_empty() {
        return Err(StepError::Target(
            "no_symmetry",
            format!("No verified symmetry found within limit={limit}"),
        ));
    }

    let mut tried: BTreeSet<Vec<Vec<usize>>> = BTreeSet::new();
    let mut checks = 0usize;
    let mut test_cycles =
        |raw_cycles: Vec<Vec<usize>>, checks: &mut usize, w: &mut Work| -> Option<Vec<(Lit, Lit)>> {
            if raw_cycles.is_empty() || *checks >= limit {
                return None;
            }
            let mut norm: Vec<Vec<usize>> = raw_cycles
                .into_iter()
                .filter(|c| c.len() >= 2)
                .map(|mut c| {
                    if c.len() == 2 && c[0] > c[1] {
                        c.swap(0, 1);
                    }
                    c
                })
                .collect();
            norm.sort_unstable();
            if norm.is_empty() || !tried.insert(norm.clone()) {
                return None;
            }
            let pairs: Vec<(Lit, Lit)> = norm
                .iter()
                .flat_map(|c| c.windows(2).map(|p| (lit_pos(p[0]), lit_pos(p[1]))))
                .collect();
            if let Some(k) = prefix_len {
                if k > pairs.len() || (compact && k > 8) {
                    return None;
                }
            }
            if compact {
                let check_n = prefix_len.unwrap_or_else(|| pairs.len().min(8));
                if !pairs[..check_n]
                    .iter()
                    .all(|&(x, y)| has_binary_exclusion(&original, x, y, w))
                {
                    return None;
                }
            }
            *checks += 1;
            if verify_cycles(f, &original, &norm, w) {
                Some(pairs)
            } else {
                None
            }
        };

    // Build compact per-variable incidence lists so direct 2-variable transpositions
    // can be checked in O(deg(u) log deg(u)) without starving Pass 2/3 block checks.
    let n = f.num_vars;
    let mut occ: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    let mut unit_mask = vec![0u8; n + 1];
    w.bytes_copied += (24 + 1) * (n + 1) as u64;
    for id in 0..f.num_clauses() {
        let row = f.clause(id);
        for &l in row {
            occ[lit_var(l)].push(id);
            w.word_ops += 1;
        }
    }
    for &u in &f.unit_lits {
        unit_mask[lit_var(u)] |= if lit_is_neg(u) { 2 } else { 1 };
        w.word_ops += 1;
    }

    let local_transposition_ok = |u: usize, v: usize, w: &mut Work| -> bool {
        if unit_mask[u] != unit_mask[v] || occ[u].len() != occ[v].len() {
            w.word_ops += 2;
            return false;
        }
        let mut orig_local: Vec<Vec<Lit>> = Vec::with_capacity(occ[u].len() + occ[v].len());
        let mut img_local: Vec<Vec<Lit>> = Vec::with_capacity(occ[u].len() + occ[v].len());
        let mut touched = occ[u].clone();
        touched.extend_from_slice(&occ[v]);
        touched.sort_unstable();
        touched.dedup();
        w.word_ops += touched.len() as u64 * 2;
        for id in touched {
            let row = f.clause(id);
            w.clause_visits += 1;
            let mut a = row.to_vec();
            let mut b = Vec::with_capacity(row.len());
            for &l in row {
                let lv = lit_var(l);
                b.push(if lv == u {
                    lit_pos(v) | (l & 1)
                } else if lv == v {
                    lit_pos(u) | (l & 1)
                } else {
                    l
                });
            }
            w.literal_reads += row.len() as u64;
            w.literal_writes += 2 * row.len() as u64;
            sort(&mut a, 4, literal, w);
            sort(&mut b, 4, literal, w);
            orig_local.push(a);
            img_local.push(b);
        }
        sort(&mut orig_local, 24, |a, b, w| clause(a, b, w), w);
        sort(&mut img_local, 24, |a, b, w| clause(a, b, w), w);
        for (a, b) in orig_local.iter().zip(&img_local) {
            if !clause(a, b, w).is_eq() {
                return false;
            }
        }
        true
    };

    // Pass 1: direct 2-variable transpositions (u:v), pre-filtered locally in O(deg).
    let mut direct_probes = 0usize;
    let direct_cap = limit;
    for g in &groups {
        for i in 0..g.len().min(6) {
            for j in (i + 1)..g.len().min(6) {
                if checks >= limit || direct_probes >= direct_cap {
                    break;
                }
                direct_probes += 1;
                if local_transposition_ok(g[i], g[j], w) {
                    if let Some(found) = test_cycles(vec![vec![g[i], g[j]]], &mut checks, w) {
                        return Ok((found, original));
                    }
                }
            }
        }
    }

    // Pass 2a: strided and contiguous k-cycles (3 <= k <= 8), e.g. 3-color cycles (Schur/VdW/Grötzsch)
    // and cyclic pigeon/hole shifts (PHP). Tried before 2-swaps because a k-cycle breaks a larger orbit.
    for g in groups.iter().take(4) {
        if checks >= limit || g.len() < 3 {
            break;
        }
        let u0 = g[0];
        let d = g[1] - u0;
        let mut base_cyc = vec![u0];
        let mut next_v = u0 + d;
        while base_cyc.len() < 8 && next_v <= n && active[next_v] && sigs[next_v] == sigs[u0] {
            base_cyc.push(next_v);
            next_v = next_v.saturating_add(d);
        }
        let k = base_cyc.len();
        if k < 3 {
            continue;
        }
        // Contiguous block k-cycle (stride 1 when d >= 2), e.g. PHP cyclic shift across H holes.
        if d >= 2 {
            let mut cycs = Vec::new();
            let mut used = vec![false; n + 1];
            for off in 0..d {
                let mut c = Vec::with_capacity(k);
                let mut ok = true;
                for &base in &base_cyc {
                    let v = base + off;
                    if v > n || !active[v] || sigs[v] != sigs[base_cyc[0] + off] || used[v] {
                        ok = false;
                        break;
                    }
                    c.push(v);
                }
                if !ok {
                    break;
                }
                for &v in &c {
                    used[v] = true;
                }
                cycs.push(c);
                w.word_ops += k as u64;
            }
            if !cycs.is_empty() {
                if let Some(found) = test_cycles(cycs, &mut checks, w) {
                    return Ok((found, original));
                }
            }
        }
        // Strided block k-cycle (stride s > 1), e.g. 3-color cycle 1:2:3 4:5:6 ... across all vertices/ints.
        let span = (k - 1) * d;
        let mut strides = Vec::new();
        for x in (u0 + 1)..=n.saturating_sub(span) {
            if base_cyc.contains(&x) || !active[x] {
                continue;
            }
            if (1..k).all(|j| active[x + j * d] && sigs[x + j * d] == sigs[x]) {
                let s = x - u0;
                if s > 1 && !strides.contains(&s) {
                    strides.push(s);
                    if strides.len() >= 2 {
                        break;
                    }
                }
            }
        }
        for s in strides {
            if checks >= limit {
                break;
            }
            let mut cycs = Vec::new();
            let mut used = vec![false; n + 1];
            let mut a = u0;
            while a + span <= n {
                if active[a]
                    && (0..k).all(|j| {
                        let v = a + j * d;
                        active[v] && sigs[v] == sigs[a] && !used[v]
                    })
                {
                    let c: Vec<usize> = (0..k).map(|j| a + j * d).collect();
                    for &v in &c {
                        used[v] = true;
                    }
                    cycs.push(c);
                }
                w.word_ops += k as u64;
                a += s;
            }
            if cycs.len() >= 2 {
                if let Some(found) = test_cycles(cycs, &mut checks, w) {
                    return Ok((found, original));
                }
            }
        }
    }

    // Pass 2b: uniform-stride block involutions (e.g. PHP pigeon/hole swaps, graph-coloring color swaps).
    let mut seed_pairs = Vec::new();
    for g in &groups {
        for j in 1..g.len().min(4) {
            seed_pairs.push((g[0], g[j]));
        }
    }
    for &(u, v) in &seed_pairs {
        if checks >= limit {
            break;
        }
        let d = v - u;
        // Contiguous block swap (stride 1), e.g. pigeon p <-> p+1 across H holes.
        if d >= 2 {
            let mut cycs = Vec::new();
            let mut used = vec![false; n + 1];
            for k in 0..d {
                let (a, b) = (u + k, v + k);
                if b > n || !active[a] || !active[b] || sigs[a] != sigs[b] || used[a] || used[b] {
                    break;
                }
                used[a] = true;
                used[b] = true;
                cycs.push(vec![a, b]);
                w.word_ops += 3;
            }
            if cycs.len() >= 2 {
                if let Some(found) = test_cycles(cycs, &mut checks, w) {
                    return Ok((found, original));
                }
            }
        }
        // Strided block swap (stride s > 1), e.g. color 0 <-> 1 across all vertices (s=3) or hole swaps (s=H).
        let mut strides = Vec::new();
        for x in (u + 1)..=n.saturating_sub(d) {
            if x != v && active[x] && active[x + d] && sigs[x] == sigs[x + d] {
                let s = x - u;
                if s > 1 && !strides.contains(&s) {
                    strides.push(s);
                    if strides.len() >= 3 {
                        break;
                    }
                }
            }
        }
        for s in strides {
            if checks >= limit {
                break;
            }
            let mut cycs = Vec::new();
            let mut used = vec![false; n + 1];
            let mut a = u;
            while a + d <= n {
                let b = a + d;
                if active[a] && active[b] && sigs[a] == sigs[b] && !used[a] && !used[b] {
                    used[a] = true;
                    used[b] = true;
                    cycs.push(vec![a, b]);
                }
                w.word_ops += 3;
                a += s;
            }
            if cycs.len() >= 2 {
                if let Some(found) = test_cycles(cycs, &mut checks, w) {
                    return Ok((found, original));
                }
            }
        }
    }

    // Pass 3a: intra-block mirror / reflection involutions (e.g. N-Queens horizontal reflection).
    for &(u, v) in &seed_pairs {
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
                let mut cycs = Vec::new();
                let mut used = vec![false; n + 1];
                let mut base = u;
                while base + span - 1 <= n {
                    let mut block_pairs = Vec::new();
                    let mut ok = true;
                    for k in 0..(span / 2) {
                        let (a, b) = (base + k, base + span - 1 - k);
                        if !active[a] || !active[b] || sigs[a] != sigs[b] || used[a] || used[b] {
                            ok = false;
                            break;
                        }
                        block_pairs.push(vec![a, b]);
                    }
                    if !ok {
                        break;
                    }
                    for pair in block_pairs {
                        used[pair[0]] = true;
                        used[pair[1]] = true;
                        cycs.push(pair);
                    }
                    base += span;
                    w.word_ops += span as u64;
                }
                if cycs.len() >= 2 {
                    if let Some(found) = test_cycles(cycs, &mut checks, w) {
                        return Ok((found, original));
                    }
                }
            }
        }
    }

    // Pass 3b: block-reversal mirrors (e.g. palindromic reversal i <-> N+1-i in Van der Waerden).
    if let Some(first_g) = groups.first() {
        let u = first_g[0];
        for &v in first_g.iter().rev().take(4) {
            if checks >= limit || v <= u {
                break;
            }
            let bw = n.saturating_sub(v) + u;
            if (1..=16).contains(&bw) && (v - u) % bw == 0 {
                let num_blocks = (v - u) / bw + 1;
                if num_blocks >= 2 {
                    let mut cycs = Vec::new();
                    let mut used = vec![false; n + 1];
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
                                cycs.push(vec![a, b]);
                            }
                        }
                        w.word_ops += 2 * bw as u64;
                    }
                    if cycs.len() >= 2 {
                        if let Some(found) = test_cycles(cycs, &mut checks, w) {
                            return Ok((found, original));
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

pub(super) fn discover_pair(f: &Formula, limit: usize, w: &mut Work) -> Option<(usize, usize)> {
    discover_symmetry(f, false, None, limit, w)
        .ok()
        .and_then(|(pairs, _)| pairs.first().map(|&(a, b)| (lit_var(a), lit_var(b))))
}

fn apply_inner(f: &Formula, args: &str, w: &mut Work) -> Result<SeqStepOutcome, StepError> {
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
            w.word_ops += 2;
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
            w.word_ops += 2;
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
            w.word_ops += 4;
        } else if let Some(s) = tok.strip_prefix("skip=") {
            if skip_blocks.is_some() {
                return Err("Duplicate skip= option in sym-break".into());
            }
            let k = s
                .parse::<usize>()
                .map_err(|_| "Expected non-negative integer in skip=K")?;
            skip_blocks = Some(k);
            cycles.next();
            w.word_ops += 2;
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
            w.word_ops += 2;
        } else {
            break;
        }
    }
    if skip_blocks.is_some() && blocks.is_none() {
        return Err("sym-break skip= requires blocks=COUNTxSTRIDE".into());
    }
    let templates: Vec<&str> = cycles.collect();
    if templates.is_empty() {
        return Err("Expected sym-break A:B [C:D ...] or sym-break auto".into());
    }
    let (mut pairs, original) = if templates.len() == 1 && templates[0] == "auto" {
        if blocks.is_some() || skip_blocks.is_some() {
            return Err("sym-break auto cannot be combined with blocks= or skip=".into());
        }
        if compact && prefix_len.is_some_and(|k| k > 8) {
            return Err("sym-break mode=compact supports at most 8 comparisons".into());
        }
        discover_symmetry(f, compact, prefix_len, limit_opt.unwrap_or(32), w)?
    } else {
        if limit_opt.is_some() {
            return Err("sym-break limit= requires sym-break auto".into());
        }
        let mut perm = vec![0usize; f.num_vars + 1];
        let mut active = vec![false; perm.len()];
        w.bytes_copied += 9 * perm.len() as u64;
        let mut pairs = Vec::new();
        let (cnt, stride) = blocks.unwrap_or((1, 1));
        let skip = skip_blocks.unwrap_or(0);
        if skip >= cnt {
            return Err("sym-break skip= must be less than block count".into());
        }
        // Each cycle needs at least two distinct variables. Bound the work
        // before expansion and stream offsets without a count-sized allocation.
        w.word_ops += 4;
        w.bytes_copied += 16 * templates.len() as u64;
        if cnt > f.num_vars / 2 / templates.len()
            || (cnt - 1)
                .checked_mul(stride)
                .is_none_or(|off| off >= f.num_vars)
        {
            return Err("sym-break block expansion exceeds formula capacity".into());
        }
        for b in (skip..cnt).chain(0..skip) {
            let off = b * stride;
            w.word_ops += 2;
            for &cycle in &templates {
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
                        .filter(|&v| v > 0 && v <= f.num_vars)
                        .ok_or("sym-break expects positive in-range cycles such as 1:2 3:4")?;
                    w.word_ops += 5;
                    if perm[v] != 0 {
                        return Err("sym-break requires disjoint cycles".into());
                    }
                    perm[v] = v;
                    w.bytes_copied += 8;
                    if let Some(u) = prev {
                        perm[u] = v;
                        pairs.push((lit_pos(u), lit_pos(v)));
                        w.bytes_copied += 16;
                        w.literal_writes += 2;
                    }
                    first.get_or_insert(v);
                    prev = Some(v);
                }
                if prev == first {
                    return Err("sym-break cycles must move at least two variables".into());
                }
                perm[prev.unwrap()] = first.unwrap();
                w.bytes_copied += 8;
            }
        }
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
        let mut original = Vec::new();
        let mut image = Vec::new();
        for row in (0..f.num_clauses())
            .map(|id| f.clause(id))
            .chain(f.unit_lits.iter().map(std::slice::from_ref))
        {
            w.clause_visits += 1;
            let mut a = row.to_vec();
            let mut b = Vec::with_capacity(row.len());
            for &l in row {
                let v = lit_var(l);
                active[v] = true;
                b.push(if perm[v] == 0 {
                    l
                } else {
                    lit_pos(perm[v]) | (l & 1)
                });
            }
            let n = row.len() as u64;
            w.literal_reads += 2 * n;
            w.literal_writes += 2 * n;
            w.word_ops += 4 * n;
            w.bytes_copied += 9 * n + 48;
            sort(&mut a, 4, literal, w);
            sort(&mut b, 4, literal, w);
            original.push(a);
            image.push(b);
        }
        w.word_ops += 2 * perm.len() as u64;
        if perm.iter().zip(active).any(|(&v, seen)| v != 0 && !seen) {
            return Err(StepError::Target(
                "inactive",
                "sym-break requires active variables".into(),
            ));
        }
        for rows in [&mut original, &mut image] {
            sort(rows, 24, |a, b, w| clause(a, b, w), w);
        }
        for (a, b) in original.iter().zip(&image) {
            w.clause_visits += 2;
            if !clause(a, b, w).is_eq() {
                return Err(StepError::Target(
                    "permutation",
                    format!(
                        "sym-break permutation does not preserve the formula (verification work {})",
                        w.to_json_object()
                    ),
                ));
            }
        }
        (pairs, original)
    };
    // Truncate only AFTER checking the full permutation. Comparing just a
    // prefix still admits a maximum of every orbit.
    if let Some(n) = prefix_len {
        pairs.truncate(n);
    } else if compact && pairs.len() > 8 {
        pairs.truncate(8);
    }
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
        && pairs.iter().all(|&(x, y)| {
            let exclusion = [lit_neg(x.min(y)), lit_neg(x.max(y))];
            w.literal_reads += 2;
            w.literal_writes += 2;
            w.bytes_copied += 8;
            w.word_ops += 3;
            // Keep the work trace stable across library implementations.
            let (mut lo, mut hi) = (0, original.len());
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                w.word_ops += 4;
                w.clause_visits += 1;
                match clause(&original[mid], &exclusion, w) {
                    Ordering::Less => lo = mid + 1,
                    Ordering::Greater => hi = mid,
                    Ordering::Equal => return true,
                }
            }
            false
        })
    {
        let mut out = f.clone();
        for (i, &(_, y)) in pairs.iter().enumerate() {
            w.literal_reads += 2 + i as u64;
            w.word_ops += 3 + i as u64;
            if i == 0 {
                for &u in &f.unit_lits {
                    w.literal_reads += 1;
                    w.word_ops += 1;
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
    for (i, (x, y)) in pairs.into_iter().enumerate() {
        w.literal_reads += 2;
        w.word_ops += 4;
        let mut append = |a, b| {
            if let Some(g) = prefix {
                out.lit_slab.push(lit_neg(g));
            }
            out.lit_slab.extend([a, b]);
            out.clause_offs.push(out.lit_slab.len() as u32);
            w.word_ops += 3;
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
            assert!(w.bytes_copied > g.payload_bytes() && w.literal_writes > g.input_lits() as u64);
            assert!(w.word_ops > 0 && w.literal_reads > f.input_lits() as u64);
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

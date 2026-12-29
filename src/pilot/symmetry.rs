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

fn apply_inner(f: &Formula, args: &str, w: &mut Work) -> Result<SeqStepOutcome, StepError> {
    let mut perm = vec![0usize; f.num_vars + 1];
    let mut active = vec![false; perm.len()];
    w.bytes_copied += 9 * perm.len() as u64;
    let mut pairs = Vec::new();
    let mut cycles = args.split_whitespace().peekable();
    let mut prefix_len: Option<usize> = None;
    let mut compact = false;
    let mut mode_seen = false;
    let mut blocks: Option<(usize, usize)> = None;
    let mut skip_blocks: Option<usize> = None;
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
        } else {
            break;
        }
    }
    if skip_blocks.is_some() && blocks.is_none() {
        return Err("sym-break skip= requires blocks=COUNTxSTRIDE".into());
    }
    let templates: Vec<&str> = cycles.collect();
    if templates.is_empty() {
        return Err("Expected sym-break A:B [C:D ...]".into());
    }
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

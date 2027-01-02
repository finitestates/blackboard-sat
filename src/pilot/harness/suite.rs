use super::*;
use std::fmt::Write as _;
pub(super) struct Case {
    pub name: String,
    pub family: String,
    pub f: Formula,
    pub truth: &'static str,
    pub baseline: Metrics,
}
pub(super) fn draw(x: &mut u64) -> u64 {
    *x = x.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
fn three(n: usize, m: usize, mut seed: u64, planted: bool) -> Result<String> {
    if !(3..=i32::MAX as usize).contains(&n) {
        return Err("3-CNF needs at least three variables".into());
    }
    let mut out = format!("p cnf {n} {m}\n");
    for _ in 0..m {
        let mut row = [0i32; 3];
        for i in 0..3 {
            loop {
                let v = (1 + draw(&mut seed) % n as u64) as i32;
                if !row[..i].iter().any(|x| x.abs() == v) {
                    row[i] = if draw(&mut seed) & 1 == 0 { v } else { -v };
                    break;
                }
            }
        }
        if planted && row.iter().all(|&v| v < 0) {
            row[0] *= -1;
        }
        writeln!(out, "{} {} {} 0", row[0], row[1], row[2]).unwrap();
    }
    Ok(out)
}
// Exclude each assignment of the wrong parity with one clause.
fn parity(out: &mut String, vars: &[usize], rhs: u32) {
    for mask in 0..(1u32 << vars.len()) {
        if mask.count_ones() % 2 == rhs {
            continue;
        }
        for (i, v) in vars.iter().enumerate() {
            if mask & (1 << i) != 0 {
                out.push('-');
            }
            write!(out, "{v} ").unwrap();
        }
        out.push_str("0\n");
    }
}

fn xor3(n: usize, m: usize, mut seed: u64) -> Result<String> {
    if !(3..=i32::MAX as usize).contains(&n) || !(1..=u32::MAX as usize / 12).contains(&m) {
        return Err("xor3 needs n >= 3, m >= 1 and 32-bit DIMACS indices".into());
    }
    let mut text = format!("p cnf {n} {}\n", 4 * m);
    for _ in 0..m {
        let mut vars = [0; 3];
        for i in 0..3 {
            loop {
                let v = 1 + (draw(&mut seed) % n as u64) as usize;
                if !vars[..i].contains(&v) {
                    vars[i] = v;
                    break;
                }
            }
        }
        parity(&mut text, &vars, (draw(&mut seed) & 1) as u32);
    }
    Ok(text)
}

fn tseitin(rows: usize, cols: usize, mut seed: u64) -> Result<String> {
    let vertices = rows
        .checked_mul(cols)
        .filter(|&n| rows >= 2 && cols >= 2 && n <= u32::MAX as usize / 32)
        .ok_or("tseitin needs rows and cols >= 2 and 32-bit DIMACS indices")?;
    let mut text = format!("p cnf {} {}\n", 2 * vertices, 8 * vertices);
    // Each vertex owns its east and south edge. A two-wide dimension has
    // two distinct parallel edges, so each vertex still sees four variables.
    let mut remaining = (seed & 1) as u32;
    for v in 0..vertices {
        let (r, c) = (v / cols, v % cols);
        let west = r * cols + (c + cols - 1) % cols;
        let north = ((r + rows - 1) % rows) * cols + c;
        let charge = if v + 1 == vertices {
            remaining
        } else {
            (draw(&mut seed) & 1) as u32
        };
        remaining ^= charge;
        parity(
            &mut text,
            &[2 * v + 1, 2 * v + 2, 2 * west + 1, 2 * north + 2],
            charge,
        );
    }
    Ok(text)
}

fn seeds(s: &str) -> Result<impl Iterator<Item = u64>> {
    s.split(',')
        .map(|part| range(part.trim()))
        .collect::<Result<Vec<_>>>()
        .map(|ranges| ranges.into_iter().flatten())
}
pub(super) fn php(k: usize, functional: bool) -> Result<String> {
    if !(1..=46340).contains(&k) {
        return Err("invalid hole count".into());
    }
    let extra = if functional {
        (k + 1) * k * (k - 1) / 2
    } else {
        0
    };
    let mut text = format!(
        "p cnf {} {}\n",
        k * (k + 1),
        k + 1 + k * k * (k + 1) / 2 + extra
    );
    for p in 0..=k {
        for h in 1..=k {
            write!(text, "{} ", p * k + h).unwrap()
        }
        text.push_str("0\n");
        if functional {
            for h1 in 1..=k {
                for h2 in 1..h1 {
                    writeln!(text, "-{} -{} 0", p * k + h1, p * k + h2).unwrap();
                }
            }
        }
        for q in 0..p {
            for h in 1..=k {
                writeln!(text, "-{} -{} 0", p * k + h, q * k + h).unwrap()
            }
        }
    }
    Ok(text)
}
fn range(s: &str) -> Result<std::ops::RangeInclusive<u64>> {
    let (a, b) = s.split_once("..").unwrap_or((s, s));
    let r = parse(a)?..=parse(b)?;
    if r.is_empty() {
        return Err("empty range".into());
    }
    Ok(r)
}
pub(super) fn read(path: impl AsRef<Path>) -> Result<String> {
    fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.as_ref().display()))
}
fn files(p: &Path) -> Result<Vec<PathBuf>> {
    if p.is_dir() {
        let mut v = vec![];
        for entry in fs::read_dir(p).map_err(|e| e.to_string())? {
            let p = entry.map_err(|e| e.to_string())?.path();
            if p.is_file() && p.extension().is_some_and(|x| x == "cnf") {
                v.push(p)
            }
        }
        v.sort();
        Ok(v)
    } else if p.extension().is_some_and(|x| x == "cnf") {
        Ok(vec![p.into()])
    } else {
        Ok(read(p)?
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(|l| p.parent().unwrap_or(Path::new(".")).join(l))
            .collect())
    }
}
pub(super) fn load(
    s: &Spec,
    split: &str,
    baseline: &Policy,
    cache: &mut BTreeMap<String, (&'static str, Metrics)>,
) -> Result<Vec<Case>> {
    let mut cases = vec![];
    let mut add = |name: String, family: &str, text: String| -> Result<()> {
        let f = Formula::parse_dimacs(&text).map_err(|e| format!("{name}: {e}"))?;
        if !cache.contains_key(&text) {
            let (truth, oracle) =
                Policy::Oracle.measure(&f, s, u64::MAX, false, &mut Branches::default())?;
            let row = if matches!(baseline, Policy::Oracle) {
                oracle
            } else {
                let (status, row) =
                    baseline.measure(&f, s, u64::MAX, false, &mut Branches::default())?;
                if status != truth {
                    return Err(format!("baseline failed on {name}"));
                }
                row
            };
            cache.insert(text.clone(), (truth, row));
        }
        let (truth, row) = &cache[&text];
        cases.push(Case {
            name,
            family: family.into(),
            f,
            truth,
            baseline: row.clone(),
        });
        Ok(())
    };
    for item in s.raw[split]
        .split(';')
        .map(str::trim)
        .filter(|x| !x.is_empty())
    {
        let item = item.strip_prefix("generator:").unwrap_or(item);
        match item.split(':').collect::<Vec<_>>().as_slice() {
            ["xor3", n, m, values] => {
                for seed in seeds(values)? {
                    add(
                        format!("xor3-{n}-{m}-{seed}"),
                        "xor3",
                        xor3(parse(n)?, parse(m)?, seed)?,
                    )?;
                }
            }
            ["tseitin", dims, values] => {
                let (rows, cols) = dims
                    .split_once('x')
                    .ok_or("expected tseitin:ROWSxCOLS:SEEDS")?;
                for seed in seeds(values)? {
                    add(
                        format!("tseitin-{dims}-{seed}"),
                        "tseitin",
                        tseitin(parse(rows)?, parse(cols)?, seed)?,
                    )?;
                }
            }
            ["xor3" | "tseitin", ..] => return Err(format!("invalid parity generator: {item}")),
            [family @ ("php" | "fphp"), bounds] => {
                let functional = *family == "fphp";
                for k in seeds(bounds)? {
                    add(
                        format!("{family}-{k}"),
                        family,
                        php(k as usize, functional)?,
                    )?
                }
            }
            [family @ ("random3" | "planted3"), n, m, seeds] => {
                for part in list(seeds) {
                    for seed in range(part)? {
                        add(
                            format!("{family}-{n}-{m}-{seed}"),
                            family,
                            three(parse(n)?, parse(m)?, seed, *family == "planted3")?,
                        )?
                    }
                }
            }
            _ => {
                for path in files(Path::new(item))? {
                    let family = path
                        .file_stem()
                        .and_then(|x| x.to_str())
                        .unwrap_or("cnf")
                        .split(['-', '_'])
                        .next()
                        .unwrap();
                    add(path.display().to_string(), family, read(&path)?)?
                }
            }
        }
    }
    if cases.is_empty() {
        return Err(format!("empty {split} suite"));
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parity_generators_are_seeded_and_checked_by_rfs() {
        let spec=Spec::parse("train=generator:xor3:3:1:0,1;tseitin:2x3:0..3\nheld_out=xor3:3:1:0,1;generator:tseitin:2x3:0..3").unwrap();
        let mut cache = BTreeMap::new();
        let cases = load(&spec, "train", &Policy::Oracle, &mut cache).unwrap();
        let count = cache.len();
        let held = load(&spec, "held_out", &Policy::Oracle, &mut cache).unwrap();
        assert_eq!(cache.len(), count);
        assert_eq!(cases.len(), 6);
        for (i, (case, other)) in cases.iter().zip(held).enumerate() {
            assert_eq!(case.f.lit_slab, other.f.lit_slab);
            assert_eq!(case.f.num_clauses(), if i < 2 { 4 } else { 48 });
            assert_eq!(
                case.truth,
                if i < 2 || i % 2 == 0 { "SAT" } else { "UNSAT" }
            );
            if i < 2 {
                let models = (0..8)
                    .filter(|bits| {
                        case.f
                            .verify_model(&[0, bits & 1, (bits >> 1) & 1, (bits >> 2) & 1])
                    })
                    .count();
                assert_eq!(models, 4);
            }
        }
        for seed in 0..=1 {
            let f = Formula::parse_dimacs(&tseitin(2, 2, seed).unwrap()).unwrap();
            assert_eq!(
                Policy::Oracle.solve(&f, &spec, u64::MAX).unwrap().0,
                if seed == 0 { "SAT" } else { "UNSAT" }
            );
        }
        assert!(xor3(2, 5, 0).is_err() && xor3(4, 0, 1).is_err());
        assert!(tseitin(1, 3, 0).is_err() && tseitin(3, 1, 0).is_err());
        assert!(tseitin(usize::MAX, 3, 0).is_err());
    }

    #[test]
    fn fphp_generator_emits_eo_rows_and_supports_comma_lists() {
        let spec = Spec::parse("train=fphp:2,3;\nheld_out=php:2,3;").unwrap();
        let mut cache = BTreeMap::new();
        let cases = load(&spec, "train", &Policy::Oracle, &mut cache).unwrap();
        assert_eq!(cases.len(), 2);
        assert_eq!(cases[0].name, "fphp-2");
        assert_eq!(cases[1].name, "fphp-3");
        assert_eq!(cases[0].truth, "UNSAT");
        assert_eq!(cases[1].truth, "UNSAT");
        // Every pigeon row has explicit pairwise exclusions, so choicesplit @tightest-eo fires.
        let p = ReversiblePilot::compile("choicesplit @tightest-eo").unwrap();
        let eval = p.evaluate(&cases[1].f, 100_000, None).unwrap();
        assert_eq!(eval.status, "UNSAT");
        assert!(eval.decisions > 0);
    }
}

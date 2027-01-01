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
pub(super) fn php(k: usize) -> Result<String> {
    if !(1..=46340).contains(&k) {
        return Err("invalid hole count".into());
    }
    let mut text = format!("p cnf {} {}\n", k * (k + 1), k + 1 + k * k * (k + 1) / 2);
    for p in 0..=k {
        for h in 1..=k {
            write!(text, "{} ", p * k + h).unwrap()
        }
        text.push_str("0\n");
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
            let (truth, oracle) = Policy::Oracle.measure(&f, s, u64::MAX, false)?;
            let row = if matches!(baseline, Policy::Oracle) {
                oracle
            } else {
                let (status, row) = baseline.measure(&f, s, u64::MAX, false)?;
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
    for item in s.raw[split].split(';').map(str::trim) {
        let item = item.strip_prefix("generator:").unwrap_or(item);
        match item.split(':').collect::<Vec<_>>().as_slice() {
            ["php", bounds] => {
                for k in range(bounds)? {
                    add(format!("php-{k}"), "php", php(k as usize)?)?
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

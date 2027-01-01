//! Seeded search over a bounded Pilot grammar. See benchmarks/search-v53.md.
mod grammar;
#[path = "../reversible_bench/inputs.rs"]
mod inputs;
mod suite;
use blackboard_sat::pilot::{Evaluation, ReversiblePilot};
use grammar::{Mode, Policy, Rng};
use std::{
    collections::BTreeSet,
    fs,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
};
use suite::{run, Case};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const BASE: &str = "solve-leaf\n";
const USAGE:&str="search-policy --out NEW_DIR [--seed 53] [--trials 128] [--fuel-cap 2000000] [--train DIR --held DIR]";
struct Config {
    out: PathBuf,
    seed: u64,
    trials: usize,
    cap: u64,
    train: Option<PathBuf>,
    held: Option<PathBuf>,
}
fn config() -> Result<Config> {
    let (mut out, mut seed, mut trials, mut cap, mut train, mut held) =
        (None, 53, 128, 2_000_000, None, None);
    let mut args = std::env::args().skip(1);
    while let Some(key) = args.next() {
        if key == "--help" {
            println!("{USAGE}");
            std::process::exit(0);
        }
        let v = args.next().ok_or(USAGE)?;
        match key.as_str() {
            "--out" => out = Some(PathBuf::from(v)),
            "--seed" => seed = v.parse()?,
            "--trials" => trials = v.parse()?,
            "--fuel-cap" => cap = v.parse()?,
            "--train" => train = Some(PathBuf::from(v)),
            "--held" => held = Some(PathBuf::from(v)),
            _ => return Err(USAGE.into()),
        }
    }
    if trials == 0 || cap == 0 {
        return Err("Trials and fuel must be positive".into());
    }
    Ok(Config {
        out: out.ok_or(USAGE)?,
        seed,
        trials,
        cap,
        train,
        held,
    })
}

fn solved(r: &Evaluation) -> bool {
    matches!(r.status, "SAT" | "UNSAT")
}

// Minimize misses first. Clip the per-input ratio to keep one instance
// with a very cheap baseline from deciding the whole competition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Score {
    misses: usize,
    cost: u128,
}
fn score(rows: &[Evaluation], base: &[Evaluation]) -> Score {
    let mut result = Score { misses: 0, cost: 0 };
    for (r, b) in rows.iter().zip(base) {
        if solved(r) {
            result.cost += (1000 * r.fuel as u128 / b.fuel.max(1) as u128).min(10_000);
        } else {
            result.misses += 1;
            result.cost += 10_000;
        }
    }
    result
}

struct Candidate {
    id: usize,
    policy: Policy,
    score: Score,
    changes: usize,
    decisions: Vec<(&'static str, u64)>,
}
fn decision_changes(live: &[Evaluation], zero: &[Evaluation]) -> usize {
    live.iter()
        .zip(zero)
        .filter(|(a, b)| solved(a) && solved(b) && a.decisions != b.decisions)
        .count()
}

// Keep efficient and unusual parents, with at most one representative
// per decision trace in each pool. Selection never sees held-out scores.
#[derive(Default)]
struct Pool(Vec<Candidate>);
impl Pool {
    fn retain(&mut self, c: Candidate, alien: bool) {
        self.0.push(c);
        self.0.sort_by_key(|c| {
            let bonus = if alien {
                c.policy.complexity() as u128 * 60 + c.changes as u128 * 150
            } else {
                0
            };
            (c.score.misses, c.score.cost as i128 - bonus as i128, c.id)
        });
        let mut seen = BTreeSet::new();
        self.0.retain(|c| seen.insert(c.decisions.clone()));
        self.0.truncate(12);
    }
    fn pick(&self, r: &mut Rng) -> &Policy {
        &self.0[r.index(self.0.len())].policy
    }
}
fn search(cfg: &Config, train: &[Case]) -> Result<Vec<(&'static str, Candidate)>> {
    let base = run(BASE, train, cfg.cap)?;
    let mut log = BufWriter::new(fs::File::create(cfg.out.join("search.csv"))?);
    writeln!(
        log,
        "trial,misses,cost,decision_changes,responsive,expression_nodes,policy"
    )?;
    let mut rng = Rng::new(cfg.seed);
    let mut seen = BTreeSet::new();
    let (mut fast, mut alien) = (Pool::default(), Pool::default());
    let mut fuel = Pool::default();
    for id in 1..=cfg.trials {
        let (policy, source) = loop {
            let policy = if fast.0.is_empty() || rng.index(4) == 0 {
                Policy::random(&mut rng)
            } else {
                let parents = if !alien.0.is_empty() && rng.index(2) == 0 {
                    &alien
                } else {
                    &fast
                };
                let parent = parents.pick(&mut rng);
                let donor = fast.pick(&mut rng);
                parent.child(&mut rng, donor)
            };
            let source = policy.source(Mode::Live);
            if seen.insert(source.clone()) {
                break (policy, source);
            }
        };
        let rows = run(&source, train, cfg.cap)?;
        let live = score(&rows, &base);
        let zero = run(&policy.source(Mode::Zero), train, cfg.cap)?;
        let changes = decision_changes(&rows, &zero);
        // A zero mask alone also rewards probes that always spend their
        // whole budget. Demand a difference from both natural constants.
        let mut responsive = changes > 0 && live.misses == 0;
        for mode in [Mode::Full, Mode::Flat] {
            if !responsive {
                break;
            }
            let control = run(&policy.source(mode), train, cfg.cap)?;
            responsive = decision_changes(&rows, &control) > 0;
        }
        writeln!(
            log,
            "{id},{},{},{changes},{responsive},{},\"{}\"",
            live.misses,
            live.cost,
            policy.complexity(),
            source.trim().replace('\n', " ")
        )?;
        let candidate = || Candidate {
            id,
            policy: policy.clone(),
            score: live,
            changes,
            decisions: rows.iter().map(|r| (r.status, r.decisions)).collect(),
        };
        fast.retain(candidate(), false);
        if responsive {
            fuel.retain(candidate(), false);
            if policy.complexity() >= 7 {
                alien.retain(candidate(), true);
            }
        }
    }
    log.flush()?;
    let mut result = vec![("best", fast.0.remove(0))];
    for (name, pool) in [("fuel", fuel), ("alien", alien)] {
        if let Some(c) = pool
            .0
            .into_iter()
            .find(|c| result.iter().all(|(_, old)| old.decisions != c.decisions))
        {
            result.push((name, c));
        }
    }
    Ok(result)
}

fn report(
    out: &Path,
    cap: u64,
    train: &[Case],
    held: &[Case],
    picks: Vec<(&str, Candidate)>,
) -> Result<()> {
    let mut log = BufWriter::new(fs::File::create(out.join("finalists.csv"))?);
    writeln!(
        log,
        "policy,split,instance,status,fuel,decisions,ext_vars_used,peak_slots"
    )?;
    let mut variants = vec![("baseline".to_owned(), BASE.to_owned())];
    for (name, c) in picks {
        println!("{name} from trial {} changed decision counts on {}/{} training cases when fuel was masked",c.id,c.changes,train.len());
        for (suffix, mode) in [
            ("", Mode::Live),
            ("-zero", Mode::Zero),
            ("-full", Mode::Full),
            ("-flat", Mode::Flat),
            ("-left", Mode::Left),
            ("-right", Mode::Right),
            ("-bare-left", Mode::BareLeft),
            ("-bare-right", Mode::BareRight),
        ] {
            variants.push((format!("{name}{suffix}"), c.policy.source(mode)));
        }
    }
    for (name, source) in variants {
        fs::write(out.join(format!("{name}.pilot")), &source)?;
        for (split, cases) in [("train", train), ("held", held)] {
            let rows = run(&source, cases, cap)?;
            let total: u128 = rows.iter().map(|r| u128::from(r.fuel)).sum();
            println!(
                "{name} {split} {}/{} solved, {total} fuel",
                rows.iter().filter(|r| solved(r)).count(),
                cases.len()
            );
            for (c, r) in cases.iter().zip(rows) {
                writeln!(
                    log,
                    "{name},{split},\"{}\",{},{},{},{},{}",
                    c.name.replace('"', "\"\""),
                    r.status,
                    r.fuel,
                    r.decisions,
                    r.ext_vars_used,
                    r.peak_slots
                )?;
            }
        }
    }
    log.flush()?;
    Ok(())
}

fn main() -> Result<()> {
    let cfg = config()?;
    if cfg.out.exists() {
        return Err("Choose a new --out directory".into());
    }
    let (train, held) = suite::load(cfg.train.as_deref(), cfg.held.as_deref())?;
    fs::create_dir(&cfg.out)?;
    fs::write(
        cfg.out.join("settings.txt"),
        format!(
            "seed={}\ntrials={}\nfuel_cap={}\n",
            cfg.seed, cfg.trials, cfg.cap
        ),
    )?;
    let picks = search(&cfg, &train)?;
    report(&cfg.out, cfg.cap, &train, &held, picks)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_variants_parse_and_mask_only_fuel() {
        let mut r = Rng::new(0);
        let mut p = Policy::random(&mut r);
        for _ in 0..256 {
            let donor = Policy::random(&mut r);
            p = p.child(&mut r, &donor);
            assert!(p.complexity() <= 32);
            let live = p.source(Mode::Live);
            assert!(live.contains("probe.fuel"));
            assert_eq!(live.replace("probe.fuel", "0"), p.source(Mode::Zero));
            for mode in [
                Mode::Live,
                Mode::Zero,
                Mode::Full,
                Mode::Flat,
                Mode::Left,
                Mode::Right,
                Mode::BareLeft,
                Mode::BareRight,
            ] {
                let source = p.source(mode);
                ReversiblePilot::compile(&source).unwrap_or_else(|e| panic!("{e}\n{source}"));
            }
        }
    }

    fn row(status: &'static str, fuel: u64, decisions: u64) -> Evaluation {
        Evaluation {
            status,
            fuel,
            decisions,
            ext_vars_used: 0,
            peak_slots: 0,
        }
    }

    #[test]
    fn cheap_rejections_cannot_win_or_create_fake_sensitivity() {
        let base = [row("SAT", 10, 5), row("UNSAT", 10, 4)];
        let cheap = [row("SAT", 1, 5), row("REJECTED", 1, 0)];
        let slow = [row("SAT", 999, 6), row("UNSAT", 999, 4)];
        assert!(score(&slow, &base) < score(&cheap, &base));
        assert_eq!(decision_changes(&cheap, &base), 0);
        assert_eq!(decision_changes(&slow, &base), 1);
        assert_eq!(score(&slow, &base).cost, 20_000);
    }
}

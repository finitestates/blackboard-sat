use super::{Evaluation, Result, ReversiblePilot};
use blackboard_sat::{
    lit::Formula,
    rfs::{solve_rfs_parallel, RfsConfig},
    scheduler::SolveOutcome,
};
use std::{collections::BTreeSet, fs, path::Path};

pub struct Case {
    pub name: String,
    formula: Formula,
    expected: &'static str,
}

pub fn load(train: Option<&Path>, held: Option<&Path>) -> Result<(Vec<Case>, Vec<Case>)> {
    let mut sets = [Vec::new(), Vec::new()];
    match (train, held) {
        (None, None) => super::inputs::suite(|family, id, f| {
            let training = match family {
                "random3" => matches!(f.num_vars, 32 | 48) && id <= 6,
                "planted3" => f.num_vars == 64,
                "pigeonhole" => id <= 5,
                _ => false,
            };
            sets[usize::from(!training)].push((format!("{}-{}-{}", family, f.num_vars, id), f));
        }),
        (Some(t), Some(h)) => {
            let mut seen = BTreeSet::new();
            for (set, dir) in sets.iter_mut().zip([t, h]) {
                let mut paths = fs::read_dir(dir)?
                    .map(|e| e.map(|e| e.path()))
                    .collect::<std::io::Result<Vec<_>>>()?;
                paths.sort();
                for p in paths {
                    if !p.is_file() || p.extension().is_none_or(|x| x != "cnf") {
                        continue;
                    }
                    let f = Formula::parse_dimacs(&fs::read_to_string(&p)?)?;
                    if !seen.insert(f.to_dimacs()) {
                        return Err(format!("Duplicate input: {}", p.display()).into());
                    }
                    set.push((p.display().to_string(), f));
                }
            }
        }
        _ => return Err("Supply both --train and --held directories or neither".into()),
    }
    let [t, h] = sets;
    Ok((reference(t)?, reference(h)?))
}

fn reference(inputs: Vec<(String, Formula)>) -> Result<Vec<Case>> {
    if inputs.is_empty() {
        return Err("Empty suite".into());
    }
    inputs
        .into_iter()
        .map(|(name, formula)| {
            let expected = match solve_rfs_parallel(&formula, RfsConfig::default(), 1).0 {
                SolveOutcome::Sat(m) if formula.verify_model(&m) => "SAT",
                SolveOutcome::Unsat => "UNSAT",
                _ => return Err(format!("RFS failed on {name}").into()),
            };
            Ok(Case {
                name,
                formula,
                expected,
            })
        })
        .collect()
}

pub fn run(source: &str, cases: &[Case], cap: u64) -> Result<Vec<Evaluation>> {
    let pilot = ReversiblePilot::compile(source).map_err(|e| format!("{e}\n{source}"))?;
    cases
        .iter()
        .map(|c| {
            let row = pilot
                .evaluate(&c.formula, cap, None)
                .map_err(|e| format!("{}: {e}\n{source}", c.name))?;
            if row.status != c.expected && !matches!(row.status, "TIMEOUT" | "REJECTED") {
                return Err(format!(
                    "{}: RFS {}, Pilot {}\n{source}",
                    c.name, c.expected, row.status
                )
                .into());
            }
            Ok(row)
        })
        .collect()
}

//! Batch evaluator. Compilation, parsing and reference solves are untimed.
use blackboard_sat::{
    alloc,
    lit::Formula,
    observatory::json_escape,
    pilot::ReversiblePilot,
    rfs::{solve_rfs_parallel, RfsConfig},
    scheduler::SolveOutcome,
};
use std::{
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

#[global_allocator]
static TRACK: alloc::TrackingAlloc = alloc::TrackingAlloc;

fn instances(path: &Path) -> std::io::Result<Vec<PathBuf>> {
    if path.is_dir() {
        let mut files = Vec::new();
        for entry in fs::read_dir(path)? {
            let p = entry?.path();
            if p.extension().is_some_and(|s| s == "cnf") && p.is_file() {
                files.push(p);
            }
        }
        files.sort();
        Ok(files)
    } else {
        let base = path.parent().unwrap_or(Path::new("."));
        Ok(fs::read_to_string(path)?
            .lines()
            .map(str::trim)
            .filter(|s| !s.is_empty() && !s.starts_with('#'))
            .map(|s| base.join(s))
            .collect())
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let (mut policy, mut suite, mut cap, mut ext, mut json) = (None, None, None, None, false);
    let mut der = None;
    while let Some(key) = args.next() {
        if key == "--json" {
            json = true;
            continue;
        }
        let val = args.next().ok_or("Missing option value")?;
        match key.as_str() {
            "--policy" => policy = Some(val),
            "--suite" => suite = Some(val),
            "--fuel-cap" => cap = Some(val.parse::<u64>()?),
            "--der-cap" => der = Some(val.parse::<usize>()?),
            "--ext-cap" => ext = Some(val.parse::<u32>()?),
            _ => return Err(format!("Unknown option {key}").into()),
        }
    }
    let policy = ReversiblePilot::compile(&fs::read_to_string(policy.ok_or("Missing --policy")?)?)?;
    let files = instances(Path::new(&suite.ok_or("Missing --suite")?))?;
    if files.is_empty() {
        return Err("Empty suite".into());
    }
    let cap = cap.ok_or("Missing --fuel-cap")?;
    let (mut solved, mut total_fuel, mut sum_median_us) = (0usize, 0u128, 0u128);
    if !json {
        println!("instance,status,fuel,decisions,ext_vars_used,peak_slots,allocs,us,solved,total_fuel,sum_median_us,agreement_verified");
    }
    for path in files {
        let name = path.to_str().ok_or("Invalid UTF-8 path")?;
        if name.chars().any(char::is_control) {
            return Err("Control character in path".into());
        }
        let f = Formula::parse_dimacs(&fs::read_to_string(&path)?)?;
        let run = || {
            let before = alloc::alloc_count();
            let start = Instant::now();
            let result = policy.evaluate_with_limits(&f, cap, ext, der, 262_144);
            (
                start.elapsed().as_micros(),
                alloc::alloc_count() - before,
                result,
            )
        };
        let mut trials = [run(), run(), run()];
        trials.sort_by_key(|r| r.0);
        let [(_, first, a), (us, second, result), (_, third, b)] = trials;
        let mut counts = [first, second, third];
        counts.sort_unstable();
        let allocs = counts[1];
        let row = result?;
        if a? != row || b? != row {
            return Err(format!("Non-deterministic result on {name}").into());
        }
        let blackboard_sat::pilot::Evaluation {
            status,
            fuel,
            decisions,
            ext_vars_used,
            peak_slots,
        } = row;
        if matches!(status, "SAT" | "UNSAT") {
            let reference = match solve_rfs_parallel(&f, RfsConfig::default(), 1).0 {
                SolveOutcome::Sat(m) if f.verify_model(&m) => "SAT",
                SolveOutcome::Unsat => "UNSAT",
                _ => return Err(format!("Invalid reference answer on {name}").into()),
            };
            if status != reference {
                return Err(format!("Verdict mismatch on {name}").into());
            }
            solved += 1;
        }
        total_fuel += fuel as u128;
        sum_median_us += us;
        if json {
            println!(
                r#"{{"instance":"{}","status":"{status}","fuel":{fuel},"decisions":{decisions},"ext_vars_used":{ext_vars_used},"peak_slots":{peak_slots},"allocs":{allocs},"us":{us}}}"#,
                json_escape(name)
            );
        } else {
            println!(
                "\"{}\",{status},{fuel},{decisions},{ext_vars_used},{peak_slots},{allocs},{us},,,,",
                name.replace('"', "\"\"")
            );
        }
    }
    let verified = solved > 0;
    if json {
        println!(
            r#"{{"solved":{solved},"total_fuel":{total_fuel},"sum_median_us":{sum_median_us},"agreement_verified":{verified}}}"#
        );
    } else {
        println!("summary,,,,,,,,{solved},{total_fuel},{sum_median_us},{verified}");
    }
    Ok(())
}

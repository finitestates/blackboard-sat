//! Use the CLI's allocator in a separate test binary so other tests keep theirs.
use blackboard_sat::pilot::harness::{run, CountingAllocator, Spec};
use std::fs;

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

#[test]
fn allocation_counts_and_limits_match_across_worker_counts() {
    let out = std::env::temp_dir().join(format!("pilot-allocs-{}", std::process::id()));
    fs::create_dir(&out).unwrap();
    let trials = |threads: usize, limit: u64| {
        // One instance makes the per-trial count equal to the per-instance limit metric.
        let spec = Spec::parse(&format!(
            "train = php:3\nheld_out = php:2\nseed = 54\ntrials = 8\n\
             objectives = allocs\nthreads = {threads}\nmax_allocs = {limit}"
        ))
        .unwrap();
        run(&spec, &out).unwrap();
        fs::read_to_string(out.join("trials.jsonl"))
            .unwrap()
            .lines()
            .map(|line| {
                let accepted = line.contains(r#""accepted":true"#);
                assert!(accepted || line.contains("limit allocs"), "{line}");
                // An early limit failure can stop before metrics are published.
                let count = line.split_once(r#""allocs":"#).map(|(_, tail)| {
                    tail.split([',', '}'])
                        .next()
                        .unwrap()
                        .parse::<u64>()
                        .unwrap()
                });
                (count, accepted)
            })
            .collect::<Vec<_>>()
    };
    let serial = trials(1, u64::MAX);
    assert_eq!(serial.len(), 8);
    assert!(serial.iter().all(|&(n, ok)| ok && n.unwrap() > 0));
    assert_eq!(serial, trials(2, u64::MAX));

    let limit = serial.iter().map(|&(n, _)| n.unwrap()).min().unwrap();
    let bounded = trials(1, limit);
    for (&(count, _), &(_, accepted)) in serial.iter().zip(&bounded) {
        assert_eq!(accepted, count.unwrap() <= limit);
    }
    assert!(bounded.iter().any(|&(_, ok)| !ok));
    assert_eq!(bounded, trials(2, limit));
    fs::remove_dir_all(out).unwrap();
}

#[test]
fn evolution_is_independent_of_worker_count() {
    let out = std::env::temp_dir().join(format!("pilot-evolve-{}", std::process::id()));
    fs::create_dir(&out).unwrap();
    let trials = |threads| {
        let spec = Spec::parse(&format!(
            "train=php:2..3;xor3:8:9:1\nheld_out=tseitin:2x2:0..1\nseed=55\ntrials=24\n\
             search=evolve\nmode=pareto\nobjectives=fuel,allocs\nthreads={threads}"
        ))
        .unwrap();
        run(&spec, &out).unwrap();
        let log = fs::read_to_string(out.join("trials.jsonl")).unwrap();
        let mut policies = std::collections::BTreeSet::new();
        let mut mutations = 0;
        let rows = log
            .lines()
            .enumerate()
            .map(|(i, line)| {
                assert!(line.starts_with(&format!(r#"{{"trial":{i},"#)));
                if !line.contains(r#""parent":null"#) {
                    assert!(i >= 6);
                    mutations += 1;
                }
                let policy = line
                    .split_once(r#""policy":""#)
                    .unwrap()
                    .1
                    .split('"')
                    .next()
                    .unwrap();
                assert!(policies.insert(policy));
                // Wall time is deliberately excluded from reproducibility.
                if let Some((a, b)) = line.split_once(r#""us":"#) {
                    format!("{a}{}", b.trim_start_matches(|c: char| c.is_ascii_digit()))
                } else {
                    line.to_owned()
                }
            })
            .collect::<Vec<_>>();
        assert_eq!(rows.len(), 24);
        assert!(mutations > 0);
        assert!(rows.iter().any(|row| row.contains(r#""allocs":"#)));
        (rows, fs::read_to_string(out.join("pareto.csv")).unwrap())
    };
    assert_eq!(trials(1), trials(2));
    fs::remove_dir_all(out).unwrap();
}

#[test]
fn bootstrap_mutates_tied_controls_without_admitting_them() {
    let out = std::env::temp_dir().join(format!("pilot-bootstrap-{}", std::process::id()));
    let trials = |threads| {
        // Complete solves tie on this objective. No trial can strictly improve.
        let spec = Spec::parse(&format!(
            "train=php:2..3\nheld_out=php:2\nseed=55\ntrials=24\nthreads={threads}\n\
             search=evolve\nrequire_ops=probe\nrequire_ablation_gain=true\nobjectives=solved:-1\ntop_k=1"
        )).unwrap();
        run(&spec, &out).unwrap();
        let log = fs::read_to_string(out.join("trials.jsonl")).unwrap();
        assert_eq!(
            fs::read_to_string(out.join("pareto.csv"))
                .unwrap()
                .lines()
                .count(),
            1
        );
        let first = log
            .lines()
            .position(|line| line.contains(r#""train_ablation_gain":0,"#))
            .unwrap();
        assert!(first < 6);
        let mut parents = Vec::new();
        for line in log.lines() {
            assert!(line.contains(r#""accepted":false"#));
            if line.contains(r#""bootstrap_parent":true"#) {
                assert!(line.contains(&format!(r#""parent":{first},"#)));
                parents.push(line.split_once(r#""tested":"#).unwrap().0.to_owned());
            }
        }
        assert!(!parents.is_empty());
        parents
    };
    assert_eq!(trials(1), trials(2));
    fs::remove_dir_all(out).unwrap();
}

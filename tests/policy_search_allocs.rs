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
                    tail.split([',', '}']).next().unwrap().parse::<u64>().unwrap()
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

//! Isolate the global allocator from other test threads.
use blackboard_sat::{alloc, lit::Formula, pilot::ReversiblePilot};
#[global_allocator]
static TRACK: alloc::TrackingAlloc = alloc::TrackingAlloc;
#[test]
fn php_allocation_bound_and_decisions() {
    let policy=ReversiblePilot::compile("if depth == 0 then { try sym-break mode=compact auto else noop ; try fl-local cands hops=1 limit=4 @top-var else noop } ; if depth >= 2 or n <= 22 then solve-leaf else { try choicesplit @tightest-eo else split @top-jw }").unwrap();
    let mut counts = vec![];
    for (h, decisions) in (3..=7).zip([0, 16, 181, 1360, 12044]) {
        let mut text = format!("p cnf {} {}\n", h * (h + 1), h + 1 + h * h * (h + 1) / 2);
        for p in 0..=h {
            for i in 1..=h {
                text += &format!("{} ", p * h + i)
            }
            text += "0\n";
            for q in 0..p {
                for i in 1..=h {
                    text += &format!("-{} -{} 0\n", p * h + i, q * h + i)
                }
            }
        }
        let f = Formula::parse_dimacs(&text).unwrap();
        let mut model = vec![0; f.num_vars + 1];
        let mut stats = Default::default();
        let before = alloc::alloc_count();
        let sat = policy.solve_into(&f, &mut model, &mut stats).unwrap();
        let count = alloc::alloc_count() - before;
        counts.push(count);
        assert!(!sat);
        assert_eq!(stats.decisions, decisions);
    }
    eprintln!("PHP-3..7 allocations {counts:?}");
    assert!(counts.iter().all(|&n| n <= 90));
}

//! Event counts from the bit solver. Work weights are modeled, never elapsed CPU time.
use super::{bit_leaf_inner, Formula, Work};

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeafStats {
    pub calls: u64,
    pub sat: u64,
    pub tiers: [u64; 3],
    pub possible_blocks: u64,
    pub tested_blocks: u64,
    pub sieved_blocks: u64,
    pub top_visited: u64,
    pub mid_survivors: u64,
    pub partition_checks: u64,
    pub clause_checks: u64,
    pub mask_unions: u64,
    pub intersections: u64,
    pub early_breaks: u64,
    pub work: Work,
    pub legacy: Work,
}

impl LeafStats {
    pub fn merge(&mut self, rhs: &Self) {
        self.calls += rhs.calls;
        self.sat += rhs.sat;
        for (a, b) in self.tiers.iter_mut().zip(rhs.tiers) {
            *a += b;
        }
        self.possible_blocks += rhs.possible_blocks;
        self.tested_blocks += rhs.tested_blocks;
        self.sieved_blocks += rhs.sieved_blocks;
        self.top_visited += rhs.top_visited;
        self.mid_survivors += rhs.mid_survivors;
        self.partition_checks += rhs.partition_checks;
        self.clause_checks += rhs.clause_checks;
        self.mask_unions += rhs.mask_unions;
        self.intersections += rhs.intersections;
        self.early_breaks += rhs.early_breaks;
        self.work += rhs.work;
        self.legacy += rhs.legacy;
    }

    pub fn unvisited(&self) -> u64 {
        self.possible_blocks - self.tested_blocks - self.sieved_blocks
    }

    pub fn json(&self) -> String {
        format!(
            concat!(
                r#"{{"calls":{},"sat":{},"unsat":{},"tiers":[{},{},{}],"possible_blocks":{},"tested_blocks":{},"sieved_blocks":{},"unvisited_blocks":{},"#,
                r#""top_visited":{},"mid_survivors":{},"partition_checks":{},"clause_checks":{},"mask_unions":{},"intersections":{},"early_breaks":{},"#,
                r#""ticks":{},"solver_cost":{},"legacy_cost":{},"work":{}}}"#
            ),
            self.calls,
            self.sat,
            self.calls - self.sat,
            self.tiers[0],
            self.tiers[1],
            self.tiers[2],
            self.possible_blocks,
            self.tested_blocks,
            self.sieved_blocks,
            self.unvisited(),
            self.top_visited,
            self.mid_survivors,
            self.partition_checks,
            self.clause_checks,
            self.mask_unions,
            self.intersections,
            self.early_breaks,
            self.work.ticks,
            self.work.cost(),
            self.legacy.cost(),
            self.work.to_json_object()
        )
    }

    pub fn summary(&self) -> String {
        format!("leaf calls={} tiers={:?} tested={}/{} sieved={} unvisited={} checks={} breaks={} ticks={}",
            self.calls, self.tiers, self.tested_blocks, self.possible_blocks, self.sieved_blocks,
            self.unvisited(), self.clause_checks, self.early_breaks, self.work.ticks)
    }
}

/// Same solver and model as bit_leaf_solve, with per-call counters.
pub fn measured_leaf(f: &Formula) -> (Option<Vec<u8>>, LeafStats) {
    let mut s = LeafStats {
        calls: 1,
        ..Default::default()
    };
    let model = bit_leaf_inner(f, &mut s);
    s.sat = u64::from(model.is_some());
    // On a refutation every block outside the search loop was ruled out by the sieve.
    if model.is_none() {
        s.sieved_blocks = s.possible_blocks - s.tested_blocks;
    }
    s.work.tick(
        (s.clause_checks + 3) / 4
            + s.mask_unions
            + s.intersections
            + s.top_visited
            + s.tested_blocks.saturating_sub(s.tiers[0])
            + u64::from(model.is_some() && s.tested_blocks > 0),
    );
    (model, s)
}

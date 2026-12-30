//! Machine-independent computational accounting (`work-v12-a`).
//!
//! Collects modeled work counters locally per worker (zero atomics on the hot path)
//! so offline analyzers can evaluate multiple abstract-machine cost models (`Uniform`, `MemCost`,
//! `BusTraffic`) retrospectively without rerunning benchmarks.

use std::ops::AddAssign;

/// A separately computed result is only exposed by settling its charge.
#[must_use = "merge the child work with settle()"]
pub(crate) struct Metered<T>(T, Work);
impl<T> Metered<T> {
    pub(crate) fn new(value: T, work: Work) -> Self {
        Self(value, work)
    }
    pub(crate) fn settle(self, parent: &mut Work) -> T {
        *parent += self.1;
        self.0
    }
}
pub const ACCOUNTING_VERSION: &str = "work-v12-a";

/// Built-in abstract-machine cost models over the raw `Work` vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
pub enum CostModel {
    /// Every primitive operation has weight 1.
    Uniform,
    /// Kissat-style cache-line approximation: penalizes scattered clause/watch dereferences
    /// relative to contiguous binary edges and register-width SWAR/bitset word ops.
    MemCost,
    /// Knuth-style memory-traffic approximation weighted by memory bus accesses.
    BusTraffic,
}

/// Modeled work with exact traversal counters and batched scan and split estimates, and measured leaf events.
///
/// Conventions (avoiding double-counting):
/// - `literal_reads`: literal occurrences inspected inside clause bodies.
/// - `literal_writes`: literal occurrences written into compacted/restricted/new clauses.
/// - `binary_edges`: directed implication edges traversed in BIG / binary graphs.
/// - `watch_visits`: 2WL watch-list entries examined (excluding BIG edge traversals).
/// - `clause_scans`: streamed clause bodies.
/// - `clause_jumps`: indexed clause bodies.
/// - `map_probes`: logical hash buckets and tree nodes.
/// - `scc_vertices` / `scc_edges`: Tarjan SCC graph traversals.
/// - `trail_pushes` / `trail_pops`: assignments made and unwound (permanent + speculative).
/// - `word_ops`: modeled integer, comparison, bitset, SWAR and GF(2) operations.
/// - `bytes_copied`: logical payload of copies, remaps and metered scratch writes.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Work {
    pub literal_reads: u64,
    pub literal_writes: u64,
    pub binary_edges: u64,
    pub watch_visits: u64,
    pub clause_scans: u64,
    pub clause_jumps: u64,
    pub map_probes: u64,
    pub scc_vertices: u64,
    pub scc_edges: u64,
    pub trail_pushes: u64,
    pub trail_pops: u64,
    pub word_ops: u64,
    pub bytes_copied: u64,
}

impl Work {
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.literal_reads == 0
            && self.literal_writes == 0
            && self.binary_edges == 0
            && self.watch_visits == 0
            && self.clause_scans == 0
            && self.clause_jumps == 0
            && self.map_probes == 0
            && self.scc_vertices == 0
            && self.scc_edges == 0
            && self.trail_pushes == 0
            && self.trail_pops == 0
            && self.word_ops == 0
            && self.bytes_copied == 0
    }

    /// Logical balanced-tree / map lookup depth, independent of host BTree node layout.
    #[inline]
    pub(crate) fn tree_access(&mut self, len: usize) {
        let bits = (usize::BITS - len.leading_zeros()) as u64;
        self.map_probes += 1 + bits / 3;
        self.word_ops += 1 + bits;
    }

    pub(crate) fn hash_probe(&mut self, key_words: u64) {
        self.map_probes += 1;
        self.word_ops += key_words.max(1);
    }

    pub(crate) fn tree_access_slice(&mut self, len: usize, key_words: u64) {
        self.tree_access(len);
        self.map_probes += 1;
        let depth = 1 + (usize::BITS - len.leading_zeros()) as u64 / 3;
        self.word_ops = self.word_ops.saturating_add(key_words.saturating_mul(depth));
    }

    /// Logical comparison-sort charge (`n * ceil(log2(n + 1))` comparisons plus element moves).
    #[inline]
    pub(crate) fn sort_work(&mut self, len: usize, elem_bytes: u64) {
        if len > 1 {
            let n = len as u64;
            let lg = (usize::BITS - len.leading_zeros()) as u64;
            self.word_ops += n.saturating_mul(lg);
            self.bytes_copied += n.saturating_mul(elem_bytes);
        }
    }

    #[inline]
    pub fn delta(&self, before: &Self) -> Self {
        Self {
            literal_reads: self.literal_reads.saturating_sub(before.literal_reads),
            literal_writes: self.literal_writes.saturating_sub(before.literal_writes),
            binary_edges: self.binary_edges.saturating_sub(before.binary_edges),
            watch_visits: self.watch_visits.saturating_sub(before.watch_visits),
            clause_scans: self.clause_scans.saturating_sub(before.clause_scans),
            clause_jumps: self.clause_jumps.saturating_sub(before.clause_jumps),
            map_probes: self.map_probes.saturating_sub(before.map_probes),
            scc_vertices: self.scc_vertices.saturating_sub(before.scc_vertices),
            scc_edges: self.scc_edges.saturating_sub(before.scc_edges),
            trail_pushes: self.trail_pushes.saturating_sub(before.trail_pushes),
            trail_pops: self.trail_pops.saturating_sub(before.trail_pops),
            word_ops: self.word_ops.saturating_sub(before.word_ops),
            bytes_copied: self.bytes_copied.saturating_sub(before.bytes_copied),
        }
    }

    /// Evaluates a scalar work estimate $W = \sum_i w_i C_i$ under the chosen abstract machine.
    #[inline]
    pub fn cost(&self, model: CostModel) -> u64 {
        self.weighted_cost(model)
    }

    /// Project a delta without losing a partially consumed logical line.
    pub fn stream_cost(&self, model: CostModel, carry: &mut u64) -> u64 {
        let width = match model {
            CostModel::BusTraffic => 8,
            _ => 64,
        };
        assert!(*carry < width);
        let remainder = self.bytes_copied % width + *carry;
        *carry = remainder % width;
        self.cost(model).saturating_add(remainder / width)
    }
    pub fn weighted_cost(&self, model: CostModel) -> u64 {
        match model {
            CostModel::Uniform => self
                .literal_reads
                .saturating_add(self.literal_writes)
                .saturating_add(self.binary_edges)
                .saturating_add(self.watch_visits)
                .saturating_add(self.clause_scans)
                .saturating_add(self.clause_jumps)
                .saturating_add(self.map_probes)
                .saturating_add(self.scc_vertices)
                .saturating_add(self.scc_edges)
                .saturating_add(self.trail_pushes)
                .saturating_add(self.trail_pops)
                .saturating_add(self.word_ops)
                .saturating_add(self.bytes_copied / 64),
            CostModel::MemCost => self
                .clause_jumps
                .saturating_mul(8)
                .saturating_add(self.clause_scans.saturating_mul(2))
                .saturating_add(self.map_probes.saturating_mul(4))
                .saturating_add(self.watch_visits.saturating_mul(4))
                .saturating_add(self.literal_reads)
                .saturating_add(self.literal_writes.saturating_mul(2))
                .saturating_add(self.binary_edges)
                .saturating_add(self.scc_vertices.saturating_mul(2))
                .saturating_add(self.scc_edges.saturating_mul(2))
                .saturating_add(self.trail_pushes)
                .saturating_add(self.trail_pops)
                .saturating_add(self.word_ops)
                .saturating_add(self.bytes_copied / 64),
            CostModel::BusTraffic => self
                .literal_reads
                .saturating_add(self.literal_writes.saturating_mul(2))
                .saturating_add(self.binary_edges.saturating_mul(2))
                .saturating_add(self.watch_visits.saturating_mul(2))
                .saturating_add(self.clause_scans.saturating_mul(2))
                .saturating_add(self.clause_jumps.saturating_mul(4))
                .saturating_add(self.map_probes.saturating_mul(2))
                .saturating_add(self.scc_vertices.saturating_mul(2))
                .saturating_add(self.scc_edges.saturating_mul(2))
                .saturating_add(self.trail_pushes.saturating_mul(2))
                .saturating_add(self.trail_pops)
                .saturating_add(self.word_ops)
                .saturating_add(self.bytes_copied / 8),
        }
    }

    #[inline]
    pub fn mem_cost(&self) -> u64 {
        self.weighted_cost(CostModel::MemCost)
    }

    pub fn to_json_object(&self) -> String {
        format!(
            "{{\"lit_r\":{},\"lit_w\":{},\"bin_e\":{},\"watch_v\":{},\"cl_s\":{},\"cl_j\":{},\"map_p\":{},\"scc_v\":{},\"scc_e\":{},\"t_push\":{},\"t_pop\":{},\"wops\":{},\"bytes\":{},\"cost\":{}}}",
            self.literal_reads,
            self.literal_writes,
            self.binary_edges,
            self.watch_visits,
            self.clause_scans,
            self.clause_jumps,
            self.map_probes,
            self.scc_vertices,
            self.scc_edges,
            self.trail_pushes,
            self.trail_pops,
            self.word_ops,
            self.bytes_copied,
            self.mem_cost(),
        )
    }

    pub fn format_compact(&self) -> String {
        format!(
            "cost={} (lit_r:{},lit_w:{},bin_e:{},w_v:{},cl_s:{},cl_j:{},map_p:{},scc:{}/{},tr:{}/{},wops:{},cp_kb:{})",
            self.mem_cost(),
            self.literal_reads,
            self.literal_writes,
            self.binary_edges,
            self.watch_visits,
            self.clause_scans,
            self.clause_jumps,
            self.map_probes,
            self.scc_vertices,
            self.scc_edges,
            self.trail_pushes,
            self.trail_pops,
            self.word_ops,
            self.bytes_copied / 1024,
        )
    }
}

impl AddAssign for Work {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        self.literal_reads = self.literal_reads.saturating_add(rhs.literal_reads);
        self.literal_writes = self.literal_writes.saturating_add(rhs.literal_writes);
        self.binary_edges = self.binary_edges.saturating_add(rhs.binary_edges);
        self.watch_visits = self.watch_visits.saturating_add(rhs.watch_visits);
        self.clause_scans = self.clause_scans.saturating_add(rhs.clause_scans);
        self.clause_jumps = self.clause_jumps.saturating_add(rhs.clause_jumps);
        self.map_probes = self.map_probes.saturating_add(rhs.map_probes);
        self.scc_vertices = self.scc_vertices.saturating_add(rhs.scc_vertices);
        self.scc_edges = self.scc_edges.saturating_add(rhs.scc_edges);
        self.trail_pushes = self.trail_pushes.saturating_add(rhs.trail_pushes);
        self.trail_pops = self.trail_pops.saturating_add(rhs.trail_pops);
        self.word_ops = self.word_ops.saturating_add(rhs.word_ops);
        self.bytes_copied = self.bytes_copied.saturating_add(rhs.bytes_copied);
    }
}

#[cfg(test)]
mod locality_tests {
    use super::*;

    #[test]
    fn prices_and_depth_are_layout_independent() {
        let w = Work { clause_scans: 1, clause_jumps: 2, map_probes: 3, ..Work::default() };
        assert_eq!(w.mem_cost(), 30);
        assert_eq!(w.cost(CostModel::Uniform), 6);
        assert_eq!(w.cost(CostModel::BusTraffic), 16);
        let mut total = w;
        total += w;
        assert_eq!(total.delta(&w), w);
        let mut m = Work::default();
        m.hash_probe(0);
        m.tree_access(3);
        m.tree_access_slice(8, 3);
        assert_eq!((m.map_probes, m.word_ops), (5, 15));
    }
}

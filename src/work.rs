//! Machine-independent computational accounting (`work-v3`).
//!
//! Collects modeled work counters locally per worker (zero atomics on the hot path)
//! so offline analyzers can evaluate multiple abstract-machine cost models (`Uniform`, `CacheTicks`,
//! `MemTraffic`) retrospectively without rerunning benchmarks.

use std::ops::AddAssign;

pub const ACCOUNTING_VERSION: &str = "work-v3";

/// Built-in abstract-machine cost models over the raw `Work` vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
pub enum CostModel {
    /// Every primitive operation has weight 1.
    Uniform,
    /// Kissat-style cache-line approximation: penalizes scattered clause/watch dereferences
    /// relative to contiguous binary edges and register-width SWAR/bitset word ops.
    CacheTicks,
    /// Knuth-style memory-traffic approximation weighted by memory bus accesses.
    MemTraffic,
}

/// Modeled work with exact traversal counters and batched scan and split estimates, and measured leaf events.
///
/// Conventions (avoiding double-counting):
/// - `literal_reads`: literal occurrences inspected inside clause bodies.
/// - `literal_writes`: literal occurrences written into compacted/restricted/new clauses.
/// - `binary_edges`: directed implication edges traversed in BIG / binary graphs.
/// - `watch_visits`: 2WL watch-list entries examined (excluding BIG edge traversals).
/// - `clause_visits`: clause headers/bodies dereferenced (proxy for scattered cache lines).
/// - `scc_vertices` / `scc_edges`: Tarjan SCC graph traversals.
/// - `trail_pushes` / `trail_pops`: assignments made and unwound (permanent + speculative).
/// - `word_ops`: fixed-width 64/128-bit bitset, SWAR, and GF(2) RREF word operations.
/// - `bytes_copied`: bulk memory copies (logical payload of clones, restrictions and remaps).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Work {
    pub literal_reads: u64,
    pub literal_writes: u64,
    pub binary_edges: u64,
    pub watch_visits: u64,
    pub clause_visits: u64,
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
            && self.clause_visits == 0
            && self.scc_vertices == 0
            && self.scc_edges == 0
            && self.trail_pushes == 0
            && self.trail_pops == 0
            && self.word_ops == 0
            && self.bytes_copied == 0
    }

    #[inline]
    pub fn delta(&self, before: &Self) -> Self {
        Self {
            literal_reads: self.literal_reads.saturating_sub(before.literal_reads),
            literal_writes: self.literal_writes.saturating_sub(before.literal_writes),
            binary_edges: self.binary_edges.saturating_sub(before.binary_edges),
            watch_visits: self.watch_visits.saturating_sub(before.watch_visits),
            clause_visits: self.clause_visits.saturating_sub(before.clause_visits),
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
    pub fn weighted_cost(&self, model: CostModel) -> u64 {
        match model {
            CostModel::Uniform => self
                .literal_reads
                .saturating_add(self.literal_writes)
                .saturating_add(self.binary_edges)
                .saturating_add(self.watch_visits)
                .saturating_add(self.clause_visits)
                .saturating_add(self.scc_vertices)
                .saturating_add(self.scc_edges)
                .saturating_add(self.trail_pushes)
                .saturating_add(self.trail_pops)
                .saturating_add(self.word_ops)
                .saturating_add(self.bytes_copied / 64),
            CostModel::CacheTicks => self
                .clause_visits
                .saturating_mul(8)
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
            CostModel::MemTraffic => self
                .literal_reads
                .saturating_add(self.literal_writes.saturating_mul(2))
                .saturating_add(self.binary_edges.saturating_mul(2))
                .saturating_add(self.watch_visits.saturating_mul(2))
                .saturating_add(self.clause_visits.saturating_mul(2))
                .saturating_add(self.scc_vertices.saturating_mul(2))
                .saturating_add(self.scc_edges.saturating_mul(2))
                .saturating_add(self.trail_pushes.saturating_mul(2))
                .saturating_add(self.trail_pops)
                .saturating_add(self.word_ops)
                .saturating_add(self.bytes_copied / 8),
        }
    }

    #[inline]
    pub fn cache_ticks(&self) -> u64 {
        self.weighted_cost(CostModel::CacheTicks)
    }

    pub fn to_json_object(&self) -> String {
        format!(
            "{{\"lit_r\":{},\"lit_w\":{},\"bin_e\":{},\"watch_v\":{},\"cl_v\":{},\"scc_v\":{},\"scc_e\":{},\"t_push\":{},\"t_pop\":{},\"wops\":{},\"bytes\":{},\"ticks\":{}}}",
            self.literal_reads,
            self.literal_writes,
            self.binary_edges,
            self.watch_visits,
            self.clause_visits,
            self.scc_vertices,
            self.scc_edges,
            self.trail_pushes,
            self.trail_pops,
            self.word_ops,
            self.bytes_copied,
            self.cache_ticks(),
        )
    }

    pub fn format_compact(&self) -> String {
        format!(
            "ticks={} (lit_r:{},lit_w:{},bin_e:{},w_v:{},cl_v:{},scc:{}/{},tr:{}/{},wops:{},cp_kb:{})",
            self.cache_ticks(),
            self.literal_reads,
            self.literal_writes,
            self.binary_edges,
            self.watch_visits,
            self.clause_visits,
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
        self.clause_visits = self.clause_visits.saturating_add(rhs.clause_visits);
        self.scc_vertices = self.scc_vertices.saturating_add(rhs.scc_vertices);
        self.scc_edges = self.scc_edges.saturating_add(rhs.scc_edges);
        self.trail_pushes = self.trail_pushes.saturating_add(rhs.trail_pushes);
        self.trail_pops = self.trail_pops.saturating_add(rhs.trail_pops);
        self.word_ops = self.word_ops.saturating_add(rhs.word_ops);
        self.bytes_copied = self.bytes_copied.saturating_add(rhs.bytes_copied);
    }
}

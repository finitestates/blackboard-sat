pub mod amo;
pub mod binary;
pub mod cnf_2wl;
pub mod horn;
pub mod xor;

/// Uniform return value for every propagator in Tiers 0–3.
#[derive(Debug)]
pub enum PropResult {
    /// Caught up with the trail; no new units enqueued.
    NoChange,
    /// At least one new unit was pushed onto `Trail` (scheduler restarts at Tier 0).
    Enqueued,
    /// Logical contradiction detected under current `Trail`.
    Conflict,
    /// Polynomial Schaefer island certified satisfiability and produced a full model.
    SatModel(Vec<u8>),
}

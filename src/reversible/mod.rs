//! Opt-in reversible DPLL reference solver. All search storage is allocated
//! during board construction. The caller supplies a one-based model buffer.
mod board;
mod search;
pub use board::Board;

//! Opt-in reversible DPLL reference solver. All search storage is allocated
//! during board construction. The caller supplies a one-based model buffer.
mod board;
mod bve;
mod search;
pub use board::Board;
pub use bve::{BveBoard, BveRejection};

#[cfg(test)]
mod correspondence;

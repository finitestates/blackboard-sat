//! Opt-in reversible DPLL reference solver. All search storage is allocated
//! during board construction. The caller supplies a one-based model buffer.
mod board;
mod bve;
mod pilot;
mod search;
mod subst;
mod view;
pub use board::{UBoard, UBoard as Board};
pub use bve::BveRejection;
pub use search::SearchStats;
pub use subst::{CapacityErr, SubstResult};
pub use view::BoardView;

#[cfg(test)]
mod correspondence;

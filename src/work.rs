//! Deterministic fuel counter (`fuel-v1`) for cutoffs, replay, and coarse pass budgeting.
//! Not a CPU/cache simulator — use wall_ms and `perf stat -e instructions` for real speed.

use std::ops::AddAssign;

pub const ACCOUNTING_VERSION: &str = "fuel-v1";

/// Monotone deterministic work counter (coarse logical steps).
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Work {
    pub ticks: u64,
}

impl Work {
    #[allow(dead_code)]
    pub const ZERO: Self = Self { ticks: 0 };

    #[inline]
    pub const fn new(ticks: u64) -> Self {
        Self { ticks }
    }

    #[inline]
    pub fn tick(&mut self, n: u64) {
        self.ticks = self.ticks.saturating_add(n);
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.ticks == 0
    }

    #[inline]
    pub fn delta(&self, before: Self) -> Self {
        Self {
            ticks: self.ticks.saturating_sub(before.ticks),
        }
    }

    #[inline]
    pub fn cost(&self) -> u64 {
        self.ticks
    }

    pub fn to_json_object(&self) -> String {
        format!(r#"{{"ticks":{}}}"#, self.ticks)
    }

    pub fn format_compact(&self) -> String {
        format!("ticks={}", self.ticks)
    }
}

impl AddAssign for Work {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        self.ticks = self.ticks.saturating_add(rhs.ticks);
    }
}

#[cfg(test)]
mod fuel_tests {
    use super::*;

    #[test]
    fn fuel_counter_is_additive_and_monotone() {
        let mut a = Work::new(10);
        let b = Work::new(25);
        a += b;
        assert_eq!(a.cost(), 35);
        assert_eq!(a.delta(Work::new(10)), b);
        assert_eq!(a.to_json_object(), r#"{"ticks":35}"#);
        assert_eq!(a.format_compact(), "ticks=35");
        assert!(Work::ZERO.is_zero());
    }
}

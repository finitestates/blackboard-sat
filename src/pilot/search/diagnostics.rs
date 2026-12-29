//! Read-only reporting. None of these scans feeds back into policy execution.
use super::*;

#[derive(Default, Clone)]
pub(super) struct OpenStats {
    min_vars: Option<usize>,
    min_lits: Option<usize>,
    vars: u128,
    count: u64,
}
impl OpenStats {
    pub(super) fn record(&mut self, n: usize, lits: usize) {
        self.min_vars = Some(self.min_vars.map_or(n, |v| v.min(n)));
        self.min_lits = Some(self.min_lits.map_or(lits, |v| v.min(lits)));
        self.vars += n as u128;
        self.count += 1;
    }
    fn json(&self) -> String {
        let opt = |v: Option<usize>| v.map_or("null".into(), |x| x.to_string());
        let mean = if self.count == 0 {
            "null".into()
        } else {
            (self.vars as f64 / self.count as f64).to_string()
        };
        format!(
            r#""open_observations":{},"min_open_residual_vars":{},"min_open_residual_lits":{},"mean_open_residual_vars":{mean}"#,
            self.count,
            opt(self.min_vars),
            opt(self.min_lits)
        )
    }
}

impl Search {
    // One row per observed DFS boundary. Large indivisible moves may skip
    // several thresholds. Reserve the final slot for the actual stop.
    pub(super) fn sample(&mut self, interval: u64, end: bool) {
        let solver = self.score.cost();
        let selectors = self.selector_cost;
        let total = solver.saturating_add(selectors);
        let bucket = total / interval;
        if !end && bucket <= self.sampled_bucket {
            return;
        }
        self.sampled_bucket = bucket;
        if !end && self.progress.len() >= 1023 {
            self.dropped_samples += 1;
            return;
        }
        let edges = self.paused.as_ref().map_or(&self.stack, |s| &s.stack);
        let pending = if end && !self.score.stopped {
            0
        } else {
            edges.len().max(1)
        };
        let depth = edges.last().map_or(0, |e| e.depth);
        let coverage = self.covered.min(1.0);
        self.progress.push(format!(r#"{{"total_cost":{total},"mem_cost":{solver},"selector_cost":{selectors},"completed_subtrees":{},"tree_coverage":{coverage},"pending_branches":{pending},"next_depth":{depth},"max_depth":{},"final":{end}}}"#,self.completed,self.max_depth));
    }
    pub(in crate::pilot) fn samples_json(&self, interval: Option<u64>) -> String {
        let Some(interval) = interval else {
            return String::new();
        };
        format!(
            r#","sample_interval":{interval},"samples_dropped":{},"progress_samples":[{}]"#,
            self.dropped_samples,
            self.progress.join(",")
        )
    }
}

impl Search {
    pub(in crate::pilot) fn combined_profile(&self) -> flight::Profile {
        let mut p = flight::Profile::default();
        for d in self.depths.values() {
            p.merge(&d.profile);
        }
        p
    }

    pub(in crate::pilot) fn audit_json(&self, reported_total: u64) -> String {
        let p = self.combined_profile();
        let (mut ops, mut macros) = (0i128, 0i128);
        for (key, row) in &p.rows {
            if key.starts_with("macro:") {
                macros += row.cost as i128;
            } else {
                ops += row.cost as i128;
            }
        }
        let selector = self.selector_cost as i128;
        let solver = self.score.cost();
        let total = reported_total as i128;
        let sum = total - solver as i128 - selector;
        let mut combined = self.score.opening;
        combined += self.score.downstream;
        combined += p.metered;
        let raw = combined.mem_cost() as i128 - solver as i128 - selector;
        let depth = p.billed as i128 - selector;
        let operation = ops - total;
        let owner = macros - total;
        let ok = [sum, raw, depth, operation, owner].iter().all(|&n| n == 0);
        format!(
            r#"{{"event":"audit_work","accounting_version":"{}","consistent":{ok},"total_cost":{total},"total_delta":{sum},"policy_delta":{raw},"operation_delta":{operation},"macro_delta":{owner},"depth_delta":{depth}}}"#,
            crate::work::ACCOUNTING_VERSION
        )
    }

    pub(in crate::pilot) fn cutoff_json(&self, cfg: &PilotConfig, limit: Option<u64>) -> String {
        let solver = self.score.cost();
        if !self
            .score
            .stop_reason
            .is_some_and(|r| r.ends_with("cutoff"))
        {
            return String::new();
        }
        let (kind, budget, spent) = (
            "total",
            cfg.flight.budget(limit),
            solver.saturating_add(self.selector_cost),
        );
        let Some(budget) = budget else {
            return String::new();
        };
        let overshoot = spent.saturating_sub(budget);
        format!(
            r#","cutoff_info":{{"kind":"{kind}","budget":{budget},"spent":{spent},"overshoot":{overshoot},"last_operation":"{}","last_operation_cost":{},"depth":{}}}"#,
            json_escape(&self.last),
            self.last_cost,
            self.last_depth
        )
    }

    pub(in crate::pilot) fn attempt_json(&self, cfg: &PilotConfig, limit: Option<u64>) -> String {
        let p = self.combined_profile();
        let selectors = p
            .rows
            .iter()
            .filter(|(k, _)| k.starts_with('@'))
            .map(|(k, v)| format!(r#""{}":{}"#, json_escape(k), v.cost))
            .collect::<Vec<_>>()
            .join(",");
        let probes = p
            .probes
            .iter()
            .map(|(k, v)| format!(r#""{}":{v}"#, json_escape(k)))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#","stats":{{{},"terminal_branches":{},"min_residual_vars":{},"max_depth":{},"leaf_calls":{},"probe_results":{{{probes}}},"selector_costs":{{{selectors}}}}}{}"#,
            self.open.json(),
            self.completed,
            self.min_vars.unwrap_or_default(),
            self.max_depth,
            self.leaf_calls,
            self.cutoff_json(cfg, limit)
        )
    }

    pub(in crate::pilot) fn frontier_summary(&self, root: &Formula) -> FrontierSummary {
        let mut summary = FrontierSummary {
            completed: self.completed,
            coverage: self.covered.min(1.0),
            min_vars: usize::MAX,
            ..Default::default()
        };
        // The saved edge is the interrupted child. Other edges are siblings
        // whose restrictions have not run yet. Inspect one at a time.
        if let Some(saved) = &self.paused {
            summary.siblings = saved.stack.len().saturating_sub(1);
            for e in &saved.stack {
                summary.depth = summary.depth.max(e.depth);
                let n = match e.ready.as_ref().or(e.component.as_deref()) {
                    Some(f) => f.active_vars(),
                    None => match e.step.apply(&e.parent) {
                        Ok(f) => f.as_ref().map_or(0, Formula::active_vars),
                        Err(_) => {
                            summary.unknown += 1;
                            continue;
                        }
                    },
                };
                summary.observe(n);
            }
        } else {
            summary.observe(root.active_vars());
        }
        summary
    }
}

impl FrontierSummary {
    fn observe(&mut self, n: usize) {
        self.min_vars = self.min_vars.min(n);
        self.max_vars = self.max_vars.max(n);
    }
    pub(in crate::pilot) fn json(&self) -> String {
        let (lo, hi) = if self.min_vars == usize::MAX {
            ("null".into(), "null".into())
        } else {
            (self.min_vars.to_string(), self.max_vars.to_string())
        };
        format!(
            r#"{{"completed_subtrees":{},"pending_siblings":{},"max_pending_depth":{},"min_pending_vars":{lo},"max_pending_vars":{hi},"unknown_sizes":{},"tree_coverage":{}}}"#,
            self.completed, self.siblings, self.depth, self.unknown, self.coverage
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn audit_detects_damaged_rows_and_raw_work() {
        let mut s = Search::default();
        let p = &mut s.depths.entry(0).or_default().profile;
        p.charge("noop", "root", 5);
        p.metered.word_ops = 3;
        p.billed = 2;
        let report = s.audit_json(0);
        assert!(s.audit_json(1).contains(r#""total_delta":1"#));
        for field in [
            r#""consistent":false"#,
            r#""operation_delta":5"#,
            r#""macro_delta":5"#,
            r#""policy_delta":3"#,
            r#""depth_delta":2"#,
        ] {
            assert!(report.contains(field), "{report}");
        }
    }
}

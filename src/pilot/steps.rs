//! Locally-scoped failed-literal probing (`fl-local`) and sequential step execution.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FlLocalMode {
    Cands,
    Cone,
}

impl FlLocalMode {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Cands => "cands",
            Self::Cone => "cone",
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct FlLocalSpec {
    pub(super) mode: FlLocalMode,
    pub(super) hops: usize,
    pub(super) limit: usize,
    pub(super) seeds: Vec<usize>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct FlLocalStats {
    pub(super) unchanged: bool,
    pub(super) mode: &'static str,
    pub(super) hops: usize,
    pub(super) seeds: usize,
    pub(super) cone_vars: usize,
    pub(super) cone_clauses: usize,
    pub(super) cands_selected: usize,
    pub(super) cands_probed: usize,
    pub(super) polarities_probed: usize,
    pub(super) failed: usize,
    pub(super) units: usize,
    pub(super) equivs: usize,
    pub(super) transient_bins: usize,
    pub(super) published_bins: usize,
    pub(super) materialized_bins: usize,
}

impl FlLocalStats {
    pub(super) fn observe(&mut self, res: &crate::fl_probe::FlProbeResult) {
        self.cands_probed = res.cands_probed;
        self.polarities_probed = res.polarities_probed;
        self.failed = res.failed_lits;
        self.units = res.failed_lits + res.backbone_units + res.cpr_units;
        self.equivs = res.equivs;
        self.transient_bins = res.hbr_bins + res.c3_bins;
    }
}

pub(super) fn parse_fl_local_spec(rest: &str, max_var: usize) -> Result<FlLocalSpec, String> {
    let mut mode: Option<FlLocalMode> = None;
    let mut hops: usize = 1;
    let mut limit: usize = 16;
    let mut seeds: Vec<usize> = Vec::new();
    for tok in rest.split_whitespace() {
        let low = tok.to_ascii_lowercase();
        if low == "cands" {
            if mode.is_some() {
                return Err(
                    "fl-local: duplicate mode specifier (use cands or cone once)".to_string(),
                );
            }
            mode = Some(FlLocalMode::Cands);
        } else if low == "cone" {
            if mode.is_some() {
                return Err(
                    "fl-local: duplicate mode specifier (use cands or cone once)".to_string(),
                );
            }
            mode = Some(FlLocalMode::Cone);
        } else if let Some(val) = low.strip_prefix("hops=") {
            let h = val
                .parse::<usize>()
                .map_err(|_| format!("fl-local: invalid hops '{val}' (expected 0..=4)"))?;
            if h > 4 {
                return Err(format!("fl-local: hops={h} out of range 0..=4"));
            }
            hops = h;
        } else if let Some(val) = low.strip_prefix("limit=") {
            let k = val
                .parse::<usize>()
                .map_err(|_| format!("fl-local: invalid limit '{val}' (expected 1..=64)"))?;
            if k == 0 || k > 64 {
                return Err(format!("fl-local: limit={k} out of range 1..=64"));
            }
            limit = k;
        } else {
            let raw = tok
                .parse::<i32>()
                .map_err(|_| format!("fl-local: invalid seed or option '{tok}'"))?;
            if raw == 0 {
                return Err("fl-local: seed literal/var cannot be 0".to_string());
            }
            let v = raw.unsigned_abs() as usize;
            if v > max_var {
                return Err(format!("fl-local: seed var {v} out of range 1..={max_var}"));
            }
            if !seeds.contains(&v) {
                seeds.push(v);
            }
        }
    }
    if seeds.is_empty() {
        return Err(
            "Usage: fl-local [cands|cone] [hops=0..4] [limit=1..64] <var|lit|@selector> [...]"
                .to_string(),
        );
    }
    Ok(FlLocalSpec {
        mode: mode.unwrap_or(FlLocalMode::Cands),
        hops,
        limit,
        seeds,
    })
}

pub(super) fn remap_local_lit(l: Lit, local_to_orig: &[usize]) -> Lit {
    let ov = local_to_orig[lit_var(l)];
    if lit_is_neg(l) {
        lit_neg(lit_pos(ov))
    } else {
        lit_pos(ov)
    }
}

// Both scopes publish to a fresh board in input variable numbering.
// Temporary HBR/C3 edges never enter this list. Count only published pairs
// still present verbatim after reduction, excluding unrelated T0 shortenings.
pub(super) fn finish_fl_local(
    cur: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    bb: Arc<GlobalBlackboard>,
    mut work: Work,
    lbl: String,
    mut stats: FlLocalStats,
    undo: &mut crate::reduce::UndoStack,
    model: &mut Option<Vec<u8>>,
) -> Result<(SeqStepOutcome, FlLocalStats), String> {
    if bb.epoch() == 0 {
        stats.unchanged = true;
        work.tick((cur.input_lits() + cur.num_clauses()).max(1) as u64);
        return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
    }
    let mut published = Vec::new();
    bb.read_bins_since(&mut 0, &mut published);
    stats.published_bins = published.len();
    let (outcome, rstats) = reduce_with_config(cur, &bb, make_reduce_cfg(frame, cfg, "t0")?);
    work += rstats.work;
    let step = match outcome {
        ReduceOutcome::Sat(m) => {
            if !cur.verify_model(&m) {
                return Err("fl-local: invalid T0 witness".into());
            }
            *model = Some(m);
            SeqStepOutcome::Terminal("SAT", work, format!("{lbl}:sat"))
        }
        ReduceOutcome::Unsat => SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
        ReduceOutcome::Reduced(nf, u) => {
            if !published.is_empty() {
                use crate::lit::pack_bin;
                let mut pending: BTreeSet<_> =
                    published.into_iter().map(|(a, b)| pack_bin(a, b)).collect();
                for cid in 0..nf.num_clauses() {
                    if let [a, b] = nf.clause(cid) {
                        stats.materialized_bins += usize::from(pending.remove(&pack_bin(*a, *b)));
                    }
                }
            }
            undo.append(u);
            SeqStepOutcome::Next(nf, work, lbl)
        }
    };
    Ok((step, stats))
}

pub(super) fn run_fl_local(
    cur: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    spec: &FlLocalSpec,
    cached: Option<&adaptive::Cone>,
    undo: &mut crate::reduce::UndoStack,
    model: &mut Option<Vec<u8>>,
) -> Result<(SeqStepOutcome, FlLocalStats), String> {
    let n = cur.num_vars;
    let m = cur.num_clauses();
    let mut work = Work::default();
    let mut stats = FlLocalStats {
        mode: spec.mode.as_str(),
        hops: spec.hops,
        seeds: spec.seeds.len(),
        ..FlLocalStats::default()
    };

    // DIMACS empty clauses live outside the ordinary clause slab.
    if cur.unsat_on_load {
        let label = format!("fl-local:{}:unsat", spec.mode.as_str());
        return Ok((SeqStepOutcome::Terminal("UNSAT", work, label), stats));
    }
    if n == 0 || m < 2 {
        let lbl = format!("fl-local:{}(h={},c=0)", spec.mode.as_str(), spec.hops);
        stats.unchanged = true;
        work.tick((cur.input_lits() + cur.num_clauses()).max(1) as u64);
        return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
    }

    let mut is_unit = vec![false; n + 1];
    for &u in &cur.unit_lits {
        let v = lit_var(u);
        if v <= n {
            is_unit[v] = true;
        }
    }

    work.tick((n + 1 + cur.unit_lits.len()) as u64);
    match spec.mode {
        FlLocalMode::Cands => {
            let (var_dist, _, bin_deg) = flight::neighborhood(cur, spec, &mut work);
            let max_d = spec.hops as u8;
            let mut cands: Vec<usize> = Vec::new();
            let mut cone_vars = 0usize;
            for v in 1..=n {
                if var_dist[v] <= max_d {
                    cone_vars += 1;
                    if !is_unit[v] && bin_deg[v] > 0 {
                        cands.push(v);
                    }
                }
            }
            cands.sort_unstable_by(|&a, &b| {
                var_dist[a]
                    .cmp(&var_dist[b])
                    .then_with(|| bin_deg[b].cmp(&bin_deg[a]))
                    .then_with(|| a.cmp(&b))
            });
            if cands.len() > spec.limit {
                cands.truncate(spec.limit);
            }
            stats.cone_vars = cone_vars;
            stats.cone_clauses = m;
            stats.cands_selected = cands.len();
            let lbl = format!("fl-local:cands(h={},c={})", spec.hops, cands.len());
            if cands.is_empty() {
                stats.unchanged = true;
                work.tick((cur.input_lits() + cur.num_clauses()).max(1) as u64);
                return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
            }

            let bb = Arc::new(GlobalBlackboard::new(n));
            let mut scratch = FlProbeScratch::new(n);
            let res = fl_probe_depth1_with_cands(cur, &bb, &mut scratch, Some(&cands), 40_000);
            work += scratch.work;
            stats.observe(&res);

            if res.unsat || bb.is_unsat() {
                return Ok((
                    SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                    stats,
                ));
            }
            if let Some(m) = res.sat_model.filter(|m| cur.verify_model(m)) {
                *model = Some(m);
                return Ok((
                    SeqStepOutcome::Terminal("SAT", work, format!("{lbl}:sat")),
                    stats,
                ));
            }
            finish_fl_local(cur, frame, cfg, bb, work, lbl, stats, undo, model)
        }
        FlLocalMode::Cone => {
            let built;
            let cone = if let Some(c) = cached {
                c
            } else {
                built = adaptive::Cone::build(cur, spec, &mut work);
                &built
            };
            let (orig_in_cone, cone_clauses) = (&cone.vars, cone.clauses);
            let (var_dist, clause_in_cone) = (&cone.dist, &cone.selected);
            work.tick((n + m + cone.size + 1) as u64);
            let mut orig_to_local = vec![0usize; n + 1];
            let mut local_to_orig = vec![0usize];
            for v in 1..=n {
                if orig_in_cone[v] {
                    orig_to_local[v] = local_to_orig.len();
                    local_to_orig.push(v);
                }
            }
            let k = local_to_orig.len().saturating_sub(1);
            stats.cone_vars = k;
            stats.cone_clauses = cone_clauses;

            let mut lit_slab: Vec<Lit> = Vec::new();
            let mut clause_offs: Vec<u32> = Vec::with_capacity(cone_clauses + 1);
            clause_offs.push(0);
            let mut local_bin_deg = vec![0u32; k + 1];
            let mut cone_scan = 0u64;
            for cid in 0..m {
                if !clause_in_cone[cid] {
                    continue;
                }
                cone_scan += 1;
                let cl = cur.clause(cid);
                if cl.len() < 2 {
                    continue;
                }
                cone_scan += cl.len() as u64;
                for &l in cl {
                    let lv = orig_to_local[lit_var(l)];
                    let ll = if lit_is_neg(l) {
                        lit_neg(lit_pos(lv))
                    } else {
                        lit_pos(lv)
                    };
                    lit_slab.push(ll);
                }
                if cl.len() == 2 {
                    let lv0 = orig_to_local[lit_var(cl[0])];
                    let lv1 = orig_to_local[lit_var(cl[1])];
                    local_bin_deg[lv0] += 1;
                    local_bin_deg[lv1] += 1;
                }
                clause_offs.push(lit_slab.len() as u32);
            }
            work.tick(cone_scan);

            let f_cone = Formula {
                num_vars: k,
                lit_slab,
                clause_offs,
                unit_lits: Vec::new(),
                unsat_on_load: false,
            };
            work.tick((f_cone.input_lits() + f_cone.num_clauses()).max(1) as u64);

            let mut local_cands: Vec<usize> = Vec::new();
            for lv in 1..=k {
                let ov = local_to_orig[lv];
                if !is_unit[ov] && local_bin_deg[lv] > 0 {
                    local_cands.push(lv);
                }
            }
            local_cands.sort_unstable_by(|&a, &b| {
                let oa = local_to_orig[a];
                let ob = local_to_orig[b];
                var_dist[oa]
                    .cmp(&var_dist[ob])
                    .then_with(|| local_bin_deg[b].cmp(&local_bin_deg[a]))
                    .then_with(|| oa.cmp(&ob))
            });
            if local_cands.len() > spec.limit {
                local_cands.truncate(spec.limit);
            }
            stats.cands_selected = local_cands.len();
            let lbl = format!(
                "fl-local:cone(h={},v={},m={},c={})",
                spec.hops,
                k,
                f_cone.num_clauses(),
                local_cands.len()
            );
            if k == 0 || f_cone.num_clauses() < 2 || local_cands.is_empty() {
                stats.unchanged = true;
                work.tick((cur.input_lits() + cur.num_clauses()).max(1) as u64);
                return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
            }

            let bb_cone = GlobalBlackboard::new(k);
            let mut scratch = FlProbeScratch::new(k);
            let res = fl_probe_depth1_with_cands(
                &f_cone,
                &bb_cone,
                &mut scratch,
                Some(&local_cands),
                40_000,
            );
            work += scratch.work;
            stats.observe(&res);

            // Soundness: C_local \subseteq F, so UNSAT on f_cone proves F is UNSAT.
            // Conversely, SAT on f_cone does NOT prove F is SAT, so ignore res.sat_model.
            if res.unsat || bb_cone.is_unsat() {
                return Ok((
                    SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                    stats,
                ));
            }
            if bb_cone.epoch() == 0 {
                stats.unchanged = true;
                work.tick((cur.input_lits() + cur.num_clauses()).max(1) as u64);
                return Ok((SeqStepOutcome::Next(cur.clone(), work, lbl), stats));
            }

            let bb_main = Arc::new(GlobalBlackboard::new(n));
            let mut u_cur = 0usize;
            let mut units_buf = Vec::new();
            bb_cone.read_units_since(&mut u_cur, &mut units_buf);
            work.tick(units_buf.len() as u64);
            for &lu in &units_buf {
                if bb_main.publish_unit(remap_local_lit(lu, &local_to_orig))
                    == PublishRes::GlobalUnsat
                {
                    return Ok((
                        SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                        stats,
                    ));
                }
            }
            let mut e_cur = 0usize;
            let mut equivs_buf = Vec::new();
            bb_cone.read_equivs_since(&mut e_cur, &mut equivs_buf);
            work.tick(equivs_buf.len() as u64);
            for &(la, lb) in &equivs_buf {
                if bb_main.publish_equiv(
                    remap_local_lit(la, &local_to_orig),
                    remap_local_lit(lb, &local_to_orig),
                ) == PublishRes::GlobalUnsat
                {
                    return Ok((
                        SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                        stats,
                    ));
                }
            }
            let mut b_cur = 0usize;
            let mut bins_buf = Vec::new();
            bb_cone.read_bins_since(&mut b_cur, &mut bins_buf);
            work.tick(bins_buf.len() as u64);
            for &(la, lb) in &bins_buf {
                if bb_main.publish_bin(
                    remap_local_lit(la, &local_to_orig),
                    remap_local_lit(lb, &local_to_orig),
                ) == PublishRes::GlobalUnsat
                {
                    return Ok((
                        SeqStepOutcome::Terminal("UNSAT", work, format!("{lbl}:unsat")),
                        stats,
                    ));
                }
            }

            finish_fl_local(cur, frame, cfg, bb_main, work, lbl, stats, undo, model)
        }
    }
}

/// A missing transformation target is recoverable only when identified by its producer.
pub(super) enum SeqFailure {
    NoMatch(String),
    Hard(String),
}

impl From<SeqFailure> for StepError {
    fn from(failure: SeqFailure) -> Self {
        match failure {
            SeqFailure::NoMatch(detail) => Self::Target("no_match", detail),
            SeqFailure::Hard(detail) => Self::Fatal(detail),
        }
    }
}

#[cfg(test)]
mod failure_tests {
    use super::*;

    #[test]
    fn classification_does_not_depend_on_diagnostic_text() {
        assert!(matches!(
            StepError::from(SeqFailure::NoMatch("unrelated".into())),
            StepError::Target("no_match", _)
        ));
        assert!(matches!(
            StepError::from(SeqFailure::Hard("no complete; no clause".into())),
            StepError::Fatal(_)
        ));
    }
}

pub(super) fn apply_seq_step(
    meter: &mut Work,
    cur: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    op: &str,
    rest: &str,
    undo: &mut crate::reduce::UndoStack,
    model: &mut Option<Vec<u8>>,
    probe: &mut Option<FlLocalStats>,
    local: Option<&FlLocalSpec>,
    cached: Option<&adaptive::Cone>,
) -> Result<SeqStepOutcome, SeqFailure> {
    if matches!(op, "def-or" | "def-or1" | "bva") {
        let lits = parse_lits_in_range(rest, cur.num_vars).map_err(SeqFailure::Hard)?;
        let vars: std::collections::BTreeSet<_> = lits.iter().map(|&l| lit_var(l)).collect();
        if (op == "bva" && lits.len() < 2)
            || (op != "bva" && lits.len() != 2)
            || vars.len() != lits.len()
        {
            return Err(SeqFailure::Hard(format!(
                "Usage in seq: {op} <distinct literals>"
            )));
        }
        if cur.unsat_on_load {
            return Err(SeqFailure::Hard(format!(
                "{op} cannot transform an unsatisfiable loaded formula"
            )));
        }
        let (nf, label) = if op == "bva" {
            let Some((nf, z, matched, q)) = crate::pilot_ops::metered_define_bva(cur, &lits, meter)
            else {
                return Err(SeqFailure::NoMatch("bva found no complete biclique".into()));
            };
            (nf, format!("bva:z{z}({matched}->{})", lits.len() + q))
        } else {
            let result = if op == "def-or1" {
                define_or_onesided(cur, lits[0], lits[1])
            } else {
                define_or(cur, lits[0], lits[1])
            };
            let (nf, z, rewritten) = result
                .ok_or_else(|| SeqFailure::Hard(format!("{op} failed on current formula")))?;
            if rewritten == 0 {
                return Err(SeqFailure::NoMatch(format!(
                    "{op} found no clause containing both literals"
                )));
            }
            (nf, format!("{op}:z{z}(rew={rewritten})"))
        };
        let work = transform_work(cur, Some(&nf));
        return Ok(SeqStepOutcome::Next(nf, work, label));
    }
    apply_seq_step_legacy(
        meter, cur, frame, cfg, op, rest, undo, model, probe, local, cached,
    )
    .map_err(SeqFailure::Hard)
}

fn apply_seq_step_legacy(
    meter: &mut Work,
    cur: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    op: &str,
    rest: &str,
    undo: &mut crate::reduce::UndoStack,
    model: &mut Option<Vec<u8>>,
    probe: &mut Option<FlLocalStats>,
    local: Option<&FlLocalSpec>,
    cached: Option<&adaptive::Cone>,
) -> Result<SeqStepOutcome, String> {
    match op {
        "sym-break" => symmetry::apply(cur, rest),
        "def-and" => {
            let lits = parse_lits_in_range(rest, cur.num_vars)?;
            if lits.len() != 2 || lit_var(lits[0]) == lit_var(lits[1]) {
                return Err("Usage in seq: def-and <l1> <l2> (two distinct vars)".into());
            }
            let (nf, z, rew) = define_and(cur, lits[0], lits[1])
                .ok_or_else(|| "def-and failed on current formula".to_string())?;
            let w = transform_work(cur, Some(&nf));
            Ok(SeqStepOutcome::Next(nf, w, format!("def-and:z{z}(rew={rew})")))
        }
        "def-xor" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.len() != 2 {
                return Err("Usage in seq: def-xor <v1> <v2>".to_string());
            }
            let v1 = toks[0].parse::<usize>().map_err(|_| "Invalid var in def-xor".to_string())?;
            let v2 = toks[1].parse::<usize>().map_err(|_| "Invalid var in def-xor".to_string())?;
            if v1 == 0 || v2 == 0 || v1 > cur.num_vars || v2 > cur.num_vars || v1 == v2 {
                return Err(format!("def-xor vars must be distinct in 1..={}", cur.num_vars));
            }
            match define_xor2(cur, v1, v2) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("def-xor({v1},{v2}):unsat"))),
                Some((nf, z, pairs)) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("def-xor:z{z}(pairs={pairs})")))
                }
            }
        }
        "def-ite" => {
            let lits = parse_lits_in_range(rest, cur.num_vars)?;
            if lits.len() != 3
                || lit_var(lits[0]) == lit_var(lits[1])
                || lit_var(lits[0]) == lit_var(lits[2])
                || lit_var(lits[1]) == lit_var(lits[2])
            {
                return Err("Usage in seq: def-ite <c> <t> <e> (three distinct vars)".to_string());
            }
            match crate::pilot_ops::metered_define_ite(cur, lits[0], lits[1], lits[2],meter) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "def-ite:unsat".to_string())),
                Some((nf, z, pairs)) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("def-ite:z{z}(pairs={pairs})")))
                }
            }
        }
        "add-clause" => {
            let (req_rup, lit_str) = parse_rup_flag(rest);
            let lits = parse_lits_in_range(lit_str, cur.num_vars)?;
            let (nf_opt, rup) = add_lemma_clause(cur, &lits, req_rup)?;
            match nf_opt {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", rup.move_work(cur, None), format!("add-clause:{}:unsat", rup.status.as_str()))),
                Some(nf) => {
                    let w = rup.move_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("add-clause{}({})", format_cube(&lits), rup.status.as_str())))
                }
            }
        }
        "res-pair" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.len() != 2 {
                return Err("Usage in seq: res-pair <cid1> <cid2>".to_string());
            }
            let c1 = toks[0].parse::<usize>().map_err(|_| "Invalid cid1 in res-pair".to_string())?;
            let c2 = toks[1].parse::<usize>().map_err(|_| "Invalid cid2 in res-pair".to_string())?;
            match crate::pilot_ops::metered_resolve_clause_pair(cur, c1, c2, meter)? {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("res-pair({c1},{c2}):unsat"))),
                Some((nf, pv, _, _)) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("res-pair({c1},{c2}:v{pv})")))
                }
            }
        }
        "hbr" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.is_empty() || toks[0].eq_ignore_ascii_case("all") {
                let limit = toks.get(1).and_then(|s| s.parse::<usize>().ok()).unwrap_or(256);
                match crate::pilot_ops::metered_apply_hbr_all(cur, limit,meter) {
                    None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "hbr:all:unsat".to_string())),
                    Some((nf, ab, au)) => {
                        let w = transform_work(cur, Some(&nf));
                        Ok(SeqStepOutcome::Next(nf, w, format!("hbr:all(+{ab}b,+{au}u)")))
                    }
                }
            } else {
                let lits = parse_lits_in_range(rest, cur.num_vars)?;
                if lits.len() != 2 {
                    return Err("Usage in seq: hbr [<l1> <l2> | all [limit]]".to_string());
                }
                match crate::pilot_ops::metered_apply_hbr_pair(cur, lits[0], lits[1], meter)? {
                    None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "hbr:unsat".to_string())),
                    Some((nf, ab, au)) => {
                        let w = transform_work(cur, Some(&nf));
                        Ok(SeqStepOutcome::Next(nf, w, format!("hbr(+{ab}b,+{au}u)")))
                    }
                }
            }
        }
        "bridge" => {
            let lits = parse_lits_in_range(rest, cur.num_vars)?;
            if lits.len() != 2 {
                return Err("Usage in seq: bridge <l1> <l2>".to_string());
            }
            match crate::pilot_ops::metered_apply_bridge(cur, lits[0], lits[1], meter)? {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), "bridge:unsat".to_string())),
                Some(BridgeResult::Hbr { formula, added_bins, added_units, .. }) => {
                    let w = transform_work(cur, Some(&formula));
                    Ok(SeqStepOutcome::Next(formula, w, format!("bridge:hbr(+{added_bins}b,+{added_units}u)")))
                }
                Some(BridgeResult::Factorized { formula, z, rewritten, .. }) => {
                    let w = transform_work(cur, Some(&formula));
                    Ok(SeqStepOutcome::Next(formula, w, format!("bridge:z{z}(rew={rewritten})")))
                }
            }
        }
        "del-clause" => {
            let (req_rup, cid_str) = parse_rup_flag(rest);
            let cid = cid_str.parse::<usize>().map_err(|_| "Usage in seq: del-clause [--rup] <cid>".to_string())?;
            let (nf, _, rup) = delete_clause(cur, cid, req_rup)?;
            let w = rup.move_work(cur, Some(&nf));
            Ok(SeqStepOutcome::Next(nf, w, format!("del-clause({cid}:{})", rup.status.as_str())))
        }
        "assume" => {
            let lits = parse_lits_in_range(rest,cur.num_vars)?;
            for &l in &lits { undo.push(crate::reduce::UndoOp::SetLit(l)); }
            match restrict_formula_lits(cur, &lits) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("assume{}:unsat", format_cube(&lits)))),
                Some(nf) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("assume{}", format_cube(&lits))))
                }
            }
        }
        "subst" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.len() != 2 {
                return Err("Usage in seq: subst <v> <lit>".to_string());
            }
            let v = toks[0].parse::<usize>().map_err(|_| "Invalid var in subst".to_string())?;
            let dlit = toks[1].parse::<i32>().map_err(|_| "Invalid lit in subst".to_string())?;
            if dlit == 0 {
                return Err("subst literal cannot be 0".to_string());
            }
            let lit = lit_from_dimacs(dlit);
            if v == 0 || v > cur.num_vars || lit_var(lit) == 0 || lit_var(lit) > cur.num_vars {
                return Err(format!("subst args out of range 1..={}", cur.num_vars));
            }
            if v == lit_var(lit) {
                return Err("subst requires distinct variables".to_string());
            }
            undo.push(crate::reduce::UndoOp::CopyEquiv { var: v, rep: lit });
            match substitute_equiv(cur, lit_var(lit), v, lit_is_neg(lit)) {
                None => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("subst({v}:={dlit}):unsat"))),
                Some(nf) => {
                    let w = transform_work(cur, Some(&nf));
                    Ok(SeqStepOutcome::Next(nf, w, format!("subst({v}:={dlit})")))
                }
            }
        }
        "resolve" => {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            if toks.is_empty() || toks.len() > 2 {
                return Err("Usage in seq: resolve <v> [max_res]".to_string());
            }
            let v = toks[0].parse::<usize>().map_err(|_| "Invalid var in resolve".to_string())?;
            let max_res = if toks.len() == 2 {
                toks[1].parse::<usize>().map_err(|_| "Invalid max_res in resolve".to_string())?
            } else {
                2048
            };
            if v == 0 || v > cur.num_vars {
                return Err(format!("resolve var must be in 1..={}", cur.num_vars));
            }
            match crate::rfs::metered_resolve_var(cur, v, max_res,meter) {
                Err(e) => Err(e),
                Ok(None) => Ok(SeqStepOutcome::Terminal("UNSAT", transform_work(cur, None), format!("resolve({v}):unsat"))),
                Ok(Some((nf, res_cnt, _))) => {
                    let w = transform_work(cur, Some(&nf));
                    let mut pos_clauses=Vec::new();
                    let mut view=crate::lit::MeteredFormula::new(cur,meter);
                    for i in 0..cur.num_clauses(){
                        let mut clause=view.scan_clause(i);
                        if clause.iter().any(|l|l==lit_pos(v)){
                            pos_clauses.push(clause.iter().filter(|&l|l!=lit_pos(v)).collect());
                        }
                    }
                    undo.push(crate::reduce::UndoOp::ElimVar { var: v, pos_clauses });
                    Ok(SeqStepOutcome::Next(nf, w, format!("resolve({v},res={res_cnt})")))
                }
            }
        }
        "pass" => {
            let pass_name = rest.to_ascii_lowercase();
            let rcfg = make_reduce_cfg(frame, cfg, &pass_name)?;
            let bb = Arc::new(GlobalBlackboard::new(cur.num_vars));
            let _native = trace::native_scope(pass_name=="t0");
            let (out_res, rstats) = reduce_with_config(cur, &bb, rcfg);
            let work = rstats.work;
            match out_res {
                ReduceOutcome::Sat(m) => { *model = Some(m); Ok(SeqStepOutcome::Terminal("SAT", work, format!("pass:{pass_name}"))) },
                ReduceOutcome::Unsat => Ok(SeqStepOutcome::Terminal("UNSAT", work, format!("pass:{pass_name}"))),
                ReduceOutcome::Reduced(nf, u) => { undo.append(u); Ok(SeqStepOutcome::Next(nf, work, format!("pass:{pass_name}"))) },
            }
        }
        "fl-local" => {
            let spec = local.ok_or("Missing probe specification")?;
            let (outcome, stats) = run_fl_local(cur, frame, cfg, spec, cached, undo, model)?;
            *probe = Some(stats);
            Ok(outcome)
        }
        other => Err(format!(
            "Unsupported step '{other}' in seq (supported: sym-break, def-or, def-or1, def-and, def-xor, def-ite, bva, add-clause, res-pair, hbr, bridge, del-clause, assume, subst, resolve, pass, fl-local)"
        )),
    }
}

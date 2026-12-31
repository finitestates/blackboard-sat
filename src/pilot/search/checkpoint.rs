//! Versioned, dependency-free Solo checkpoints. Serialize counters and a spine
//! of decisions, never unchecked Formula objects. Rebuild only the active path.
use super::*;
use std::fmt::Write as _;
use std::io::Read;
// The decode pool is separate from saved execution limits. Debit collection
// headers before reading entries and wire strings before copying them.
struct Lines<'a> {
    input: std::str::Lines<'a>,
    remaining: usize,
    slots: usize,
}
impl<'a> Lines<'a> {
    fn next(&mut self) -> Option<&'a str> {
        self.input.next()
    }
    fn take(&mut self, n: usize) -> Result<()> {
        self.remaining = self.remaining.checked_sub(n).ok_or_else(|| {
            format!(
                "Checkpoint storage requested {n} bytes, available {}",
                self.remaining
            )
        })?;
        Ok(())
    }
}
impl Disk for String {
    fn put(&self, out: &mut String) {
        out.push_str(self);
        out.push('\n')
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let s = l.next().ok_or("Truncated checkpoint")?;
        l.take(s.len())?;
        let mut result = String::new();
        result
            .try_reserve_exact(s.len())
            .map_err(|_| "Checkpoint string allocation failed")?;
        result.push_str(s);
        Ok(result)
    }
}

type Result<T> = std::result::Result<T, String>;
const VERSION: &str = "Pilot-v48-fuel-v2";
const MAX: u64 = 64 * 1024 * 1024;

trait Disk: Sized {
    fn put(&self, s: &mut String);
    fn get(lines: &mut Lines<'_>) -> Result<Self>;
}
macro_rules! scalar {
    ($($t:ty),*)=>{$(
        impl Disk for $t{
            fn put(&self,s:&mut String){writeln!(s,"{self}").unwrap();}
            fn get(l:&mut Lines<'_>)->Result<Self>{l.next().ok_or("Truncated checkpoint")?.parse().map_err(|_|"Invalid checkpoint field".into())}
        }
    )*}
}
scalar!(i64, bool, u8, u32, u64, u128, usize, f64);
// Share the frozen hook call between siblings without changing its wire representation.
impl Disk for Arc<str> {
    fn put(&self, s: &mut String) {
        s.push_str(self);
        s.push('\n')
    }
    fn get(lines: &mut Lines<'_>) -> Result<Self> {
        let value = lines.next().ok_or("Truncated hook capture")?;
        if value.len() > 8_388_608 {
            return Err("Invalid hook capture length".into());
        }
        lines.take(value.len())?;
        Ok(Arc::from(value))
    }
}
impl<T: Disk> Disk for Option<T> {
    fn put(&self, s: &mut String) {
        self.is_some().put(s);
        if let Some(v) = self {
            v.put(s)
        }
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        bool::get(l)?.then(|| T::get(l)).transpose()
    }
}
impl<T: Disk> Disk for Vec<T> {
    fn put(&self, s: &mut String) {
        self.len().put(s);
        for x in self {
            x.put(s)
        }
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let mut v = vec![];
        let count = usize::get(l)?;
        if count > MAX as usize {
            return Err("Invalid checkpoint count".into());
        }
        l.take(count.saturating_mul(32))?;
        for _ in 0..count {
            v.try_reserve(1)
                .map_err(|_| "Checkpoint allocation failed")?;
            v.push(T::get(l)?);
        }
        Ok(v)
    }
}
impl<K: Ord + Disk, V: Disk> Disk for BTreeMap<K, V> {
    fn put(&self, s: &mut String) {
        self.len().put(s);
        for (k, v) in self {
            k.put(s);
            v.put(s);
        }
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let mut v = Self::new();
        let count = usize::get(l)?;
        if count > MAX as usize / 2 {
            return Err("Invalid checkpoint map count".into());
        }
        l.take(count.saturating_mul(128))?;
        for _ in 0..count {
            if v.insert(K::get(l)?, V::get(l)?).is_some() {
                return Err("Duplicate checkpoint key".into());
            }
        }
        Ok(v)
    }
}
impl Disk for [u64; 3] {
    fn put(&self, s: &mut String) {
        for x in self {
            x.put(s)
        }
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        Ok([u64::get(l)?, u64::get(l)?, u64::get(l)?])
    }
}
impl Disk for BranchStep {
    fn put(&self, s: &mut String) {
        match self {
            Self::Lit(l) => {
                0u8.put(s);
                l.put(s);
            }
            Self::Eq { v1, v2, neg } => {
                1u8.put(s);
                v1.put(s);
                v2.put(s);
                neg.put(s);
            }
            Self::Xor { vars, odd } => {
                2u8.put(s);
                vars.put(s);
                odd.put(s);
            }
            Self::Clause { lits, add_clause } => {
                3u8.put(s);
                lits.put(s);
                add_clause.put(s);
            }
            Self::Prefix(_, i) => {
                6u8.put(s);
                i.put(s);
            }
            Self::Cube(lits) => {
                4u8.put(s);
                lits.put(s);
            }
            Self::Component { index, total } => {
                5u8.put(s);
                index.put(s);
                total.put(s);
            }
        }
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        match u8::get(l)? {
            0 => Ok(Self::Lit(Lit::get(l)?)),
            1 => Ok(Self::Eq {
                v1: usize::get(l)?,
                v2: usize::get(l)?,
                neg: bool::get(l)?,
            }),
            2 => Ok(Self::Xor {
                vars: Vec::get(l)?,
                odd: bool::get(l)?,
            }),
            3 => Ok(Self::Clause {
                lits: Vec::get(l)?,
                add_clause: bool::get(l)?,
            }),
            6 => Ok(Self::Prefix(Default::default(), usize::get(l)?)),
            4 => Ok(Self::Cube(Vec::get(l)?)),
            5 => Ok(Self::Component {
                index: usize::get(l)?,
                total: usize::get(l)?,
            }),
            _ => Err("Invalid checkpoint branch".into()),
        }
    }
}
impl Disk for BranchRow {
    fn put(&self, s: &mut String) {
        self.0.put(s);
        self.1.put(s);
        self.2.put(s);
        self.3.put(s);
        self.4.put(s);
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        Ok((
            Disk::get(l)?,
            Disk::get(l)?,
            Disk::get(l)?,
            Disk::get(l)?,
            Disk::get(l)?,
        ))
    }
}
impl Disk for &'static str {
    fn put(&self, s: &mut String) {
        self.to_string().put(s)
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        match l.next() {
            Some("no_finish") => Ok("no_finish"),
            Some("eval_var_boundary") => Ok("eval_var_boundary"),
            _ => Err("Invalid boundary".into()),
        }
    }
}
macro_rules! fields {
    ($t:ty,$($field:ident),+)=>{impl Disk for $t{
        fn put(&self,s:&mut String){$(self.$field.put(s);)+}
        fn get(l:&mut Lines<'_>)->Result<Self>{
            let mut val=Self::default();
            $(val.$field=Disk::get(l)?;)+
            Ok(val)
        }
    }}
}
fields!(Work, ticks);
fields!(
    crate::rfs::LeafStats,
    calls,
    sat,
    tiers,
    possible_blocks,
    tested_blocks,
    sieved_blocks,
    top_visited,
    mid_survivors,
    partition_checks,
    clause_checks,
    mask_unions,
    intersections,
    early_breaks,
    work,
    legacy
);
impl Disk for memory::Decision {
    fn put(&self, s: &mut String) {
        self.kind.put(s);
        self.cube.as_ref().put(s);
        self.ids.as_ref().put(s)
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        Ok(Self {
            kind: u8::get(l)?,
            cube: Arc::new(Vec::get(l)?),
            ids: Arc::new(Vec::get(l)?),
        })
    }
}
fields!(
    memory::Child,
    work,
    decision,
    solver_cost,
    selector_cost,
    leaf_cost,
    scc_cost,
    equivs,
    splits,
    leaf_calls,
    cost,
    removed,
    conflict,
    nodes,
    imbalance,
    depth,
    lit
);
fields!(Visit, before, path, trail, lit, cost, nodes, open, satisfied, removed, imbalance, after);
impl Disk for memory::Bank {
    fn put(&self, s: &mut String) {
        self.as_ref().put(s)
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let n = usize::get(l)?;
        if n > 65_536 {
            return Err("Invalid register count".into());
        }
        reserve_slots(n, l.slots)?;
        l.take(n * 128)?;
        let mut b = BTreeMap::new();
        for _ in 0..n {
            let key = String::get(l)?;
            memory::key(&format!("path.{key}"))?;
            if b.insert(key, i64::get(l)?).is_some() {
                return Err("Duplicate register".into());
            }
        }
        Ok(Arc::new(b))
    }
}
impl Disk for memory::TrailLits {
    fn put(&self, s: &mut String) {
        self.as_ref().put(s)
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let n = usize::get(l)?;
        if n > 4096 {
            return Err("Invalid trail depth".into());
        }
        l.take(n * 8)?;
        let mut v = Vec::new();
        v.try_reserve_exact(n)
            .map_err(|_| "Checkpoint trail allocation failed")?;
        for _ in 0..n {
            v.push(i64::get(l)?);
        }
        Ok(Arc::new(v))
    }
}
impl Disk for memory::Memory {
    fn put(&self, s: &mut String) {
        self.path.put(s);
        self.search.put(s);
        self.tables.len().put(s);
        for (name, vec) in &self.tables {
            name.put(s);
            vec.as_ref().put(s);
        }
        self.trail.put(s);
        self.frames.put(s);
        self.child.put(s);
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let path = memory::Bank::get(l)?;
        let search = memory::Bank::get(l)?;
        let n = usize::get(l)?;
        if n > memory::MAX_TABLES {
            return Err("Invalid table count".into());
        }
        let mut held = path.len() + search.len() + n;
        reserve_slots(held, l.slots)?;
        let mut tables = BTreeMap::new();
        for _ in 0..n {
            let name = String::get(l)?;
            memory::table_name(&name)?;
            let len = usize::get(l)?;
            if len > memory::MAX_ARRAY_LEN {
                return Err("Invalid table length".into());
            }
            held += memory::array_slots(len);
            reserve_slots(held, l.slots)?;
            l.take(len * 8)?;
            let mut v = Vec::new();
            v.try_reserve_exact(len)
                .map_err(|_| "Checkpoint table allocation failed")?;
            for _ in 0..len {
                v.push(i64::get(l)?);
            }
            if tables.insert(name, Arc::new(v)).is_some() {
                return Err("Duplicate table".into());
            }
        }
        let trail = memory::TrailLits::get(l)?;
        let frames = Vec::get(l)?;
        let child = memory::Child::get(l)?;
        Ok(Self {
            path,
            search,
            tables,
            frames,
            trail,
            child,
        })
    }
}
fields!(adaptive::Sample, conflicts, forced, cost, removed);
impl Disk for adaptive::Window {
    fn put(&self, s: &mut String) {
        self.0.put(s);
        self.1.put(s);
    }
    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let n = usize::get(l)?;
        if n > 32 {
            return Err("Invalid probe history".into());
        }
        let mut samples = Vec::with_capacity(32);
        for _ in 0..n {
            samples.push(adaptive::Sample::get(l)?);
        }
        let next = usize::get(l)?;
        if next >= 32 || (n < 32 && next != 0) {
            return Err("Invalid probe cursor".into());
        }
        Ok(Self(Arc::new(samples), next))
    }
}
fields!(
    History,
    memory,
    graph_node,
    graph_cost,
    scc_history,
    counts,
    limits,
    solver_limit,
    probes,
    work,
    selectors,
    nodes,
    bits,
    samples
);
fields!(
    FrontierSummary,
    completed,
    siblings,
    depth,
    min_vars,
    max_vars,
    unknown,
    coverage
);
// The flight layout reserves one empty selector field.
impl Disk for FlightLimits {
    fn put(&self, s: &mut String) {
        self.control.put(s);
        self.compute.put(s);
        self.sample.put(s);
        self.max_depth.put(s);
        None::<u64>.put(s);
        self.total.put(s);
    }

    fn get(l: &mut Lines<'_>) -> Result<Self> {
        let control = Disk::get(l)?;
        let compute = Disk::get(l)?;
        let sample = Disk::get(l)?;
        let max_depth = Disk::get(l)?;
        let selector: Option<u64> = Disk::get(l)?;
        let total: Option<u64> = Disk::get(l)?;
        Ok(Self {
            control,
            compute,
            sample,
            max_depth,
            total: selector.into_iter().chain(total).min(),
        })
    }
}
fields!(SubtreeFlags, has_xor, has_amo, low_structure);
fields!(
    ResidualSummary,
    vars,
    clauses,
    lits,
    bins,
    max_len,
    depth,
    cost
);
fields!(
    Depth, weight, profile, owner, split_name, nodes, splits, conflicts, sat, unsat, t0_sat,
    t0_unsat, removed, leaves, pairs, imbalance, first_size
);
fields!(flight::Counter, calls, cost, hits, misses);
fields!(
    flight::Profile,
    control_used,
    compute_used,
    metered,
    billed,
    rows,
    invocations,
    probes,
    last_cost,
    last
);
fields!(Branch, step, cost, nodes, splits, sat, incomplete);
fields!(
    Score,
    leaf,
    nodes,
    splits,
    opening,
    downstream,
    sat,
    incomplete,
    stop_reason,
    open_branches,
    residual,
    partial_cover,
    all_branches,
    branches
);
fields!(
    AndGroup,
    compact,
    depth,
    stack_base,
    remaining,
    cur_comp,
    open_before,
    comp_vars,
    merged_model
);
// The stack is rebuilt separately. A live frontier has no nested paused search.
fields!(
    Search,
    scc_cost,
    equivs,
    leaf_cost,
    memory,
    visits,
    and_stack,
    restarts,
    root_prior,
    graph_node,
    graph_cost,
    scc_history,
    counts,
    last,
    last_cost,
    last_depth,
    completed,
    covered,
    min_vars,
    sampled_bucket,
    score,
    selector_ns,
    selector_cost,
    policy_nodes,
    policy_splits,
    leaf_calls,
    native_calls,
    max_depth,
    witness,
    depths,
    branch,
    probes,
    recent,
    samples
);

impl Search {
    fn save_path(&self, s: &mut String) {
        self.put(s);
        self.stack.len().put(s);
        for edge in &self.stack {
            edge.depth.put(s);
            edge.step.put(s);
            edge.ready.is_some().put(s);
        }
        let mut trail = &self.stack.last().unwrap().trail;
        let mut path = Vec::new();
        while let Some((parent, step)) = &trail.previous {
            path.push((step.clone(), trail.prior.clone()));
            trail = parent;
        }
        for (step, h) in path.into_iter().rev() {
            step.put(s);
            h.put(s);
        }
    }

    fn restore(
        l: &mut Lines<'_>,
        frame: &PilotFrame,
        cfg: &PilotConfig,
        macros: &Macros,
        root: &Program,
    ) -> Result<Self> {
        let mut search = Self::get(l)?;
        let n = usize::get(l)?;
        if n == 0 || n > 1_000_000 || search.native_calls != 0 || search.samples > 32 {
            return Err("Invalid frontier".into());
        }
        if search.memory.frames.len() != search.visits.len() {
            return Err("Inconsistent decision depth".into());
        }
        reserve_slots(n + search.memory.slots(), cfg.live_slots)?;
        let mut edges = Vec::new();
        l.take(n * 128)?;
        edges
            .try_reserve_exact(n)
            .map_err(|_| "Checkpoint frontier allocation failed")?;
        for _ in 0..n {
            edges.push((usize::get(l)?, BranchStep::get(l)?, bool::get(l)?));
        }
        let depth = edges.last().unwrap().0;
        if search.visits.len() != depth.saturating_sub(1) + usize::from(edges.last().unwrap().2) {
            return Err("Invalid pending child feedback".into());
        }
        if depth == 0 || depth > cfg.flight.max_depth {
            return Err("Invalid checkpoint depth".into());
        }
        let mut edges = edges.into_iter().peekable();
        let mut p = if let Some(rp) = search.root_prior.clone() {
            let mut orig = cfg.clone();
            orig.flight = rp.limits;
            Program::run_with_prior(frame, &orig, macros, &root.source, rp.solver_limit, rp)?
        } else {
            root.clone()
        };
        let mut trail = Arc::new(Trail {
            prior: Default::default(),
            previous: None,
            undo: std::mem::take(&mut p.undo),
            retained: p.undo_slots,
        });
        let mut trail_lits: Vec<i64> = Vec::new();
        for d in 1..=depth {
            let cur_trail: memory::TrailLits = Arc::new(trail_lits.clone());
            if let Some(v) = search.visits.get(d - 1) {
                if v.path != p.memory.path || v.after != p.after || v.trail != cur_trail {
                    return Err("Inconsistent saved hook or path state".into());
                }
            }
            let split = p.branch.clone().ok_or("Missing checkpoint decision")?;
            let children = split.children();
            if d == 1 {
                if let Some(Branch {
                    step: step @ BranchStep::Prefix(..),
                    ..
                }) = &mut search.branch
                {
                    let BranchStep::Prefix(_, index) = step else {
                        unreachable!()
                    };
                    let Some(restored @ BranchStep::Prefix(..)) = children.get(*index) else {
                        return Err("Invalid root cube index".into());
                    };
                    *step = restored.clone();
                }
            }
            let apply = |step: &BranchStep, f: &Formula| match split.component(step) {
                Some(part) => Ok(Some((*part).clone())),
                None => step.apply(f),
            };
            let formula = Arc::new(p.formula);
            let mut pending = children.iter().rev();
            // Prefix payloads are rebuilt from the validated split, never from disk.
            let mut checked = |saved: BranchStep| -> Result<BranchStep> {
                let step = pending.next().ok_or("Missing branch")?;
                match (step, &saved) {
                    (BranchStep::Prefix(_, i), BranchStep::Prefix(_, j)) if i == j => (),
                    _ if step == &saved => (),
                    _ => return Err("Invalid pending branch".into()),
                }
                Ok(step.clone())
            };
            while edges.peek().is_some_and(|e| e.0 == d) {
                let (_, step, ready) = edges.next().unwrap();
                let step = checked(step)?;
                let ready = if ready {
                    Some(apply(&step, &formula)?.ok_or("Invalid pending restriction")?)
                } else {
                    None
                };
                search.stack.push(Edge {
                    component: split.component(&step),
                    path: p.memory.path.clone(),
                    trail_lits: cur_trail.clone(),
                    after: p.after.clone(),
                    parent: formula.clone(),
                    trail: trail.clone(),
                    step,
                    policy: p.recurse.clone(),
                    depth: d,
                    ready,
                });
            }
            if d == depth {
                break;
            }
            let step = BranchStep::get(l)?;
            let step = checked(step)?;
            trail_lits.push(step.decision_lit());
            let prior = History::get(l)?;
            if prior.memory.trail.as_ref() != &trail_lits {
                return Err("Invalid checkpoint trail".into());
            }
            let child = PilotFrame {
                formula: apply(&step, &formula)?.ok_or("Invalid decision")?,
                depth: frame.depth + d,
                subtree_flags: frame.subtree_flags,
                label: String::new(),
                work: Work::default(),
                siblings: Siblings::Empty,
                explored_siblings: vec![],
            };
            let mut original = cfg.clone();
            original.flight = prior.limits;
            p = Program::run_with_prior(
                &child,
                &original,
                macros,
                policy_source(
                    p.recurse.as_deref().ok_or("Missing recursive policy")?,
                    &root.source,
                ),
                prior.solver_limit,
                prior.clone(),
            )?;
            let retained = trail.retained + trail.prior.memory.slots() + p.undo_slots;
            trail = Arc::new(Trail {
                retained,
                prior,
                previous: Some((trail, step)),
                undo: std::mem::take(&mut p.undo),
            });
        }
        if search.stack.len() != n {
            return Err("Unordered checkpoint".into());
        }
        reserve_slots(
            search.frontier_slots() + search.memory.slots() + trail.retained,
            cfg.live_slots,
        )?;
        Ok(search)
    }
}
impl Checkpoint {
    pub(in crate::pilot) fn save(&self, path: &str) -> Result<()> {
        let mut text = String::new();
        let s = &mut text;
        let cfg = &self.config;
        VERSION.to_string().put(s);
        cfg.hook_fuel.put(s);
        cfg.live_slots.put(s);
        "and-feedback-2".to_string().put(s);
        self.initial.put(s);
        self.hash.put(s);
        self.flags.put(s);
        self.depth.put(s);
        self.summary.put(s);
        self.cost.put(s);
        self.selectors.put(s);
        self.wall_ns.put(s);
        self.replay.put(s);
        self.selector_ns.put(s);
        self.solver_budget.put(s);
        // The existing dictionary encoding accepts strings outside the macro
        // signature grammar. Old checkpoints simply have no function entries.
        let mut definitions = self.macros.definitions.clone();
        for (name, def) in &self.macros.fns {
            definitions.insert(format!("fn {name}"), def.source.clone());
        }
        definitions.put(s);
        self.body.put(s);
        let c = &self.config;
        c.flight.put(s);
        c.eval_all_branches.put(s);
        c.leaf_limit.put(s);
        c.root_leaf.put(s);
        c.fl_fss_reach.put(s);
        c.fl_fss_metric.as_str().to_string().put(s);
        c.profile_mode.as_str().to_string().put(s);
        c.ladder.map(|v| v.to_spec_string()).put(s);
        self.frontier.is_some().put(s);
        if let Some(f) = &self.frontier {
            let root = self.root.as_ref().ok_or("Missing checkpoint opening")?;
            root.limits.put(s);
            root.solver_limit.put(s);
            f.save_path(s);
        }
        if text.len() as u64 + 32 > MAX {
            return Err("Checkpoint exceeds 64 MiB".into());
        }
        let mut bytes = text.into_bytes();
        bytes.extend_from_slice(&crate::observatory::checkpoint_digest(&bytes));
        std::fs::write(path, bytes).map_err(|e| e.to_string())
    }
    pub(in crate::pilot) fn load(path: &str, frame: &PilotFrame, json_mode: bool) -> Result<Self> {
        let mut bytes = vec![];
        std::fs::File::open(path)
            .and_then(|f| f.take(MAX + 1).read_to_end(&mut bytes))
            .map_err(|e| e.to_string())?;
        if bytes.len() as u64 > MAX || bytes.len() < 32 {
            return Err("Invalid checkpoint size".into());
        }
        let (bytes, digest) = bytes.split_at(bytes.len() - 32);
        if crate::observatory::checkpoint_digest(bytes) != digest {
            return Err("Checkpoint checksum mismatch".into());
        }
        let input = std::str::from_utf8(bytes)
            .map_err(|_| "Invalid checkpoint")?
            .lines();
        let mut lines = Lines {
            input,
            remaining: 256 * 1024 * 1024,
            slots: 262_144,
        };
        let l = &mut lines;
        let (hook_fuel, live_slots) = match l.next() {
            Some(VERSION) => (usize::get(l)?, usize::get(l)?),
            Some("Pilot-v45-typed-misses-v2" | "Pilot-v47-resource-limits-v1") => {
                return Err("Unsupported checkpoint version (fuel-v1). This build requires fuel-v2. Resume with v47 or start a fresh evaluation.".into())
            }
            _ => return Err("Unsupported checkpoint version. Expected Pilot-v48-fuel-v2".into()),
        };
        if hook_fuel == 0 || !(1..=262_144).contains(&live_slots) {
            return Err("Invalid checkpoint resource settings".into());
        }
        l.slots = live_slots;
        if l.next() != Some("and-feedback-2") {
            return Err("Unsupported v40 checkpoint layout".into());
        }
        let initial = <memory::Memory as Disk>::get(l)?;
        let hash = String::get(l)?;
        let flags = SubtreeFlags::get(l)?;
        let depth = usize::get(l)?;
        if hash != formula_fingerprint(&frame.formula)
            || depth != frame.depth
            || flags != frame.subtree_flags
        {
            return Err("Checkpoint frame mismatch".into());
        }
        let summary = FrontierSummary::get(l)?;
        if !(0.0..=1.0).contains(&summary.coverage) {
            return Err("Invalid coverage".into());
        }
        let cost = u64::get(l)?;
        let selectors = u64::get(l)?;
        let wall_ns = u128::get(l)?;
        let replay = u64::get(l)?;
        let selector_ns = u128::get(l)?;
        let solver_budget = Option::get(l)?;
        let definitions: BTreeMap<String, String> = Disk::get(l)?;
        let mut macros = Macros::new();
        for (key, source) in definitions {
            if key.starts_with("fn ") {
                macros.define_fn(&source)?;
            } else {
                macros.admit_definition(key.len() + source.len())?;
                macros.definitions.insert(key, source);
            }
        }
        let body = String::get(l)?;
        let config = PilotConfig {
            hook_fuel,
            live_slots,
            solo: true,
            json_mode,
            flight: FlightLimits::get(l)?,
            eval_all_branches: bool::get(l)?,
            leaf_limit: usize::get(l)?,
            root_leaf: bool::get(l)?,
            fl_fss_reach: Option::get(l)?,
            fl_fss_metric: FlFssMetric::parse(&String::get(l)?)?,
            profile_mode: PilotProfileMode::parse(&String::get(l)?)?,
            ladder: Option::<String>::get(l)?
                .map(|s| LadderSpec::parse(&s))
                .transpose()?,
            ..Default::default()
        };
        if !(1..=100_000_000).contains(&config.flight.control)
            || !(1..=100_000_000).contains(&config.flight.compute)
            || config.flight.sample == Some(0)
            || !(1..=4096).contains(&config.flight.max_depth)
        {
            return Err("Invalid checkpoint guard".into());
        }
        let (root, frontier) = if bool::get(l)? {
            // Ancestors may have taken different decisions under earlier budgets.
            let mut original = config.clone();
            original.flight = FlightLimits::get(l)?;
            let p = Program::run_with_prior(
                frame,
                &original,
                &macros,
                &body,
                Option::get(l)?,
                History {
                    memory: initial.clone(),
                    ..Default::default()
                },
            )?;
            let f = Search::restore(l, frame, &config, &macros, &p)?;
            (Some(p), Some(Box::new(f)))
        } else {
            (None, None)
        };
        if l.next().is_some() {
            return Err("Trailing checkpoint data".into());
        }
        Ok(Self {
            initial,
            hash,
            summary,
            flags,
            depth,
            cost,
            selectors,
            wall_ns,
            replay,
            selector_ns,
            solver_budget,
            config,
            macros,
            body,
            root,
            frontier,
        })
    }
}

#[cfg(test)]
mod resource_settings {
    use super::*;

    #[test]
    fn invalid_extension_is_rejected_before_state_decode() {
        for settings in ["0\n64", "1\n0", "1\n262145", "18446744073709551616\n64"] {
            let path =
                std::env::temp_dir().join(format!("pilot-invalid-{}.cp", std::process::id()));
            let mut data = format!("{VERSION}\n{settings}\nand-feedback-2\n").into_bytes();
            data.extend_from_slice(&crate::observatory::checkpoint_digest(&data));
            std::fs::write(&path, data).unwrap();
            let mut output = Vec::new();
            run_pilot_io(
                Formula::parse_dimacs("p cnf 1 1\n1 0\n").unwrap(),
                PilotConfig {
                    solo: true,
                    json_mode: true,
                    ..Default::default()
                },
                std::io::Cursor::new(format!("load-checkpoint c {}\n", path.display())),
                &mut output,
            );
            std::fs::remove_file(path).unwrap();
            let log = String::from_utf8(output).unwrap();
            assert!(
                log.contains("Invalid checkpoint resource settings")
                    || log.contains("Invalid checkpoint field"),
                "{log}"
            );
        }
    }
}

use super::{bve::LiftFrame, BoardView};
use crate::lit::{lit_var, Formula, Lit};
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ClauseSlice {
    pub start: usize,
    pub len: u32,
    pub active: u32,
}

impl ClauseSlice {
    pub fn read(self, slab: &[Lit]) -> &[Lit] {
        &slab[self.start..self.start + self.active as usize]
    }

    fn swap_boundary(&self, slab: &mut [Lit], i: u32) {
        slab.swap(self.start + i as usize, self.start + self.active as usize);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SparseSet {
    pub ids: Vec<usize>,
    pub positions: Vec<usize>,
    pub active: usize,
}

impl SparseSet {
    fn swap(&mut self, p: usize, q: usize) {
        self.ids.swap(p, q);
        self.positions[self.ids[p]] = p;
        self.positions[self.ids[q]] = q;
    }
    pub fn contains(&self, id: usize) -> bool {
        self.positions[id] < self.active
    }
}

// DIMACS variable one occupies slots 0 and 1. Each occurrence stores a
// permanent ID, independent of both sparse order and literal swaps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct OccIndex {
    offsets: Vec<usize>,
    pub entries: Vec<usize>,
}

impl OccIndex {
    fn new(n: usize, clauses: &[ClauseSlice], slab: &[Lit]) -> Self {
        let mut offsets = vec![0; 2 * n + 1];
        for &l in slab {
            offsets[l as usize - 1] += 1;
        }
        for i in 1..offsets.len() {
            offsets[i] += offsets[i - 1];
        }
        let mut entries = vec![0; slab.len()];
        for (id, c) in clauses.iter().enumerate() {
            for &l in c.read(slab) {
                let cursor = &mut offsets[l as usize - 2];
                entries[*cursor] = id;
                *cursor += 1;
            }
        }
        // The write cursors now point one past each bucket.
        offsets.copy_within(..2 * n, 1);
        offsets[0] = 0;
        Self { offsets, entries }
    }
    pub fn range(&self, l: Lit) -> Range<usize> {
        let i = l as usize - 2;
        if i + 1 >= self.offsets.len() {
            return 0..0;
        }
        self.offsets[i]..self.offsets[i + 1]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum UndoOp {
    OrigShorten(u32, u32),
    OrigHide(u32, u32),
    DerShorten(u32, u32),
    DerHide(u32, u32),
    DerAdd,
    Assign(u32),
    Mark(Option<Lit>, u32, u32),
}

#[derive(Debug, PartialEq, Eq)]
pub struct UBoard {
    pub(crate) orig_vars: u32,
    pub(crate) max_vars: u32,
    pub(super) var_top: u32,
    pub(super) clauses: Vec<ClauseSlice>,
    pub(super) sparse: SparseSet,
    pub(super) occ: OccIndex,
    pub(super) lits: Vec<Lit>,
    pub(super) der: Vec<ClauseSlice>,
    pub(super) der_sparse: SparseSet,
    pub(super) heads: Vec<u32>,
    pub(super) nodes: Vec<(u32, u32)>,
    pub(super) free_cl: usize,
    pub(super) free_lits: usize,
    pub(super) lift_trail: Vec<LiftFrame>,
    pub(super) free_frames: usize,
    pub(super) assign: Vec<Option<bool>>,
    pub(super) free_marks: usize,
    pub(super) trail: Vec<UndoOp>,
    pub(super) pending: Vec<Lit>,
    pub(super) witness: Vec<u8>,
    bound: usize,
    #[cfg(any(test, debug_assertions))]
    initial_mass: [usize; 5],
}

// Vec::clone only preserves length. A snapshot must also have room
// for all future steps, including a completely empty undo trail.
impl Clone for UBoard {
    fn clone(&self) -> Self {
        fn reserved<T: Clone>(src: &Vec<T>) -> Vec<T> {
            let mut dst = Vec::with_capacity(src.capacity());
            dst.extend_from_slice(src);
            dst
        }
        Self {
            orig_vars: self.orig_vars,
            max_vars: self.max_vars,
            var_top: self.var_top,
            clauses: self.clauses.clone(),
            sparse: self.sparse.clone(),
            occ: self.occ.clone(),
            lits: self.lits.clone(),
            der: reserved(&self.der),
            der_sparse: SparseSet {
                ids: reserved(&self.der_sparse.ids),
                positions: reserved(&self.der_sparse.positions),
                active: self.der_sparse.active,
            },
            heads: self.heads.clone(),
            nodes: reserved(&self.nodes),
            free_cl: self.free_cl,
            free_lits: self.free_lits,
            lift_trail: reserved(&self.lift_trail),
            free_frames: self.free_frames,
            assign: self.assign.clone(),
            free_marks: self.free_marks,
            trail: reserved(&self.trail),
            pending: reserved(&self.pending),
            witness: self.witness.clone(),
            bound: self.bound,
            #[cfg(any(test, debug_assertions))]
            initial_mass: self.initial_mass,
        }
    }
}

fn arena<T>(size: usize) -> Result<Vec<T>, String> {
    let mut v = Vec::new();
    v.try_reserve_exact(size)
        .map_err(|_| "Cannot allocate reversible arena")?;
    Ok(v)
}

impl UBoard {
    pub fn new(f: &Formula) -> Result<Self, String> {
        if f.num_vars > i32::MAX as usize {
            return Err("Invalid variable count".into());
        }
        let e = Self::default_ext(f);
        Self::with_capacity(f, 4 * e, 12 * e, f.num_vars)
    }

    /// Reserve derived headers, derived literal slots and elimination frames.
    pub fn with_capacity(f: &Formula, c: usize, l: usize, frames: usize) -> Result<Self, String> {
        let e = Self::default_ext(f);
        Self::with_limits(f, c, l, frames, f.num_vars.saturating_add(e + 1), e)
    }

    pub(crate) fn free_der_slots(&self) -> usize {
        self.free_cl
    }
    pub(crate) fn free_der_lits(&self) -> usize {
        self.free_lits
    }
    pub(crate) fn free_ext(&self) -> usize {
        (self.max_vars - self.var_top) as usize
    }
    pub(crate) fn used_der_slots(&self) -> usize {
        self.derived_count()
    }
    pub(crate) fn default_ext(f: &Formula) -> usize {
        64.max(f.num_vars / 2)
    }
    pub(crate) fn with_limits(
        f: &Formula,
        c: usize,
        l: usize,
        frames: usize,
        marks: usize,
        ext: usize,
    ) -> Result<Self, String> {
        let n = f.num_vars;
        let m = f.active_clause_count();
        let total = f.active_lit_count();
        let max = n.saturating_add(ext);
        if max > i32::MAX as usize
            || f.active_cnf()
                .flatten()
                .any(|&v| !(1..=n).contains(&lit_var(v)))
        {
            return Err("Invalid variable in reversible board".into());
        }
        // All trail IDs and within-clause positions must fit their fields.
        if [m, total, c, l, frames]
            .into_iter()
            .any(|x| x > u32::MAX as usize)
        {
            return Err("Reversible board exceeds 32-bit index range".into());
        }
        let bound = [m, total, c, c, l, max, marks]
            .into_iter()
            .try_fold(0usize, usize::checked_add)
            .ok_or("Trail size overflow")?;
        let mut clauses = arena(m)?;
        let mut lits = arena(total + l)?;
        for cl in f.active_cnf() {
            let len = cl.len() as u32;
            clauses.push(ClauseSlice {
                start: lits.len(),
                len,
                active: len,
            });
            lits.extend_from_slice(cl);
        }
        let occ = OccIndex::new(n, &clauses, &lits);
        lits.resize(total + l, 0);
        Ok(Self {
            orig_vars: n as u32,
            max_vars: max as u32,
            var_top: n as u32,
            clauses,
            occ,
            lits,
            sparse: SparseSet {
                ids: (0..m).collect(),
                positions: (0..m).collect(),
                active: m,
            },
            der: arena(c)?,
            der_sparse: SparseSet {
                ids: arena(c)?,
                positions: arena(c)?,
                active: 0,
            },
            heads: vec![u32::MAX; 2 * max],
            nodes: arena(l)?,
            free_cl: c,
            free_lits: l,
            lift_trail: arena(frames)?,
            free_frames: frames,
            assign: vec![None; max],
            free_marks: marks,
            witness: vec![0; max + 1],
            trail: arena(bound)?,
            bound,
            pending: arena(m + c)?,
            #[cfg(any(test, debug_assertions))]
            initial_mass: [total, c, l, l, max + marks],
        })
    }

    #[cfg(any(test, debug_assertions))]
    pub(super) fn mass(&self) -> [usize; 5] {
        use UndoOp::*;
        let mut orig = self
            .clauses
            .iter()
            .map(|c| c.active as usize)
            .sum::<usize>();
        let mut active = self.free_lits;
        let mut backing = self.free_lits;
        assert_eq!(self.nodes.len() + self.free_lits, self.initial_mass[3]);
        for c in &self.der {
            active += c.active as usize;
            backing += c.len as usize;
        }
        let mut slots = self.assign.iter().filter(|v| v.is_none()).count() + self.free_marks;
        for op in &self.trail {
            match op {
                OrigShorten(..) => orig += 1,
                DerShorten(..) => active += 1,
                Assign(_) | Mark(..) => slots += 1,
                _ => {}
            }
        }
        [orig, self.der.len() + self.free_cl, active, backing, slots]
    }

    fn check(&self) {
        #[cfg(any(test, debug_assertions))]
        assert_eq!(self.mass(), self.initial_mass);
        assert_eq!(self.trail.capacity(), self.bound);
    }

    pub(super) fn record(&mut self, op: UndoOp) {
        assert!(self.trail.len() < self.bound);
        self.trail.push(op);
        self.check();
    }

    pub(super) fn shorten_orig(&mut self, id: usize, i: usize) {
        let c = &mut self.clauses[id];
        c.active -= 1;
        c.swap_boundary(&mut self.lits, i as u32);
        self.record(UndoOp::OrigShorten(id as u32, i as u32));
    }
    pub(super) fn hide_orig(&mut self, id: usize) {
        let p = self.sparse.positions[id];
        self.sparse.active -= 1;
        self.sparse.swap(p, self.sparse.active);
        self.record(UndoOp::OrigHide(id as u32, p as u32));
    }
    pub(super) fn shorten_der(&mut self, id: usize, i: usize) {
        let c = &mut self.der[id];
        c.active -= 1;
        c.swap_boundary(&mut self.lits, i as u32);
        self.record(UndoOp::DerShorten(id as u32, i as u32));
    }
    pub(super) fn hide_der(&mut self, id: usize) {
        let p = self.der_sparse.positions[id];
        self.der_sparse.active -= 1;
        self.der_sparse.swap(p, self.der_sparse.active);
        self.record(UndoOp::DerHide(id as u32, p as u32));
    }

    pub(super) fn derived_occ(&self, l: Lit) -> impl Iterator<Item = usize> + Clone + '_ {
        let mut head = self.heads[l as usize - 2];
        std::iter::from_fn(move || {
            if head == u32::MAX {
                return None;
            }
            let (id, prev) = self.nodes[head as usize];
            head = prev;
            Some(id as usize)
        })
    }

    pub(super) fn hide_derived_occ(&mut self, l: Lit) -> u64 {
        let mut head = self.heads[l as usize - 2];
        let mut visits = 0;
        while head != u32::MAX {
            let (id, prev) = self.nodes[head as usize];
            head = prev;
            visits += 1;
            if self.der_sparse.contains(id as usize) {
                self.hide_der(id as usize);
            }
        }
        visits
    }

    // Append at a permanent ID, then exchange it with the first hidden ID.
    pub(super) fn add_der(&mut self, len: u32) {
        assert!(self.free_cl > 0 && self.free_lits >= len as usize);
        let id = self.der.len();
        let c = ClauseSlice {
            start: self.lits.len() - self.free_lits,
            len,
            active: len,
        };
        for &l in c.read(&self.lits) {
            let head = &mut self.heads[l as usize - 2];
            self.nodes.push((id as u32, *head));
            *head = (self.nodes.len() - 1) as u32;
        }
        self.der.push(c);
        let sp = &mut self.der_sparse;
        sp.ids.push(id);
        sp.positions.push(id);
        sp.swap(sp.active, id);
        sp.active += 1;
        self.free_cl -= 1;
        self.free_lits -= len as usize;
        self.record(UndoOp::DerAdd);
    }

    pub(super) fn step_bwd(&mut self) -> UndoOp {
        use UndoOp::*;
        let op = self.trail.pop().unwrap();
        match op {
            OrigShorten(id, i) | DerShorten(id, i) => {
                let c = if matches!(op, OrigShorten(..)) {
                    &mut self.clauses[id as usize]
                } else {
                    &mut self.der[id as usize]
                };
                c.swap_boundary(&mut self.lits, i);
                c.active += 1;
            }
            OrigHide(id, p) => {
                debug_assert_eq!(self.sparse.ids[self.sparse.active], id as usize);
                self.sparse.swap(p as usize, self.sparse.active);
                self.sparse.active += 1;
            }
            DerHide(id, p) => {
                let sp = &mut self.der_sparse;
                debug_assert_eq!(sp.ids[sp.active], id as usize);
                sp.swap(p as usize, sp.active);
                sp.active += 1;
            }
            DerAdd => {
                let c = self.der.pop().unwrap();
                let sp = &mut self.der_sparse;
                sp.active -= 1;
                sp.swap(sp.active, self.der.len());
                sp.ids.pop();
                sp.positions.pop();
                // Every later shortening has already unwound, so literal
                // order here is exactly the order used to link the nodes.
                for &l in c.read(&self.lits).iter().rev() {
                    let (id, prev) = self.nodes.pop().unwrap();
                    debug_assert_eq!(id as usize, self.der.len());
                    self.heads[l as usize - 2] = prev;
                }
                self.lits[c.start..c.start + c.len as usize].fill(0);
                self.free_lits += c.len as usize;
                self.free_cl += 1;
            }
            Assign(v) => self.assign[v as usize] = None,
            Mark(_, top, depth) => {
                self.free_marks += 1;
                self.free_frames += self.lift_trail.len() - depth as usize;
                self.lift_trail.truncate(depth as usize);
                self.restore_top(top);
            }
        }
        self.check();
        op
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    // Compare addresses and capacities separately from the complete value
    // snapshot. Equality alone would also accept a newly allocated copy.
    fn buffers(board: &UBoard) -> Vec<(usize, usize)> {
        fn buffer<T>(v: &Vec<T>) -> (usize, usize) {
            (v.as_ptr() as usize, v.capacity())
        }
        let mut out = vec![
            buffer(&board.clauses),
            buffer(&board.assign),
            buffer(&board.trail),
        ];
        out.extend([
            buffer(&board.lits),
            buffer(&board.sparse.ids),
            buffer(&board.sparse.positions),
            buffer(&board.occ.offsets),
            buffer(&board.occ.entries),
            buffer(&board.pending),
        ]);
        out
    }

    #[test]
    fn swaps_and_both_verdicts_restore_every_buffer() {
        for (text, expected) in [
            ("p cnf 0 0", true),
            ("p cnf 0 1\n0", false),
            ("p cnf 1 2\n1 0\n-1 0", false),
            ("p cnf 3 3\n1 2 0\n-1 3 0\n-1 -3 0", true),
            ("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0", false),
        ] {
            let f = Formula::parse_dimacs(text).unwrap();
            let mut b = UBoard::new(&f).unwrap();
            let initial = b.clone();
            let storage = buffers(&b);
            assert!(b.solve_into(&mut []).is_err());
            if b.sparse.active > 1 {
                b.shorten_orig(0, 0);
                b.hide_orig(0);
                b.step_bwd();
                b.step_bwd();
                assert_eq!(b, initial);
            }
            for _ in 0..2 {
                let mut model = vec![9; f.num_vars + 1];
                assert_eq!(b.solve_into(&mut model), Ok(expected));
                if expected {
                    assert!(f.verify_model(&model));
                } else {
                    assert!(model.iter().all(|&v| v == 9));
                }
                assert_eq!(b, initial);
                assert_eq!(buffers(&b), storage);
            }
        }
    }

    #[test]
    fn malformed_variables_are_rejected_before_search() {
        let mut f = Formula::parse_dimacs("p cnf 2 1\n1 2 0").unwrap();
        f.num_vars = 1;
        assert!(UBoard::new(&f).is_err());
        f.num_vars = 2;
        f.unit_lits.push(0);
        assert!(UBoard::new(&f).is_err());
    }
}

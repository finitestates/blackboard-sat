//! Sparse generation stamps. Only live first touches need a stamp. A nested
//! rollback reinstates the previous stamp, never the generation allocator.
use super::*;
use program::ExecMode;
use std::collections::HashMap;
use std::hash::Hash;

#[derive(Clone, Debug)]
struct Frame {
    generation: u64,
    start: usize,
    mode: ExecMode,
}

#[derive(Clone, Debug)]
pub(super) struct Journal<K, V> {
    last: u64,
    frames: Vec<Frame>,
    stamps: HashMap<K, u64>,
    entries: Vec<(K, V, Option<u64>)>,
}

impl<K: Clone + Eq + Hash, V> Default for Journal<K, V> {
    fn default() -> Self {
        Self {
            last: 0,
            frames: Vec::new(),
            stamps: HashMap::new(),
            entries: Vec::new(),
        }
    }
}

impl<K: Clone + Eq + Hash, V> Journal<K, V> {
    pub(super) fn begin(&mut self, mode: ExecMode) {
        self.last = self.last.checked_add(1).expect("generation exhausted");
        self.frames.push(Frame {
            generation: self.last,
            start: self.entries.len(),
            mode,
        });
    }

    pub(super) fn nested(&self) -> bool {
        self.frames.len() > 1
    }

    pub(super) fn current<Q: Eq + Hash + ?Sized>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.frames
            .last()
            .is_some_and(|f| self.stamps.get(key) == Some(&f.generation))
    }

    pub(super) fn root<Q: Eq + Hash + ?Sized>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.frames
            .first()
            .is_some_and(|f| self.stamps.get(key) == Some(&f.generation))
    }

    pub(super) fn record(&mut self, key: K, old: V) -> Result<(), String> {
        let generation = self.frames.last().expect("open frame").generation;
        self.entries
            .try_reserve(1)
            .map_err(|_| "Undo allocation failed")?;
        self.stamps
            .try_reserve(1)
            .map_err(|_| "Stamp allocation failed")?;
        let previous = self.stamps.insert(key.clone(), generation);
        self.entries.push((key, old, previous));
        Ok(())
    }

    pub(super) fn unwind(&mut self, mut restore: impl FnMut(K, V)) {
        let frame = self.frames.pop().expect("open frame");
        while self.entries.len() > frame.start {
            let (key, old, previous) = self.entries.pop().unwrap();
            if let Some(g) = previous {
                *self.stamps.get_mut(&key).unwrap() = g;
            } else {
                self.stamps.remove(&key);
            }
            restore(key, old);
        }
    }
}

#[derive(Clone, Debug, Hash, Eq, PartialEq)]
enum Slot {
    Register(String),
    Cell(String, usize),
}

#[derive(Clone, Debug)]
enum Old {
    Register(Option<i64>),
    Cell {
        len: Option<usize>,
        value: Option<i64>,
    },
}

/// Owned by the interpreter. Checkpoints and history contain only Memory.
#[derive(Clone, Default)]
pub(in crate::pilot) struct MemoryUndo(Journal<Slot, Old>);

impl MemoryUndo {
    pub(in crate::pilot) fn begin(&mut self, mode: ExecMode) {
        self.0.begin(mode);
    }

    pub(in crate::pilot) fn len(&self) -> usize {
        self.0.entries.len()
    }

    pub(super) fn hook(&self) -> bool {
        self.0
            .frames
            .last()
            .is_some_and(|f| f.mode == ExecMode::Hook)
    }

    // held includes previously logged slots and any growth admitted for this write.
    fn touch(&mut self, slot: Slot, old: Old, held: usize, limit: usize) -> Result<(), String> {
        if !self.0.current(&slot) {
            reserve_slots(held + 1, limit)?;
            self.0.record(slot, old)?;
        }
        Ok(())
    }

    pub(super) fn register(
        &mut self,
        lhs: &str,
        old: Option<i64>,
        held: usize,
        limit: usize,
    ) -> Result<(), String> {
        if self.0.frames.is_empty() {
            return Ok(());
        }
        self.touch(Slot::Register(lhs.into()), Old::Register(old), held, limit)
    }

    pub(super) fn cell(
        &mut self,
        mem: &Memory,
        name: &str,
        index: usize,
        held: usize,
        limit: usize,
    ) -> Result<(), String> {
        if self.0.frames.is_empty() {
            return Ok(());
        }
        let table = mem.tables.get(name);
        let old = Old::Cell {
            len: table.map(|v| v.len()),
            value: table.and_then(|v| v.get(index)).copied(),
        };
        self.touch(Slot::Cell(name.into(), index), old, held, limit)
    }

    pub(in crate::pilot) fn commit(&mut self) -> Result<(), String> {
        if !self.hook() || self.0.frames.len() != 1 {
            return Err("Only a top-level hook can commit".into());
        }
        self.0.entries.clear();
        self.0.stamps.clear();
        self.0.frames.clear();
        Ok(())
    }

    pub(in crate::pilot) fn rollback(&mut self, mem: &mut Memory) {
        self.0.unwind(|key, old| match (key, old) {
            (Slot::Register(lhs), Old::Register(value)) => {
                let (scope, name) = lhs.split_once('.').unwrap();
                let bank = Arc::make_mut(if scope == "path" {
                    &mut mem.path
                } else {
                    &mut mem.search
                });
                if let Some(v) = value {
                    *bank.get_mut(name).unwrap() = v;
                } else {
                    bank.remove(name);
                }
            }
            (Slot::Cell(name, i), Old::Cell { len, value }) => {
                if let Some(n) = len {
                    let v = Arc::make_mut(mem.tables.get_mut(&name).unwrap());
                    v.truncate(n);
                    if let Some(x) = value {
                        v[i] = x;
                    }
                } else {
                    mem.tables.remove(&name);
                }
            }
            _ => unreachable!("slot and saved value must match"),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn initial() -> Memory {
        Memory {
            path: Arc::new(BTreeMap::from([("p".into(), 12)])),
            search: Arc::new(BTreeMap::from([("x".into(), 9)])),
            tables: BTreeMap::from([("t".into(), Arc::new(vec![4, 5, 6]))]),
            trail: Arc::new(vec![1, -2]),
            child: Child {
                cost: 7,
                ..Default::default()
            },
            frames: vec![Decision::default()],
        }
    }

    #[test]
    fn repeated_writes_are_bounded_and_reversible() {
        for mode in [ExecMode::Probe, ExecMode::Hook] {
            let mut mem = initial();
            let before = mem.clone();
            let mut tx = MemoryUndo::default();
            tx.begin(mode);
            let mut work = Work::default();
            for i in 0..10_000 {
                let budget = (tx.len(), 8);
                mem.table_set("t", i % 8, i, &mut work, &mut tx, budget)
                    .unwrap();
            }
            assert_eq!(tx.len(), 8);
            assert_eq!(tx.0.stamps.len(), 8);
            assert_eq!(mem.tables["t"][7], 9999);
            assert_eq!(before, initial());
            tx.rollback(&mut mem);
            assert_eq!(mem, before);
            assert_eq!(tx.len(), 0);
            assert!(tx.0.stamps.is_empty());
        }
    }

    #[test]
    fn nested_rollback_restores_stamps_and_never_reuses_generations() {
        let mut mem = initial();
        let mut tx = MemoryUndo::default();
        let mut w = Work::default();
        tx.begin(ExecMode::Hook);
        mem.table_set("t", 0, 11, &mut w, &mut tx, (0, 1)).unwrap();
        let outer = mem.clone();
        for expected in [2, 3] {
            tx.begin(ExecMode::Probe);
            assert_eq!(tx.0.last, expected);
            mem.table_set("t", 0, 22, &mut w, &mut tx, (1, 2)).unwrap();
            mem.table_set("new", 9, 33, &mut w, &mut tx, (2, 3))
                .unwrap();
            assert_eq!(tx.len(), 3);
            assert!(tx.commit().is_err());
            tx.rollback(&mut mem);
            assert_eq!(mem, outer);
            assert_eq!(tx.len(), 1);
            mem.table_set("t", 0, 11, &mut w, &mut tx, (1, 1)).unwrap();
        }
        tx.commit().unwrap();
        assert_eq!(mem, outer);
        assert_eq!(tx.len(), 0);
        assert!(tx.0.stamps.is_empty());
        tx.begin(ExecMode::Probe);
        assert!(tx.commit().is_err());
        tx.rollback(&mut mem);
    }

    #[test]
    fn exhausted_undo_does_not_mutate_or_detach_shared_data() {
        let mut mem = initial();
        let before = mem.clone();
        let mut tx = MemoryUndo::default();
        tx.begin(ExecMode::Hook);
        let mut w = Work::default();
        for (name, index) in [("t", 0), ("t", 255), ("missing", 5)] {
            let err = mem
                .table_set(name, index, 3, &mut w, &mut tx, (5, 5))
                .unwrap_err();
            assert!(err.contains("requested 6 slots, available 5"));
        }
        let mut bulk = program::control::Bulk {
            held: 5,
            slots: 5,
            ..Default::default()
        };
        let mut env = program::control::EvalEnv::default();
        env.bulk = Some(&mut bulk);
        assert!(mem
            .assign_bank("search.x", 0, &mut w, &mut tx, &env)
            .is_err());
        assert_eq!(w, Work::default());
        assert_eq!(mem, before);
        assert!(Arc::ptr_eq(&mem.tables["t"], &before.tables["t"]));
        assert!(Arc::ptr_eq(&mem.search, &before.search));
        assert_eq!(tx.len(), 0);
        assert!(tx.0.stamps.is_empty());
    }

    #[test]
    fn scoped_integers_restore_shadowing_and_publish_outer_sets() {
        let mut ints = IntScopes::new();
        ints.declare("x", 1).unwrap();
        let slots = ints.slots;
        ints.push();
        ints.assign("x", 2).unwrap();
        ints.declare("x", 3).unwrap();
        for i in 0..10_000 {
            ints.assign("x", i).unwrap();
        }
        assert_eq!(ints.declarations.entries.len(), 2);
        assert!(!ints.is_root_declaration("x"));
        ints.pop();
        assert!(ints.is_root_declaration("x"));
        assert_eq!(ints.get("x"), Some(&2));
        assert_eq!(ints.slots, slots);
    }

    #[test]
    fn hook_storage_exhaustion_rolls_back_prior_writes() {
        let mut mem = initial();
        let macros =
            program::Macros::from([("h".into(), "set search.x = 42 ; decay table.t 1/2".into())]);
        // Eight continuation slots, two trace records and three undo tokens.
        // The final cell of decay would require a fourth token.
        let config = PilotConfig {
            live_slots: mem.slots() + 8 + 2 + 3,
            ..Default::default()
        };
        let err = program::run_hook(&mut mem, &macros, "h", &mut Work::default(), &config, 0)
            .unwrap_err();
        assert_eq!(
            err,
            format!(
                "Interpreter storage requested {} slots, available {}",
                config.live_slots + 1,
                config.live_slots
            )
        );
        assert_eq!(mem, initial());
    }

    #[test]
    fn interpreter_hook_commits_or_rolls_back_all_writes() {
        let mut mem = initial();
        let body = concat!(
            "set search.x = 42 ; set search[3] = 7 ; decay table.t 1/2 ; ",
            "set table.t[7] = 4 ; set table.new[0] = 1"
        );
        let run = |mem: &mut Memory, src: &str| {
            let macros = program::Macros::from([("h".to_owned(), src.to_owned())]);
            program::run_hook(
                mem,
                &macros,
                "h",
                &mut Work::default(),
                &PilotConfig::default(),
                0,
            )
        };
        let err = run(&mut mem, &format!("{body} ; set search.fail = 1 / 0")).unwrap_err();
        assert!(err.contains("zero"), "{err}");
        assert_eq!(mem, initial());
        run(&mut mem, body).unwrap();
        assert_eq!(mem.search["x"], 42);
        assert_eq!(mem.search["_3"], 7);
        assert_eq!(*mem.tables["t"], [2, 2, 3, 0, 0, 0, 0, 4]);
        assert_eq!(*mem.tables["new"], [1]);
    }
}

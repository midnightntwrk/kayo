//! Session-branded hash-consed term arena (`WB-01`).
//!
//! Enforces three structural soundness invariants:
//! 1. **Generativity branding**: `TermId<'s>` carries an invariant lifetime `'s` so indices from
//!    one [`TermArena`] session can never be mixed with another at compile time.
//! 2. **Purely structural interning**: `TermFlags::IS_EVALUATED` is stripped from the interning
//!    key; evaluation status lives strictly in an `(TermId, knowledge_epoch)` side table so
//!    path-condition changes never poison cached normal forms.
//! 3. **Bounded memory & step-boundary compaction**: every newly interned slot charges
//!    [`PollTracker::charge_memory`], and [`TermArena::compact_keeping`] reclaims dead slots at
//!    rewrite step boundaries while preserving live roots and their epoch side-table entries.

use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::mem::size_of;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::native::simplify::PollTracker;
use crate::native::term::{Term, TermFlags};
use crate::request::StopReason;

/// Estimated heap overhead per newly interned arena entry (slot + hash-table bucket + `TermData`).
const ARENA_ENTRY_BYTES: u64 = (size_of::<Term>() + size_of::<u64>() + 64) as u64;

/// Session-branded handle to an interned term inside a [`TermArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId<'s> {
    raw: u32,
    _brand: PhantomData<fn(&'s ()) -> &'s ()>,
}

impl TermId<'_> {
    const fn new(raw: u32) -> Self {
        Self {
            raw,
            _brand: PhantomData,
        }
    }

    /// Returns the dense slot index within the owning [`TermArena`].
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.raw
    }
}

/// Structural interning key ignoring `TermFlags::IS_EVALUATED`.
#[derive(Clone, Debug)]
struct StructuralKey {
    term: Term,
    structural_flags: u32,
}

impl StructuralKey {
    fn from_term(term: Term) -> Self {
        let structural_flags = term.flags().difference(TermFlags::IS_EVALUATED).bits();
        Self {
            term,
            structural_flags,
        }
    }
}

impl PartialEq for StructuralKey {
    fn eq(&self, other: &Self) -> bool {
        self.structural_flags == other.structural_flags && self.term == other.term
    }
}

impl Eq for StructuralKey {}

impl Hash for StructuralKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.structural_flags.hash(state);
        self.term.cached_hash().hash(state);
    }
}

/// Session-scoped purely-structural hash-consing arena with epoch-tagged evaluation side table.
#[derive(Debug)]
pub struct TermArena<'s> {
    slots: Vec<Term>,
    index: FxHashMap<StructuralKey, u32>,
    evaluated_epochs: FxHashSet<(u32, u64)>,
    _brand: PhantomData<fn(&'s ()) -> &'s ()>,
}

impl<'s> TermArena<'s> {
    /// Runs `f` with a freshly branded [`TermArena`] session whose [`TermId`] handles cannot
    /// escape the closure.
    pub fn with_session<R>(f: impl for<'id> FnOnce(&mut TermArena<'id>) -> R) -> R {
        let mut arena = TermArena {
            slots: Vec::new(),
            index: FxHashMap::default(),
            evaluated_epochs: FxHashSet::default(),
            _brand: PhantomData,
        };
        f(&mut arena)
    }

    /// Number of unique structural terms currently stored in the arena.
    #[must_use]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` when the arena contains no interned terms.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Interns `term` by pure structural identity (stripping `IS_EVALUATED` from the key) and
    /// charges new arena slots against `polls`.
    ///
    /// # Errors
    /// Returns [`StopReason::MemoryLimit`] if adding a new slot exceeds `polls`'s memory budget.
    pub fn intern(
        &mut self,
        term: Term,
        polls: Option<&mut PollTracker>,
    ) -> Result<TermId<'s>, StopReason> {
        let key = StructuralKey::from_term(term.clone());
        if let Some(&raw) = self.index.get(&key) {
            return Ok(TermId::new(raw));
        }
        if let Some(tracker) = polls {
            tracker.charge_memory(ARENA_ENTRY_BYTES, "term-arena-intern")?;
        }
        let raw = u32::try_from(self.slots.len()).map_err(|_| StopReason::MemoryLimit)?;
        self.slots.push(term);
        self.index.insert(key, raw);
        Ok(TermId::new(raw))
    }

    /// Resolves a branded [`TermId`] back to its stored [`Term`].
    #[must_use]
    pub fn get(&self, id: TermId<'s>) -> &Term {
        &self.slots[id.raw as usize]
    }

    /// Records that `id` is a normal form under `knowledge_epoch`.
    pub fn mark_evaluated(&mut self, id: TermId<'s>, knowledge_epoch: u64) {
        self.evaluated_epochs.insert((id.raw, knowledge_epoch));
    }

    /// Returns `true` iff `id` was recorded as evaluated under `knowledge_epoch`.
    #[must_use]
    pub fn is_evaluated(&self, id: TermId<'s>, knowledge_epoch: u64) -> bool {
        self.evaluated_epochs.contains(&(id.raw, knowledge_epoch))
    }

    /// Reclaims all arena entries except `live_roots`, returning remapped [`TermId`] handles in
    /// the same order as `live_roots` and preserving their epoch-tagged evaluation bits.
    ///
    /// # Panics
    /// Never panics for valid arenas (compacted slot count cannot exceed the existing `u32` bound).
    pub fn compact_keeping(&mut self, live_roots: &[TermId<'s>]) -> Vec<TermId<'s>> {
        let mut old_to_new: FxHashMap<u32, u32> = FxHashMap::default();
        let mut new_slots = Vec::with_capacity(live_roots.len());
        let mut new_index = FxHashMap::default();
        let mut remapped = Vec::with_capacity(live_roots.len());

        for &root in live_roots {
            let new_raw = if let Some(&existing) = old_to_new.get(&root.raw) {
                existing
            } else {
                let term = self.slots[root.raw as usize].clone();
                let key = StructuralKey::from_term(term.clone());
                let idx = u32::try_from(new_slots.len()).expect("compacted arena fits in u32");
                new_slots.push(term);
                new_index.insert(key, idx);
                old_to_new.insert(root.raw, idx);
                idx
            };
            remapped.push(TermId::new(new_raw));
        }

        let mut new_epochs = FxHashSet::default();
        for &(old_raw, epoch) in &self.evaluated_epochs {
            if let Some(&new_raw) = old_to_new.get(&old_raw) {
                new_epochs.insert((new_raw, epoch));
            }
        }

        self.slots = new_slots;
        self.index = new_index;
        self.evaluated_epochs = new_epochs;
        remapped
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::symbol::{DefinitionEpoch, SymbolTable};
    use crate::request::ExecutionBudget;

    #[test]
    fn arena_interns_structurally_ignoring_is_evaluated_and_tracks_epochs() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let s_int = table.intern_sort("SortInt").id();
        let t_raw = Term::int_literal(s_int, 42);
        let t_eval = t_raw.with_evaluated();

        TermArena::with_session(|arena| {
            let id1 = arena.intern(t_raw.clone(), None).expect("intern raw");
            let id2 = arena.intern(t_eval.clone(), None).expect("intern eval");
            assert_eq!(id1, id2, "IS_EVALUATED must not split structural TermId");
            assert_eq!(arena.len(), 1);

            arena.mark_evaluated(id1, 7);
            assert!(arena.is_evaluated(id1, 7));
            assert!(!arena.is_evaluated(id1, 8), "epoch side table must isolate epochs");

            let dead = arena
                .intern(Term::int_literal(s_int, 99), None)
                .expect("intern dead");
            arena.mark_evaluated(dead, 7);
            assert_eq!(arena.len(), 2);

            let kept = arena.compact_keeping(&[id1]);
            assert_eq!(arena.len(), 1);
            assert_eq!(arena.get(kept[0]), &t_raw);
            assert!(arena.is_evaluated(kept[0], 7));
            assert!(!arena.is_evaluated(kept[0], 8));
        });
    }

    #[test]
    fn arena_charges_new_slots_to_poll_tracker() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let s_int = table.intern_sort("SortInt").id();
        let budget = ExecutionBudget {
            max_memory_bytes: Some(ARENA_ENTRY_BYTES * 2),
            ..ExecutionBudget::default()
        };
        let mut polls = PollTracker::new(budget);

        TermArena::with_session(|arena| {
            let a = arena
                .intern(Term::int_literal(s_int, 1), Some(&mut polls))
                .expect("slot 1");
            // Duplicate intern must not charge again.
            let a_dup = arena
                .intern(Term::int_literal(s_int, 1), Some(&mut polls))
                .expect("dup slot 1");
            assert_eq!(a, a_dup);
            let _b = arena
                .intern(Term::int_literal(s_int, 2), Some(&mut polls))
                .expect("slot 2");
            let err = arena
                .intern(Term::int_literal(s_int, 3), Some(&mut polls))
                .expect_err("slot 3 must trip memory budget");
            assert_eq!(err, StopReason::MemoryLimit);
        });
    }
}

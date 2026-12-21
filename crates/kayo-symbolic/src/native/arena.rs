//! Session-branded hash-consed term arena (`WB-01`).
//!
//! Enforces four structural soundness invariants:
//! 1. **Generativity branding**: `TermId<'s>` carries an invariant lifetime `'s` so indices from
//!    one [`TermArena`] session can never be mixed with another at compile time, and a runtime
//!    brand rejects any id minted by a different arena instance.
//! 2. **Generation tagging (`I-ARENA`)**: every [`TermArena::compact_keeping`] advances the arena
//!    generation, so an id minted before compaction is rejected with [`ArenaError::Stale`] instead
//!    of silently resolving to an unrelated slot.
//! 3. **Purely structural interning**: `TermFlags::IS_EVALUATED` is stripped from the interning
//!    key; evaluation status lives strictly in an `(TermId, knowledge_epoch)` side table so
//!    path-condition changes never poison cached normal forms.
//! 4. **Bounded memory & step-boundary compaction**: every newly interned slot charges
//!    [`PollTracker::charge_memory`], and [`TermArena::compact_keeping`] reclaims dead slots at
//!    rewrite step boundaries while preserving live roots and their epoch side-table entries.

use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::mem::size_of;
use std::sync::atomic::{AtomicU32, Ordering};

use rustc_hash::{FxHashMap, FxHashSet};

use crate::native::simplify::PollTracker;
use crate::native::term::{Term, TermFlags};
use crate::request::StopReason;

/// Estimated heap overhead per newly interned arena entry (slot + hash-table bucket + `TermData`).
const ARENA_ENTRY_BYTES: u64 = (size_of::<Term>() + size_of::<u64>() + 64) as u64;

static NEXT_ARENA_BRAND: AtomicU32 = AtomicU32::new(1);

/// Session-branded handle to an interned term inside a [`TermArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId<'s> {
    raw: u32,
    brand: u32,
    generation: u32,
    _brand: PhantomData<fn(&'s ()) -> &'s ()>,
}

impl TermId<'_> {
    const fn new(raw: u32, brand: u32, generation: u32) -> Self {
        Self {
            raw,
            brand,
            generation,
            _brand: PhantomData,
        }
    }

    /// Returns the dense slot index within the owning [`TermArena`].
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.raw
    }

    /// Returns the arena generation that minted this id.
    #[must_use]
    pub const fn generation(self) -> u32 {
        self.generation
    }
}

/// Reasons a [`TermId`] cannot be resolved or an arena operation cannot proceed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArenaError {
    /// The id was minted by a different arena instance.
    ForeignBrand,
    /// The id was minted before the most recent compaction.
    Stale,
    /// The id's slot index is outside the arena.
    OutOfRange,
    /// The generation counter is exhausted; no further compaction can be tagged soundly.
    GenerationExhausted,
}

impl ArenaError {
    /// Maps the arena failure onto the inconclusive [`StopReason::Incomplete`] verdict.
    #[must_use]
    pub const fn stop_reason(self) -> StopReason {
        match self {
            Self::ForeignBrand | Self::Stale | Self::OutOfRange | Self::GenerationExhausted => {
                StopReason::Incomplete
            }
        }
    }
}

impl From<ArenaError> for StopReason {
    fn from(err: ArenaError) -> Self {
        err.stop_reason()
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
    brand: u32,
    generation: u32,
    _brand: PhantomData<fn(&'s ()) -> &'s ()>,
}

impl<'s> TermArena<'s> {
    /// Runs `f` with a freshly branded [`TermArena`] session whose [`TermId`] handles cannot
    /// escape the closure.
    pub fn with_session<R>(f: impl for<'id> FnOnce(&mut TermArena<'id>) -> R) -> R {
        let mut arena = TermArena::fresh(0);
        f(&mut arena)
    }

    fn fresh(generation: u32) -> Self {
        Self {
            slots: Vec::new(),
            index: FxHashMap::default(),
            evaluated_epochs: FxHashSet::default(),
            brand: NEXT_ARENA_BRAND.fetch_add(1, Ordering::Relaxed),
            generation,
            _brand: PhantomData,
        }
    }

    #[cfg(test)]
    fn with_session_at_generation<R>(
        generation: u32,
        f: impl for<'id> FnOnce(&mut TermArena<'id>) -> R,
    ) -> R {
        let mut arena = TermArena::fresh(generation);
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

    /// Returns the current compaction generation.
    #[must_use]
    pub const fn generation(&self) -> u32 {
        self.generation
    }

    const fn mint(&self, raw: u32) -> TermId<'s> {
        TermId::new(raw, self.brand, self.generation)
    }

    fn check(&self, id: TermId<'s>) -> Result<(), ArenaError> {
        if id.brand != self.brand {
            return Err(ArenaError::ForeignBrand);
        }
        if id.generation != self.generation {
            return Err(ArenaError::Stale);
        }
        if id.raw as usize >= self.slots.len() {
            return Err(ArenaError::OutOfRange);
        }
        Ok(())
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
            return Ok(self.mint(raw));
        }
        if let Some(tracker) = polls {
            tracker.charge_memory(ARENA_ENTRY_BYTES, "term-arena-intern")?;
        }
        let raw = u32::try_from(self.slots.len()).map_err(|_| StopReason::MemoryLimit)?;
        self.slots.push(term);
        self.index.insert(key, raw);
        Ok(self.mint(raw))
    }

    /// Resolves a branded [`TermId`] back to its stored [`Term`].
    ///
    /// # Errors
    /// Returns [`ArenaError`] when `id` was minted by another arena, by an earlier generation, or
    /// is out of range.
    pub fn get(&self, id: TermId<'s>) -> Result<&Term, ArenaError> {
        self.check(id)?;
        self.slots.get(id.raw as usize).ok_or(ArenaError::OutOfRange)
    }

    /// Records that `id` is a normal form under `knowledge_epoch`.
    ///
    /// # Errors
    /// Returns [`ArenaError`] when `id` does not resolve in this arena generation.
    pub fn mark_evaluated(&mut self, id: TermId<'s>, knowledge_epoch: u64) -> Result<(), ArenaError> {
        self.check(id)?;
        self.evaluated_epochs.insert((id.raw, knowledge_epoch));
        Ok(())
    }

    /// Returns `true` iff `id` was recorded as evaluated under `knowledge_epoch`.
    ///
    /// # Errors
    /// Returns [`ArenaError`] when `id` does not resolve in this arena generation.
    pub fn is_evaluated(&self, id: TermId<'s>, knowledge_epoch: u64) -> Result<bool, ArenaError> {
        self.check(id)?;
        Ok(self.evaluated_epochs.contains(&(id.raw, knowledge_epoch)))
    }

    /// Reclaims all arena entries except `live_roots`, returning remapped [`TermId`] handles in
    /// the same order as `live_roots` and preserving their epoch-tagged evaluation bits.
    ///
    /// Every id minted before this call (including the supplied roots) becomes stale.
    ///
    /// # Errors
    /// Returns [`ArenaError`] when a root does not resolve in the current generation or when the
    /// generation counter is exhausted (callers map the latter to [`StopReason::Incomplete`]).
    /// The arena is left unchanged on error.
    pub fn compact_keeping(
        &mut self,
        live_roots: &[TermId<'s>],
    ) -> Result<Vec<TermId<'s>>, ArenaError> {
        for &root in live_roots {
            self.check(root)?;
        }
        let next_generation = self
            .generation
            .checked_add(1)
            .ok_or(ArenaError::GenerationExhausted)?;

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
                let idx = u32::try_from(new_slots.len()).map_err(|_| ArenaError::OutOfRange)?;
                new_slots.push(term);
                new_index.insert(key, idx);
                old_to_new.insert(root.raw, idx);
                idx
            };
            remapped.push(TermId::new(new_raw, self.brand, next_generation));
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
        self.generation = next_generation;
        Ok(remapped)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::symbol::{DefinitionEpoch, SymbolTable};
    use crate::request::ExecutionBudget;

    fn int_sort() -> crate::native::symbol::SortId {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        table.intern_sort("SortInt").id()
    }

    #[test]
    fn arena_interns_structurally_ignoring_is_evaluated_and_tracks_epochs() {
        let s_int = int_sort();
        let t_raw = Term::int_literal(s_int, 42);
        let t_eval = t_raw.with_evaluated();

        TermArena::with_session(|arena| {
            let id1 = arena.intern(t_raw.clone(), None).expect("intern raw");
            let id2 = arena.intern(t_eval.clone(), None).expect("intern eval");
            assert_eq!(id1, id2, "IS_EVALUATED must not split structural TermId");
            assert_eq!(arena.len(), 1);

            arena.mark_evaluated(id1, 7).expect("live id");
            assert_eq!(arena.is_evaluated(id1, 7), Ok(true));
            assert_eq!(
                arena.is_evaluated(id1, 8),
                Ok(false),
                "epoch side table must isolate epochs"
            );

            let dead = arena
                .intern(Term::int_literal(s_int, 99), None)
                .expect("intern dead");
            arena.mark_evaluated(dead, 7).expect("live id");
            assert_eq!(arena.len(), 2);

            let kept = arena.compact_keeping(&[id1]).expect("compaction");
            assert_eq!(arena.len(), 1);
            assert_eq!(arena.get(kept[0]), Ok(&t_raw));
            assert_eq!(arena.is_evaluated(kept[0], 7), Ok(true));
            assert_eq!(arena.is_evaluated(kept[0], 8), Ok(false));
        });
    }

    #[test]
    fn stale_id_after_compaction_is_rejected() {
        let s_int = int_sort();
        TermArena::with_session(|arena| {
            let dead = arena.intern(Term::int_literal(s_int, 1), None).expect("dead");
            let live = arena.intern(Term::int_literal(s_int, 2), None).expect("live");
            let kept = arena.compact_keeping(&[live]).expect("compaction");
            assert_eq!(kept[0].raw(), dead.raw(), "slot 0 is reused by the live root");
            assert_eq!(arena.get(dead), Err(ArenaError::Stale));
            assert_eq!(arena.get(live), Err(ArenaError::Stale));
            assert_eq!(arena.mark_evaluated(dead, 1), Err(ArenaError::Stale));
            assert_eq!(arena.is_evaluated(live, 1), Err(ArenaError::Stale));
            assert_eq!(
                arena.compact_keeping(&[live]),
                Err(ArenaError::Stale),
                "stale roots must not be compacted"
            );
            assert_eq!(arena.get(kept[0]), Ok(&Term::int_literal(s_int, 2)));
        });
    }

    #[test]
    fn foreign_brand_rejected() {
        let s_int = int_sort();
        TermArena::with_session(|outer| {
            let outer_id = outer.intern(Term::int_literal(s_int, 5), None).expect("outer");
            let mut forged = TermArena::fresh(outer.generation());
            forged
                .intern(Term::int_literal(s_int, 6), None)
                .expect("forged slot");
            let forged_id = TermId::new(outer_id.raw(), forged.brand, forged.generation);
            assert_eq!(outer.get(forged_id), Err(ArenaError::ForeignBrand));
            assert_eq!(outer.get(outer_id), Ok(&Term::int_literal(s_int, 5)));
        });
    }

    #[test]
    fn out_of_range_id_rejected() {
        let s_int = int_sort();
        TermArena::with_session(|arena| {
            let id = arena.intern(Term::int_literal(s_int, 5), None).expect("id");
            let bogus = TermId::new(id.raw() + 7, arena.brand, arena.generation);
            assert_eq!(arena.get(bogus), Err(ArenaError::OutOfRange));
        });
    }

    #[test]
    fn roots_remap_to_equal_terms() {
        let s_int = int_sort();
        TermArena::with_session(|arena| {
            let terms: Vec<Term> = (0..8).map(|i| Term::int_literal(s_int, i)).collect();
            let ids: Vec<_> = terms
                .iter()
                .map(|t| arena.intern(t.clone(), None).expect("intern"))
                .collect();
            let roots = [ids[6], ids[1], ids[6], ids[3]];
            let kept = arena.compact_keeping(&roots).expect("compaction");
            assert_eq!(arena.len(), 3);
            assert_eq!(kept[0], kept[2], "duplicate roots share one slot");
            for (new_id, old_idx) in kept.iter().zip([6_usize, 1, 6, 3]) {
                assert_eq!(arena.get(*new_id), Ok(&terms[old_idx]));
                assert_eq!(new_id.generation(), 1);
            }
            let again = arena
                .intern(terms[1].clone(), None)
                .expect("re-intern kept");
            assert_eq!(again, kept[1], "interning a kept term returns its remapped id");
        });
    }

    #[test]
    fn generation_exhaustion_is_error() {
        let s_int = int_sort();
        TermArena::with_session_at_generation(u32::MAX, |arena| {
            let id = arena.intern(Term::int_literal(s_int, 1), None).expect("id");
            let err = arena.compact_keeping(&[id]).expect_err("generation exhausted");
            assert_eq!(err, ArenaError::GenerationExhausted);
            assert_eq!(StopReason::from(err), StopReason::Incomplete);
            assert_eq!(arena.get(id), Ok(&Term::int_literal(s_int, 1)), "arena unchanged");
        });
    }

    #[test]
    fn arena_charges_new_slots_to_poll_tracker() {
        let s_int = int_sort();
        let budget = ExecutionBudget {
            max_memory_bytes: Some(ARENA_ENTRY_BYTES * 2),
            ..ExecutionBudget::default()
        };
        let mut polls = PollTracker::new(budget);

        TermArena::with_session(|arena| {
            let a = arena
                .intern(Term::int_literal(s_int, 1), Some(&mut polls))
                .expect("slot 1");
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

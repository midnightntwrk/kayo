//! Lock-free-on-hit shared baseline definition pool eliminating duplicate baseline copies.

use std::convert::Infallible;
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use kayo_kore::ContentDigest;
use rustc_hash::FxHashMap;

struct DefinitionSlot<D> {
    ready: OnceLock<Arc<D>>,
    init_lock: Mutex<()>,
}

impl<D> DefinitionSlot<D> {
    const fn empty() -> Self {
        Self {
            ready: OnceLock::new(),
            init_lock: Mutex::new(()),
        }
    }

    fn from_ready(definition: Arc<D>) -> Self {
        let ready = OnceLock::new();
        let _ = ready.set(definition);
        Self {
            ready,
            init_lock: Mutex::new(()),
        }
    }
}

/// Concurrent pool sharing one compiled or internalized definition `Arc<D>` per [`ContentDigest`].
///
/// The map lock is held only for O(1) slot lookup/insertion and is never held across compilation,
/// internalization, or I/O. Concurrent callers for the same digest serialize on that digest's own
/// slot and receive [`Arc::ptr_eq`]-identical handles, while distinct digests initialize in parallel.
pub struct SharedDefinitionPool<D> {
    slots: Mutex<FxHashMap<ContentDigest, Arc<DefinitionSlot<D>>>>,
}

impl<D> Default for SharedDefinitionPool<D> {
    fn default() -> Self {
        Self::new()
    }
}

impl<D> fmt::Debug for SharedDefinitionPool<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SharedDefinitionPool")
            .field("cached_definitions", &self.len())
            .finish()
    }
}

impl<D> SharedDefinitionPool<D> {
    /// Creates an empty shared definition pool.
    #[must_use]
    pub fn new() -> Self {
        Self {
            slots: Mutex::new(FxHashMap::default()),
        }
    }

    /// Returns the shared definition for `digest`, initializing it at most once via `init`.
    ///
    /// Cache hits read the per-key [`OnceLock`] without taking the initialization mutex.
    /// The map lock is always dropped before `init` executes.
    ///
    /// # Errors
    /// Returns any error produced by `init` if initialization fails.
    pub fn get_or_try_init<E, F>(&self, digest: ContentDigest, init: F) -> Result<Arc<D>, E>
    where
        F: FnOnce() -> Result<D, E>,
    {
        let slot = {
            let mut guard = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
            Arc::clone(
                guard
                    .entry(digest)
                    .or_insert_with(|| Arc::new(DefinitionSlot::empty())),
            )
        };

        if let Some(existing) = slot.ready.get() {
            return Ok(Arc::clone(existing));
        }

        let result = {
            let _init_guard = slot
                .init_lock
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            if let Some(existing) = slot.ready.get() {
                Ok(Arc::clone(existing))
            } else {
                init().map(|definition| {
                    let shared = Arc::new(definition);
                    let _ = slot.ready.set(Arc::clone(&shared));
                    shared
                })
            }
        };

        if result.is_err() {
            let mut guard = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
            let should_remove = guard.get(&digest).is_some_and(|entry| {
                Arc::ptr_eq(entry, &slot)
                    && entry.ready.get().is_none()
                    && Arc::strong_count(entry) == 2
            });
            if should_remove {
                guard.remove(&digest);
            }
        }

        result
    }

    /// Infallible convenience wrapper around [`Self::get_or_try_init`].
    #[must_use]
    pub fn get_or_init<F>(&self, digest: ContentDigest, init: F) -> Arc<D>
    where
        F: FnOnce() -> D,
    {
        match self.get_or_try_init::<Infallible, _>(digest, || Ok(init())) {
            Ok(shared) => shared,
            Err(never) => match never {},
        }
    }

    /// Inserts an already-constructed `Arc<D>` if no initialized definition exists for `digest`,
    /// returning the shared handle stored in the pool.
    #[must_use]
    pub fn insert(&self, digest: ContentDigest, definition: Arc<D>) -> Arc<D> {
        let slot = Arc::clone(
            self.slots
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .entry(digest)
                .or_insert_with(|| Arc::new(DefinitionSlot::from_ready(Arc::clone(&definition)))),
        );

        if let Some(existing) = slot.ready.get() {
            return Arc::clone(existing);
        }

        let _init_guard = slot
            .init_lock
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(existing) = slot.ready.get() {
            Arc::clone(existing)
        } else {
            let _ = slot.ready.set(Arc::clone(&definition));
            definition
        }
    }

    /// Returns the cached definition for `digest` if it has finished initializing.
    #[must_use]
    pub fn get(&self, digest: &ContentDigest) -> Option<Arc<D>> {
        let slot = {
            let guard = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
            guard.get(digest).cloned()
        };
        slot.and_then(|entry| entry.ready.get().cloned())
    }

    /// Removes `digest` from the pool, returning the evicted handle if it was initialized.
    #[must_use]
    pub fn evict(&self, digest: &ContentDigest) -> Option<Arc<D>> {
        let removed = {
            let mut guard = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
            guard.remove(digest)
        };
        removed.and_then(|entry| entry.ready.get().cloned())
    }

    /// Returns the number of initialized definitions currently cached in the pool.
    #[must_use]
    pub fn len(&self) -> usize {
        let guard = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
        guard
            .values()
            .filter(|slot| slot.ready.get().is_some())
            .count()
    }

    /// Returns `true` when no initialized definitions are cached in the pool.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the deterministically sorted digests of all initialized definitions in the pool.
    #[must_use]
    pub fn cached_digests(&self) -> Vec<ContentDigest> {
        let mut digests: Vec<ContentDigest> = {
            let guard = self.slots.lock().unwrap_or_else(PoisonError::into_inner);
            guard
                .iter()
                .filter_map(|(&digest, slot)| slot.ready.get().map(|_| digest))
                .collect()
        };
        digests.sort();
        digests
    }
}

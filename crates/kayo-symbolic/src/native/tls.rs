//! Consolidated per-thread execution state swapped atomically via a single RAII guard.

use std::cell::RefCell;
use std::marker::PhantomData;

use crate::request::ReadingPolicy;

/// Consolidated per-thread symbolic execution state swapped as a single unit across scopes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecutionTlsState {
    /// Active reading policy controlling ambiguous or open symbolic readings.
    pub reading_policy: ReadingPolicy,
    /// Count of uncached SMT queries issued in this scope.
    pub smt_queries: u64,
}

impl Default for ExecutionTlsState {
    fn default() -> Self {
        Self::new(ReadingPolicy::strict())
    }
}

impl ExecutionTlsState {
    /// Creates a clean execution state with `reading_policy` and zeroed counters.
    #[must_use]
    pub const fn new(reading_policy: ReadingPolicy) -> Self {
        Self {
            reading_policy,
            smt_queries: 0,
        }
    }
}

thread_local! {
    static EXECUTION_TLS: RefCell<ExecutionTlsState> = RefCell::new(ExecutionTlsState::default());
}

/// Consolidated namespace for interacting with the current thread's [`ExecutionTlsState`].
#[derive(Clone, Copy, Debug)]
pub struct ExecutionTls;

impl ExecutionTls {
    /// Swaps the current thread's [`ExecutionTlsState`] with `next` in one atomic replacement.
    ///
    /// Returns an [`ExecutionTlsGuard`] that restores the previous state unconditionally on drop.
    pub fn swap(next: ExecutionTlsState) -> ExecutionTlsGuard {
        ExecutionTlsGuard::swap(next)
    }

    /// Executes `f` inside an isolated [`ExecutionTlsState`] scope, restoring the previous state
    /// even on panic, and returns `(result, child_state)`.
    pub fn with_scope<R>(
        next: ExecutionTlsState,
        f: impl FnOnce() -> R,
    ) -> (R, ExecutionTlsState) {
        with_execution_scope(next, f)
    }

    /// Returns a cloned snapshot of the current thread's [`ExecutionTlsState`].
    #[must_use]
    pub fn snapshot() -> ExecutionTlsState {
        EXECUTION_TLS.with(|slot| *slot.borrow())
    }

    /// Returns the active [`ReadingPolicy`] for the current thread.
    #[must_use]
    pub fn reading_policy() -> ReadingPolicy {
        EXECUTION_TLS.with(|slot| slot.borrow().reading_policy)
    }

    /// Returns the number of SMT queries recorded in the current scope.
    #[must_use]
    pub fn smt_queries() -> u64 {
        EXECUTION_TLS.with(|slot| slot.borrow().smt_queries)
    }

    /// Increments the active scope's SMT query counter by one.
    pub fn record_smt_query() {
        record_smt_query();
    }
}

/// RAII scope guard that swaps the thread-local [`ExecutionTlsState`] in a single operation and
/// unconditionally restores the prior state on drop (including during unwinding).
#[must_use = "dropping ExecutionTlsGuard immediately restores the previous execution TLS state"]
#[derive(Debug)]
pub struct ExecutionTlsGuard {
    previous: Option<ExecutionTlsState>,
    _not_send_sync: PhantomData<*const ()>,
}

impl ExecutionTlsGuard {
    /// Atomically replaces the current thread's [`ExecutionTlsState`] with `next`, returning a
    /// guard that restores the prior state on drop or when consumed via [`Self::take_state`].
    pub fn swap(next: ExecutionTlsState) -> Self {
        let previous = EXECUTION_TLS.with(|slot| slot.replace(next));
        Self {
            previous: Some(previous),
            _not_send_sync: PhantomData,
        }
    }

    /// Restores the parent [`ExecutionTlsState`] and returns the child scope's collected state.
    #[must_use]
    pub fn take_state(mut self) -> ExecutionTlsState {
        let previous = self.previous.take().unwrap_or_default();
        EXECUTION_TLS.with(|slot| slot.replace(previous))
    }
}

impl Drop for ExecutionTlsGuard {
    fn drop(&mut self) {
        if let Some(previous) = self.previous.take() {
            let _ = EXECUTION_TLS.with(|slot| slot.replace(previous));
        }
    }
}

/// Runs `f` with `next` installed as the thread-local [`ExecutionTlsState`], restores the parent
/// state unconditionally (even on panic), and returns `(result, collected_child_state)`.
pub fn with_execution_scope<R>(
    next: ExecutionTlsState,
    f: impl FnOnce() -> R,
) -> (R, ExecutionTlsState) {
    let guard = ExecutionTlsGuard::swap(next);
    let result = f();
    let collected = guard.take_state();
    (result, collected)
}

/// Increments the current scope's `smt_queries` counter by one.
pub fn record_smt_query() {
    EXECUTION_TLS.with(|slot| {
        let mut state = slot.borrow_mut();
        state.smt_queries = state.smt_queries.saturating_add(1);
    });
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use crate::native::tls::{
        ExecutionTls, ExecutionTlsGuard, ExecutionTlsState, record_smt_query, with_execution_scope,
    };
    use crate::request::ReadingPolicy;

    #[test]
    fn nested_execution_tls_scopes_isolate_state_and_restore_parent() {
        let parent_guard = ExecutionTls::swap(ExecutionTlsState::new(ReadingPolicy::strict()));

        record_smt_query();

        let child_cfg = ExecutionTlsState::new(ReadingPolicy::strict_abort_open());
        let (child_value, child_state) = with_execution_scope(child_cfg, || {
            assert_eq!(
                ExecutionTls::reading_policy(),
                ReadingPolicy::strict_abort_open()
            );
            assert_eq!(ExecutionTls::smt_queries(), 0);
            record_smt_query();
            record_smt_query();
            42_u32
        });

        assert_eq!(child_value, 42);
        assert_eq!(child_state.reading_policy, ReadingPolicy::strict_abort_open());
        assert_eq!(child_state.smt_queries, 2);

        assert_eq!(ExecutionTls::reading_policy(), ReadingPolicy::strict());
        assert_eq!(ExecutionTls::smt_queries(), 1);

        let parent_state = parent_guard.take_state();
        assert_eq!(parent_state.smt_queries, 1);
    }

    #[test]
    fn execution_tls_guard_restores_parent_state_across_panic() {
        let outer_guard = ExecutionTlsGuard::swap(ExecutionTlsState::new(ReadingPolicy::strict()));
        record_smt_query();

        let panicked = catch_unwind(AssertUnwindSafe(|| {
            let _ = with_execution_scope(ExecutionTlsState::new(ReadingPolicy::permissive()), || {
                record_smt_query();
                record_smt_query();
                panic!("simulated inner failure");
            });
        }));
        assert!(panicked.is_err());

        assert_eq!(ExecutionTls::reading_policy(), ReadingPolicy::strict());
        assert_eq!(ExecutionTls::smt_queries(), 1);

        let outer_state = outer_guard.take_state();
        assert_eq!(outer_state.smt_queries, 1);
    }
}

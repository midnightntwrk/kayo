//! Consolidated per-thread execution state swapped atomically via a single RAII guard.
//!
//! Replaces scattered thread-local flags and nested isolation guards with one thread-local
//! [`ExecutionTlsState`] swapped in a single [`std::cell::RefCell::replace`] and restored
//! unconditionally on drop, including across stack unwinding.

use std::cell::RefCell;
use std::marker::PhantomData;

use crate::request::{ConsultedBucket, CoverageConfig, ReadingPolicy};

/// Consolidated per-thread symbolic execution state swapped as a single unit across scopes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecutionTlsState {
    /// Active reading policy controlling ambiguous or open symbolic readings.
    pub reading_policy: ReadingPolicy,
    /// Whether dense rule-hit recording is active in this scope.
    pub coverage_enabled: bool,
    /// Whether consulted-bucket recording is active in this scope.
    pub track_consulted_buckets: bool,
    /// Count of uncached SMT queries issued in this scope.
    pub smt_queries: u64,
    /// Count of matching/simplification polls executed in this scope.
    pub active_polls: u64,
    /// Dense rule indices hit while [`Self::coverage_enabled`] is `true`.
    pub hit_rules: Vec<u32>,
    /// Rule buckets consulted while [`Self::track_consulted_buckets`] is `true`.
    pub consulted_buckets: Vec<ConsultedBucket>,
}

impl Default for ExecutionTlsState {
    fn default() -> Self {
        Self::new(ReadingPolicy::strict())
    }
}

impl ExecutionTlsState {
    /// Creates a clean execution state with `reading_policy`, zeroed counters, and coverage off.
    #[must_use]
    pub const fn new(reading_policy: ReadingPolicy) -> Self {
        Self {
            reading_policy,
            coverage_enabled: false,
            track_consulted_buckets: false,
            smt_queries: 0,
            active_polls: 0,
            hit_rules: Vec::new(),
            consulted_buckets: Vec::new(),
        }
    }

    /// Creates an execution state configured from `reading_policy` and `coverage`.
    #[must_use]
    pub const fn from_coverage_config(
        reading_policy: ReadingPolicy,
        coverage: CoverageConfig,
    ) -> Self {
        Self {
            reading_policy,
            coverage_enabled: coverage.track_rule_hits,
            track_consulted_buckets: coverage.track_consulted_buckets,
            smt_queries: 0,
            active_polls: 0,
            hit_rules: Vec::new(),
            consulted_buckets: Vec::new(),
        }
    }

    /// Enables or disables rule-hit recording for this scope.
    #[must_use]
    pub const fn with_coverage(mut self, enabled: bool) -> Self {
        self.coverage_enabled = enabled;
        self
    }

    /// Enables or disables consulted-bucket recording for this scope.
    #[must_use]
    pub const fn with_consulted_buckets(mut self, enabled: bool) -> Self {
        self.track_consulted_buckets = enabled;
        self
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
        EXECUTION_TLS.with(|slot| slot.borrow().clone())
    }

    /// Returns the active [`ReadingPolicy`] for the current thread.
    #[must_use]
    pub fn reading_policy() -> ReadingPolicy {
        EXECUTION_TLS.with(|slot| slot.borrow().reading_policy)
    }

    /// Returns `true` when rule-hit coverage tracking is active in the current scope.
    #[must_use]
    pub fn coverage_enabled() -> bool {
        EXECUTION_TLS.with(|slot| slot.borrow().coverage_enabled)
    }

    /// Returns `true` when consulted-bucket tracking is active in the current scope.
    #[must_use]
    pub fn track_consulted_buckets() -> bool {
        EXECUTION_TLS.with(|slot| slot.borrow().track_consulted_buckets)
    }

    /// Returns the number of SMT queries recorded in the current scope.
    #[must_use]
    pub fn smt_queries() -> u64 {
        EXECUTION_TLS.with(|slot| slot.borrow().smt_queries)
    }

    /// Returns the number of matching/simplification polls recorded in the current scope.
    #[must_use]
    pub fn active_polls() -> u64 {
        EXECUTION_TLS.with(|slot| slot.borrow().active_polls)
    }

    /// Increments the active scope's SMT query counter by one.
    pub fn record_smt_query() {
        record_smt_query();
    }

    /// Increments the active scope's poll counter by one.
    pub fn record_poll() {
        record_poll();
    }

    /// Records a hit rule identifier when [`ExecutionTlsState::coverage_enabled`] is `true`.
    pub fn record_rule_hit(rule_id: u32) {
        record_rule_hit(rule_id);
    }

    /// Records a consulted rule bucket when [`ExecutionTlsState::track_consulted_buckets`] is `true`.
    pub fn record_consulted_bucket(bucket: ConsultedBucket) {
        record_consulted_bucket(bucket);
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

/// Increments the current scope's `active_polls` counter by one.
pub fn record_poll() {
    EXECUTION_TLS.with(|slot| {
        let mut state = slot.borrow_mut();
        state.active_polls = state.active_polls.saturating_add(1);
    });
}

/// Records `rule_id` in `hit_rules` when `coverage_enabled` is active in the current scope.
pub fn record_rule_hit(rule_id: u32) {
    EXECUTION_TLS.with(|slot| {
        let mut state = slot.borrow_mut();
        if state.coverage_enabled {
            state.hit_rules.push(rule_id);
        }
    });
}

/// Records `bucket` in `consulted_buckets` when `track_consulted_buckets` is active.
pub fn record_consulted_bucket(bucket: ConsultedBucket) {
    EXECUTION_TLS.with(|slot| {
        let mut state = slot.borrow_mut();
        if state.track_consulted_buckets {
            state.consulted_buckets.push(bucket);
        }
    });
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use crate::native::tls::{
        ExecutionTls, ExecutionTlsGuard, ExecutionTlsState, record_consulted_bucket, record_poll,
        record_rule_hit, record_smt_query, with_execution_scope,
    };
    use crate::request::{ConsultedBucket, CoverageConfig, ReadingPolicy, TheoryKind};

    #[test]
    fn nested_execution_tls_scopes_isolate_state_and_restore_parent() {
        let parent_cfg = ExecutionTlsState::from_coverage_config(
            ReadingPolicy::strict(),
            CoverageConfig::pruning_summary(),
        );
        let parent_guard = ExecutionTls::swap(parent_cfg);

        record_rule_hit(10);
        record_consulted_bucket(ConsultedBucket::new(TheoryKind::Rewrite, 1, 50));
        record_smt_query();
        record_poll();

        let child_cfg = ExecutionTlsState::new(ReadingPolicy::strict_abort_open())
            .with_coverage(true)
            .with_consulted_buckets(false);
        let (child_value, child_state) = with_execution_scope(child_cfg, || {
            assert_eq!(
                ExecutionTls::reading_policy(),
                ReadingPolicy::strict_abort_open()
            );
            assert!(ExecutionTls::coverage_enabled());
            assert!(!ExecutionTls::track_consulted_buckets());
            assert_eq!(ExecutionTls::smt_queries(), 0);
            assert_eq!(ExecutionTls::active_polls(), 0);

            record_rule_hit(99);
            record_consulted_bucket(ConsultedBucket::new(TheoryKind::Function, 2, 10));
            record_smt_query();
            record_smt_query();
            record_poll();
            record_poll();
            record_poll();
            42_u32
        });

        assert_eq!(child_value, 42);
        assert_eq!(child_state.reading_policy, ReadingPolicy::strict_abort_open());
        assert_eq!(child_state.hit_rules, vec![99]);
        assert!(child_state.consulted_buckets.is_empty());
        assert_eq!(child_state.smt_queries, 2);
        assert_eq!(child_state.active_polls, 3);

        assert_eq!(ExecutionTls::reading_policy(), ReadingPolicy::strict());
        assert_eq!(ExecutionTls::smt_queries(), 1);
        assert_eq!(ExecutionTls::active_polls(), 1);
        record_rule_hit(11);

        let parent_state = parent_guard.take_state();
        assert_eq!(parent_state.hit_rules, vec![10, 11]);
        assert_eq!(
            parent_state.consulted_buckets,
            vec![ConsultedBucket::new(TheoryKind::Rewrite, 1, 50)]
        );
        assert_eq!(parent_state.smt_queries, 1);
        assert_eq!(parent_state.active_polls, 1);
    }

    #[test]
    fn execution_tls_guard_restores_parent_state_across_panic() {
        let outer_guard = ExecutionTlsGuard::swap(
            ExecutionTlsState::new(ReadingPolicy::strict()).with_coverage(true),
        );
        record_rule_hit(7);
        record_smt_query();

        let panicked = catch_unwind(AssertUnwindSafe(|| {
            let _ = with_execution_scope(
                ExecutionTlsState::new(ReadingPolicy::permissive())
                    .with_coverage(true)
                    .with_consulted_buckets(true),
                || {
                    record_rule_hit(777);
                    record_consulted_bucket(ConsultedBucket::new(TheoryKind::Ceil, 9, 0));
                    record_smt_query();
                    record_smt_query();
                    panic!("simulated inner failure");
                },
            );
        }));
        assert!(panicked.is_err());

        assert_eq!(ExecutionTls::reading_policy(), ReadingPolicy::strict());
        assert!(ExecutionTls::coverage_enabled());
        assert!(!ExecutionTls::track_consulted_buckets());
        assert_eq!(ExecutionTls::smt_queries(), 1);

        let outer_state = outer_guard.take_state();
        assert_eq!(outer_state.hit_rules, vec![7]);
        assert!(outer_state.consulted_buckets.is_empty());
        assert_eq!(outer_state.smt_queries, 1);
    }
}

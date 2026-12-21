#![forbid(unsafe_code)]
//! Strictly-symbolic execution engine, immutable runtime configuration, shared definition pool,
//! compact 48-byte term kernel, and sound dependency-tracked pruning.

pub mod config;
pub mod engine;
pub mod external_hooks;
pub mod native;
pub mod pool;
pub mod request;

pub use config::{
    ObservationalConfig, RequestCacheKey, RuntimeConfig, SmtMode, TelemetryVerbosity,
};
pub use engine::{RecordedRun, ScriptedSymbolicEngine, SymbolicEngine};
pub use external_hooks::{
    ExternalHookFn, ExternalHookRegistry, ExternalHookValue, decode_guest_hook_args,
    decode_guest_hook_response, encode_guest_hook_args, encode_guest_hook_response,
};
pub use native::native_engine::{
    NativeSymbolicEngine, internalize_kore_definition, internalize_kore_pattern,
};
pub use pool::SharedDefinitionPool;
pub use request::{
    ConsultedBucket, CoverageConfig, EvalTrace, ExecutionBudget, PollProfile, ReadingPolicy,
    RulePollProfile, RunOutcome, RunRequest, SearchMode, StopReason, SymbolPollProfile,
    SymbolicError, TheoryKind,
};

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Barrier, Mutex, PoisonError};
    use std::thread;
    use std::time::Duration;

    use kayo_kore::{Identifier, Pattern, Sort, digest_bytes};
    use kayo_telemetry::{NullTelemetrySink, TelemetryEvent, TelemetrySink};

    use crate::{
        ConsultedBucket, CoverageConfig, EvalTrace, ExecutionBudget, ObservationalConfig,
        ReadingPolicy, RequestCacheKey, RunOutcome, RunRequest, RuntimeConfig,
        ScriptedSymbolicEngine, SearchMode, SharedDefinitionPool, SmtMode, StopReason,
        SymbolicEngine, SymbolicError, TelemetryVerbosity, TheoryKind,
    };

    struct RecordingTelemetrySink {
        events: Mutex<Vec<TelemetryEvent>>,
    }

    impl RecordingTelemetrySink {
        fn new() -> Self {
            Self {
                events: Mutex::new(Vec::new()),
            }
        }

        fn snapshot(&self) -> Vec<TelemetryEvent> {
            let guard = self.events.lock().unwrap_or_else(PoisonError::into_inner);
            guard.clone()
        }
    }

    impl TelemetrySink for RecordingTelemetrySink {
        fn record(&self, event: TelemetryEvent) {
            let mut guard = self.events.lock().unwrap_or_else(PoisonError::into_inner);
            guard.push(event);
        }
    }

    fn int_dv(value: &str) -> Pattern {
        Pattern::DomainValue {
            sort: Sort::Actual {
                name: Identifier::new("SortInt"),
                args: Box::new([]),
            },
            value: value.to_owned(),
        }
    }

    #[test]
    fn default_coverage_keeps_trace_retention_disabled() {
        let cov = CoverageConfig::default();
        assert!(!cov.retain_trace);
        assert!(!cov.track_rule_hits);
        assert!(!cov.track_consulted_buckets);
        assert!(!cov.is_enabled());

        let req = RunRequest::single_path(int_dv("0"))
            .with_budget(ExecutionBudget::unbounded().with_max_steps(100).with_max_polls(10_000))
            .with_coverage(cov);
        assert_eq!(req.budget.max_steps, Some(100));
        assert_eq!(req.budget.max_polls, Some(10_000));
        assert_eq!(req.reading_policy, ReadingPolicy::strict());
    }

    #[test]
    fn runtime_config_semantic_digest_tracks_semantic_knobs_and_ignores_observational_knobs() {
        let base = RuntimeConfig::new()
            .with_reading_policy(ReadingPolicy::strict())
            .with_budget(ExecutionBudget::unbounded().with_max_steps(500).with_max_polls(5_000))
            .with_smt_mode(SmtMode::Disabled)
            .with_self_check(false);
        let base_digest = base.semantic_digest();

        let with_obs = base
            .clone()
            .with_observational(ObservationalConfig {
                telemetry_verbosity: TelemetryVerbosity::Detailed,
                wall_deadline: Some(Duration::from_secs(30)),
            })
            .with_budget(
                base.default_budget
                    .with_wall_deadline(Duration::from_millis(250)),
            );
        assert_eq!(base_digest, with_obs.semantic_digest());

        let changed_policy = base
            .clone()
            .with_reading_policy(ReadingPolicy::permissive());
        assert_ne!(base_digest, changed_policy.semantic_digest());

        let changed_abort_open = base
            .clone()
            .with_reading_policy(ReadingPolicy::strict_abort_open());
        assert_ne!(base_digest, changed_abort_open.semantic_digest());

        let changed_smt = base.clone().with_smt_mode(SmtMode::Z3 {
            rlimit: 370_000,
            timeout_ms: None,
        });
        assert_ne!(base_digest, changed_smt.semantic_digest());

        let changed_smt_rlimit = base.clone().with_smt_mode(SmtMode::Z3 {
            rlimit: 740_000,
            timeout_ms: None,
        });
        assert_ne!(changed_smt.semantic_digest(), changed_smt_rlimit.semantic_digest());

        let changed_polls = base
            .clone()
            .with_budget(base.default_budget.with_max_polls(5_001));
        assert_ne!(base_digest, changed_polls.semantic_digest());

        let changed_steps = base
            .clone()
            .with_budget(base.default_budget.with_max_steps(501));
        assert_ne!(base_digest, changed_steps.semantic_digest());

        let changed_self_check = base.with_self_check(true);
        assert_ne!(base_digest, changed_self_check.semantic_digest());
    }

    #[test]
    fn request_cache_key_is_deterministic_sensitive_and_deadline_invariant() {
        let def_a = digest_bytes(b"definition-a");
        let def_b = digest_bytes(b"definition-b");
        let cfg = RuntimeConfig::new();
        let cfg_obs = cfg
            .clone()
            .with_telemetry_verbosity(TelemetryVerbosity::Detailed)
            .with_wall_deadline(Some(Duration::from_secs(60)));

        let base_req = RunRequest::final_states(int_dv("1"))
            .with_reading_policy(ReadingPolicy::strict())
            .with_budget(ExecutionBudget::unbounded().with_max_steps(20).with_max_polls(200))
            .with_coverage(CoverageConfig::pruning_summary())
            .with_state_matches(vec![int_dv("2"), int_dv("3")]);

        let key_base = RequestCacheKey::compute(def_a, &cfg, &base_req);
        assert_eq!(key_base, RequestCacheKey::compute(def_a, &cfg, &base_req));
        assert_eq!(key_base, RequestCacheKey::new(def_a, &cfg, &base_req).as_digest());

        let req_with_deadline = base_req
            .clone()
            .with_budget(base_req.budget.with_wall_deadline(Duration::from_secs(5)));
        assert_eq!(key_base, RequestCacheKey::compute(def_a, &cfg_obs, &req_with_deadline));

        assert_ne!(key_base, RequestCacheKey::compute(def_b, &cfg, &base_req));

        let diff_initial = RunRequest {
            initial: int_dv("99"),
            ..base_req.clone()
        };
        assert_ne!(key_base, RequestCacheKey::compute(def_a, &cfg, &diff_initial));

        let diff_mode = base_req.clone().with_search_mode(SearchMode::AllStates);
        assert_ne!(key_base, RequestCacheKey::compute(def_a, &cfg, &diff_mode));

        let diff_policy = base_req
            .clone()
            .with_reading_policy(ReadingPolicy::permissive());
        assert_ne!(key_base, RequestCacheKey::compute(def_a, &cfg, &diff_policy));

        let diff_matches_order = base_req
            .clone()
            .with_state_matches(vec![int_dv("3"), int_dv("2")]);
        assert_ne!(key_base, RequestCacheKey::compute(def_a, &cfg, &diff_matches_order));

        let diff_coverage = base_req
            .clone()
            .with_coverage(CoverageConfig::pruning_summary().with_retain_trace(true));
        assert_ne!(key_base, RequestCacheKey::compute(def_a, &cfg, &diff_coverage));

        let no_coverage = RunRequest {
            coverage: None,
            ..base_req
        };
        assert_ne!(key_base, RequestCacheKey::compute(def_a, &cfg, &no_coverage));
    }

    #[test]
    fn shared_definition_pool_initializes_same_digest_once_across_threads() {
        let pool = Arc::new(SharedDefinitionPool::<String>::new());
        let digest = digest_bytes(b"baseline-definition");
        let init_calls = Arc::new(AtomicUsize::new(0));
        let worker_count = 8;
        let start_barrier = Arc::new(Barrier::new(worker_count));

        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let pool = Arc::clone(&pool);
            let calls = Arc::clone(&init_calls);
            let barrier = Arc::clone(&start_barrier);
            handles.push(thread::spawn(move || {
                barrier.wait();
                pool.get_or_try_init::<&'static str, _>(digest, || {
                    calls.fetch_add(1, Ordering::SeqCst);
                    thread::sleep(Duration::from_millis(10));
                    Ok("shared-baseline".to_owned())
                })
                .expect("initializer succeeds")
            }));
        }

        let mut results = Vec::with_capacity(worker_count);
        for handle in handles {
            results.push(handle.join().expect("worker thread completes"));
        }

        assert_eq!(init_calls.load(Ordering::SeqCst), 1);
        assert_eq!(pool.len(), 1);
        assert!(!pool.is_empty());
        assert_eq!(pool.cached_digests(), vec![digest]);

        let first = &results[0];
        for entry in &results[1..] {
            assert!(Arc::ptr_eq(first, entry));
        }

        let fetched = pool.get(&digest).expect("cached definition is present");
        assert!(Arc::ptr_eq(first, &fetched));

        let evicted = pool.evict(&digest).expect("evict returns removed definition");
        assert!(Arc::ptr_eq(first, &evicted));
        assert!(pool.is_empty());
        assert!(pool.get(&digest).is_none());
    }

    #[test]
    fn shared_definition_pool_initializes_distinct_digests_concurrently_without_blocking() {
        let pool = Arc::new(SharedDefinitionPool::<u32>::new());
        let d1 = digest_bytes(b"definition-one");
        let d2 = digest_bytes(b"definition-two");
        let overlap_barrier = Arc::new(Barrier::new(2));

        let p1 = Arc::clone(&pool);
        let b1 = Arc::clone(&overlap_barrier);
        let t1 = thread::spawn(move || {
            p1.get_or_init(d1, || {
                b1.wait();
                1
            })
        });

        let p2 = Arc::clone(&pool);
        let b2 = Arc::clone(&overlap_barrier);
        let t2 = thread::spawn(move || {
            p2.get_or_init(d2, || {
                b2.wait();
                2
            })
        });

        let v1 = t1.join().expect("first init finishes");
        let v2 = t2.join().expect("second init finishes");
        assert_eq!(*v1, 1);
        assert_eq!(*v2, 2);
        assert_eq!(pool.len(), 2);
        let mut expected = vec![d1, d2];
        expected.sort();
        assert_eq!(pool.cached_digests(), expected);
    }

    #[test]
    fn shared_definition_pool_recovers_cleanly_after_failed_initialization() {
        let pool = SharedDefinitionPool::<String>::new();
        let digest = digest_bytes(b"flaky-definition");

        let failed = pool.get_or_try_init(digest, || Err("transient error"));
        assert!(failed.is_err());
        assert!(pool.is_empty());
        assert!(pool.get(&digest).is_none());

        let loaded = pool
            .get_or_try_init::<&'static str, _>(digest, || Ok("recovered".to_owned()))
            .expect("retry succeeds");
        assert_eq!(loaded.as_str(), "recovered");
        assert_eq!(pool.len(), 1);
    }

    #[test]
    fn reading_policy_strict_enforces_proof_safety() {
        assert_eq!(
            ReadingPolicy::strict(),
            ReadingPolicy {
                allow_implementation_choice: false,
                fail_on_open_reading: false,
            }
        );
        assert!(ReadingPolicy::strict().is_proof_safe());
        assert!(ReadingPolicy::strict_abort_open().is_proof_safe());
        assert!(!ReadingPolicy::permissive().is_proof_safe());
        assert!(matches!(
            ReadingPolicy::permissive().require_proof_safe(),
            Err(SymbolicError::InvalidRequest(_))
        ));

        let engine = ScriptedSymbolicEngine::new(
            digest_bytes(b"policy-def"),
            RuntimeConfig::new().into_arc(),
        );
        let simplify_rejected = engine.simplify(
            &int_dv("10"),
            ReadingPolicy::permissive(),
            ExecutionBudget::unbounded(),
            &NullTelemetrySink,
        );
        assert!(matches!(
            simplify_rejected,
            Err(SymbolicError::InvalidRequest(_))
        ));
    }

    #[test]
    fn scripted_engine_routes_enforces_trace_retention_and_records_telemetry() {
        let def_digest = digest_bytes(b"scripted-def");
        let config = RuntimeConfig::new()
            .with_telemetry_verbosity(TelemetryVerbosity::Detailed)
            .into_arc();

        let bucket = ConsultedBucket::new(TheoryKind::Function, 7, 50);
        let req_no_trace = RunRequest::single_path(int_dv("10"))
            .with_coverage(CoverageConfig::pruning_summary())
            .push_state_match(int_dv("42"));
        let req_with_trace = req_no_trace
            .clone()
            .with_coverage(CoverageConfig::pruning_summary().with_retain_trace(true));

        let full_outcome = RunOutcome {
            states: vec![int_dv("42")],
            stop_reason: StopReason::Finished,
            stop_detail: None,
            steps: 3,
            polls: 19,
            trace: Some(EvalTrace {
                hit_rules: vec![1, 4],
                consulted_buckets: vec![bucket],
                retained_states: vec![int_dv("10"), int_dv("20"), int_dv("42")],
                poll_profile: None,
            }),
        };

        let engine = ScriptedSymbolicEngine::new(def_digest, Arc::clone(&config))
            .with_response_for(&req_no_trace, full_outcome.clone())
            .with_response_for(&req_with_trace, full_outcome);

        let sink = RecordingTelemetrySink::new();
        let outcome_no_trace = engine
            .run(&req_no_trace, &sink)
            .expect("scripted run succeeds");
        assert_eq!(outcome_no_trace.states, vec![int_dv("42")]);
        let trace_no_states = outcome_no_trace.trace.expect("coverage trace present");
        assert_eq!(trace_no_states.hit_rules, vec![1, 4]);
        assert_eq!(trace_no_states.consulted_buckets, vec![bucket]);
        assert!(trace_no_states.retained_states.is_empty());

        let outcome_with_trace = engine
            .run(&req_with_trace, &sink)
            .expect("scripted run with trace succeeds");
        let trace_with_states = outcome_with_trace.trace.expect("coverage trace present");
        assert_eq!(trace_with_states.retained_states.len(), 3);

        let simplify_ok = engine
            .simplify(
                &int_dv("10"),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_polls(100),
                &sink,
            )
            .expect("proof-safe simplify succeeds");
        assert_eq!(simplify_ok.stop_reason, StopReason::Finished);

        let recorded = engine.recorded_runs();
        assert_eq!(recorded.len(), 3);
        assert_eq!(recorded[0].state_match_count, 1);
        assert_eq!(recorded[2].budget.max_steps, Some(0));

        let events = sink.snapshot();
        assert_eq!(events.len(), 6);
        assert_eq!(events[0].stage, "symbolic.run");
        assert_eq!(events[1].stage, "symbolic.polls");
        assert_eq!(events[1].count, Some(19));
    }
}

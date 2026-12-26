//! Unified [`SymbolicEngine`] contract.

use std::sync::Arc;
#[cfg(test)]
use std::sync::{Mutex, PoisonError};

use kayo_kore::{ContentDigest, Pattern};
use kayo_telemetry::TelemetrySink;
#[cfg(test)]
use kayo_telemetry::{MonotonicClock, TelemetryEvent};
#[cfg(test)]
use rustc_hash::FxHashMap;

#[cfg(test)]
use crate::config::{RequestCacheKey, TelemetryVerbosity};
use crate::config::RuntimeConfig;
#[cfg(test)]
use crate::request::{SearchMode, StopReason};
use crate::request::{
    CoverageConfig, EvalTrace, ExecutionBudget, ReadingPolicy, RunOutcome, RunRequest,
    SymbolicError,
};

/// Per-run symbolic execution engine boundary.
pub trait SymbolicEngine: Send + Sync {
    /// Returns the canonical content digest of the loaded definition.
    fn definition_digest(&self) -> ContentDigest;

    /// Returns the immutable runtime configuration governing this engine.
    fn config(&self) -> &Arc<RuntimeConfig>;

    /// Executes one orthogonal [`RunRequest`] without per-step adapter indirection.
    ///
    /// # Errors
    /// Returns an error if the request configuration is ill-formed or the solver fails.
    fn run(
        &self,
        request: &RunRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<RunOutcome, SymbolicError>;

    /// Simplifies a single pattern under a proof-safe reading policy.
    ///
    /// # Errors
    /// Returns [`SymbolicError::InvalidRequest`] if `policy` permits implementation-chosen
    /// readings, or propagates any underlying engine error.
    fn simplify(
        &self,
        pattern: &Pattern,
        policy: ReadingPolicy,
        budget: ExecutionBudget,
        telemetry: &dyn TelemetrySink,
    ) -> Result<RunOutcome, SymbolicError> {
        policy.require_proof_safe()?;
        let request = RunRequest::single_path(pattern.clone())
            .with_reading_policy(policy)
            .with_budget(ExecutionBudget {
                max_steps: Some(0),
                max_polls: budget.max_polls,
                max_memory_bytes: budget.max_memory_bytes,
                wall_deadline: budget.wall_deadline,
            });
        self.run(&request, telemetry)
    }
}

/// Summary of one invocation captured by [`ScriptedSymbolicEngine`].
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedRun {
    /// Canonical request cache key computed from `(definition_digest, config, request)`.
    pub cache_key: ContentDigest,
    /// Requested branch exploration strategy.
    pub search_mode: SearchMode,
    /// Requested reading policy.
    pub reading_policy: ReadingPolicy,
    /// Requested execution budget (including observational deadline as supplied).
    pub budget: ExecutionBudget,
    /// Requested coverage and trace configuration.
    pub coverage: Option<CoverageConfig>,
    /// Number of state-match target patterns supplied with the request.
    pub state_match_count: usize,
}

/// Deterministic test double implementing [`SymbolicEngine`] without compiling an external solver.
#[cfg(test)]
#[derive(Debug)]
pub struct ScriptedSymbolicEngine {
    definition_digest: ContentDigest,
    config: Arc<RuntimeConfig>,
    responses: FxHashMap<ContentDigest, RunOutcome>,
    fallback: Option<RunOutcome>,
    recorded: Mutex<Vec<RecordedRun>>,
}

#[cfg(test)]
impl ScriptedSymbolicEngine {
    /// Creates a new scripted engine bound to `definition_digest` and immutable `config`.
    #[must_use]
    pub fn new(definition_digest: ContentDigest, config: Arc<RuntimeConfig>) -> Self {
        Self {
            definition_digest,
            config,
            responses: FxHashMap::default(),
            fallback: None,
            recorded: Mutex::new(Vec::new()),
        }
    }

    /// Registers a scripted outcome keyed directly by [`RequestCacheKey`].
    #[must_use]
    pub fn with_response(mut self, cache_key: ContentDigest, outcome: RunOutcome) -> Self {
        self.responses.insert(cache_key, outcome);
        self
    }

    /// Registers a scripted outcome keyed by the computed cache key of `request`.
    #[must_use]
    pub fn with_response_for(mut self, request: &RunRequest, outcome: RunOutcome) -> Self {
        let key = RequestCacheKey::compute(self.definition_digest, &self.config, request);
        self.responses.insert(key, outcome);
        self
    }

    /// Sets the fallback outcome returned when no scripted response matches the request cache key.
    #[must_use]
    pub fn with_fallback(mut self, outcome: RunOutcome) -> Self {
        self.fallback = Some(outcome);
        self
    }

    /// Returns a snapshot of all recorded invocations in call order.
    #[must_use]
    pub fn recorded_runs(&self) -> Vec<RecordedRun> {
        let guard = self.recorded.lock().unwrap_or_else(PoisonError::into_inner);
        guard.clone()
    }

    /// Clears all recorded invocations.
    pub fn clear_recorded_runs(&self) {
        let mut guard = self.recorded.lock().unwrap_or_else(PoisonError::into_inner);
        guard.clear();
    }
}

#[cfg(test)]
impl SymbolicEngine for ScriptedSymbolicEngine {
    fn definition_digest(&self) -> ContentDigest {
        self.definition_digest
    }

    fn config(&self) -> &Arc<RuntimeConfig> {
        &self.config
    }

    fn run(
        &self,
        request: &RunRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<RunOutcome, SymbolicError> {
        let started = MonotonicClock::now();
        let cache_key = RequestCacheKey::compute(self.definition_digest, &self.config, request);
        {
            let mut guard = self.recorded.lock().unwrap_or_else(PoisonError::into_inner);
            guard.push(RecordedRun {
                cache_key,
                search_mode: request.search_mode,
                reading_policy: request.reading_policy,
                budget: request.budget,
                coverage: request.coverage,
                state_match_count: request.state_matches.len(),
            });
        }

        let mut outcome = self
            .responses
            .get(&cache_key)
            .cloned()
            .or_else(|| self.fallback.clone())
            .unwrap_or_else(|| RunOutcome {
                states: vec![request.initial.clone()],
                stop_reason: StopReason::Finished,
                stop_detail: None,
                steps: 0,
                polls: 1,
                trace: None,
            });

        outcome.trace = filter_trace_for_coverage(outcome.trace, request.coverage);

        let duration_micros = started.elapsed_micros();
        telemetry.record(TelemetryEvent::new(
            "symbolic.run",
            duration_micros,
            Some(outcome.steps),
        ));
        if self.config.observational.telemetry_verbosity == TelemetryVerbosity::Detailed {
            telemetry.record(TelemetryEvent::new(
                "symbolic.polls",
                duration_micros,
                Some(outcome.polls),
            ));
        }

        Ok(outcome)
    }
}

pub(crate) fn filter_trace_for_coverage(
    trace: Option<EvalTrace>,
    coverage: Option<CoverageConfig>,
) -> Option<EvalTrace> {
    let cov = coverage?;
    let mut trace = trace.unwrap_or_default();
    if !cov.track_rule_hits {
        trace.hit_rules.clear();
    }
    if !cov.track_consulted_buckets {
        trace.consulted_buckets.clear();
    }
    if !cov.retain_trace {
        trace.retained_states.clear();
    }
    if !cov.profile_polls {
        trace.poll_profile = None;
    }
    Some(trace)
}

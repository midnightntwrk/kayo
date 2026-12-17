//! Persistent `64 MiB`-stack Rayon worker pool, in-process direct symbolic evaluator backed by
//! [`CasStore`], and deterministic index-ordered parallel batch execution.

use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::ops::ControlFlow;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use kayo_bundle::{NullTelemetrySink, StageTimer, TelemetryEvent, TelemetrySink};
use kayo_kore::{ContentDigest, Pattern, digest_pattern, visit_pattern};
use kayo_symbolic::{
    EvalTrace, RequestCacheKey, RunOutcome, RunRequest, StopReason, SymbolicEngine,
};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

use crate::adapter::{AdapterRequest, AdapterResponse, AdapterStatus, PROTOCOL_VERSION};
use crate::cas::{ArtifactKind, CasStore, atomic_write, parse_digest_hex};
use crate::coverage::CoverageModel;
use crate::model::{
    ArtifactStore, CaseId, CheckDefinition, CheckError, CheckEvidence, CheckSummary, EvaluatorId,
    JudgePolicy, ProjectedValue, ProjectionKind, RunArtifact, Verdict, evaluate_check,
};

/// Fixed per-worker stack size (`64 MiB`) for the persistent check Rayon thread pool.
pub const CHECK_WORKER_STACK_BYTES: usize = 64 * 1024 * 1024;

const DIRECT_CACHE_KEY_DOMAIN: &[u8] = b"kayo-check:v1:direct-request-cache-key";
const OUTCOME_DIGEST_DOMAIN: &[u8] = b"kayo-check:v1:run-outcome-digest";
const REQUEST_CACHE_DIR: &str = "request-cache";

static CHECK_THREAD_POOL: OnceLock<Result<rayon::ThreadPool, String>> = OnceLock::new();
static NULL_TELEMETRY_SINK: NullTelemetrySink = NullTelemetrySink;

/// Returns the single process-wide persistent Rayon thread pool configured with `64 MiB` worker
/// stacks.
///
/// The pool is initialized lazily once per process and reused across all batches so checking never
/// spawns per-call OS threads.
///
/// # Errors
/// Returns [`CheckError::StoreIntegrity`] if the thread pool fails to initialize.
pub fn check_thread_pool() -> Result<&'static rayon::ThreadPool, CheckError> {
    let entry = CHECK_THREAD_POOL.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .thread_name(|idx| format!("kayo-check-{idx}"))
            .stack_size(CHECK_WORKER_STACK_BYTES)
            .build()
            .map_err(|err| format!("failed to build persistent check thread pool: {err}"))
    });
    match entry {
        Ok(pool) => Ok(pool),
        Err(message) => Err(CheckError::StoreIntegrity(message.clone())),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedDirectPayload {
    cache_key: ContentDigest,
    output_digest: ContentDigest,
    steps: u64,
    polls: u64,
    states: Vec<Pattern>,
    stop_reason: StopReason,
    trace: Option<EvalTrace>,
}

/// Result of executing a single case through [`DirectEvaluator`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectEvaluation {
    /// Request-derived content-addressed cache key used for CAS lookup.
    pub cache_key: ContentDigest,
    /// Raw execution artifact stored in [`CasStore`].
    pub artifact: RunArtifact,
    /// Terminal or matched output patterns produced by the symbolic engine.
    pub states: Vec<Pattern>,
    /// Why symbolic execution stopped.
    pub stop_reason: StopReason,
    /// Optional rule-hit and consulted-bucket trace captured when coverage was requested.
    pub trace: Option<EvalTrace>,
    /// `true` when served directly from [`CasStore`] without invoking [`SymbolicEngine::run`].
    pub cache_hit: bool,
}

/// In-process direct symbolic evaluator wrapping a shared [`SymbolicEngine`], a unified
/// [`CasStore`], and its [`EvaluatorId`].
///
/// Eliminates subprocess, shell, and runtime-bridge overhead by invoking [`SymbolicEngine::run`]
/// directly in-process on cache misses and serving verified artifacts from [`CasStore`] on hits.
pub struct DirectEvaluator {
    evaluator_id: EvaluatorId,
    engine: Arc<dyn SymbolicEngine>,
    cas: Arc<CasStore>,
}

impl DirectEvaluator {
    /// Creates a new in-process direct evaluator backed by `engine` and `cas`.
    #[must_use]
    pub fn new(
        evaluator_id: EvaluatorId,
        engine: Arc<dyn SymbolicEngine>,
        cas: Arc<CasStore>,
    ) -> Self {
        Self {
            evaluator_id,
            engine,
            cas,
        }
    }

    /// Returns this evaluator's unique [`EvaluatorId`].
    #[must_use]
    pub const fn evaluator_id(&self) -> &EvaluatorId {
        &self.evaluator_id
    }

    /// Returns the shared [`SymbolicEngine`] handle.
    #[must_use]
    pub const fn engine(&self) -> &Arc<dyn SymbolicEngine> {
        &self.engine
    }

    /// Returns the shared [`CasStore`] handle.
    #[must_use]
    pub const fn cas(&self) -> &Arc<CasStore> {
        &self.cas
    }

    /// Computes the evaluator-scoped content-addressed cache key derived from [`RequestCacheKey`].
    #[must_use]
    pub fn request_cache_key(&self, request: &RunRequest) -> ContentDigest {
        let base_key = RequestCacheKey::compute(
            self.engine.definition_digest(),
            self.engine.config(),
            request,
        );
        let evaluator_tag = self.evaluator_id.to_string();
        let mut hasher = blake3::Hasher::new();
        hasher.update(DIRECT_CACHE_KEY_DOMAIN);
        let tag_len = u64::try_from(evaluator_tag.len()).unwrap_or(u64::MAX);
        hasher.update(&tag_len.to_le_bytes());
        hasher.update(evaluator_tag.as_bytes());
        hasher.update(base_key.as_bytes());
        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
    }

    /// Evaluates `case` on `request`, checking [`CasStore`] first and invoking
    /// [`SymbolicEngine::run`] in-process only on a cache miss.
    ///
    /// # Errors
    /// Returns an error if CAS lookup/persistence fails or symbolic execution returns an error.
    pub fn evaluate_case(
        &self,
        case: &CaseId,
        request: &RunRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<DirectEvaluation, CheckError> {
        let cache_key = self.request_cache_key(request);
        if let Some(payload) = self.lookup_cached(&cache_key)? {
            telemetry.record(TelemetryEvent {
                stage: "check.direct.cache_hit".to_owned(),
                duration_micros: 0,
                count: Some(1),
            });
            let artifact = RunArtifact {
                evaluator: self.evaluator_id.clone(),
                case: case.clone(),
                output_digest: payload.output_digest,
                steps: payload.steps,
                polls: payload.polls,
            };
            return Ok(DirectEvaluation {
                cache_key,
                artifact,
                states: payload.states,
                stop_reason: payload.stop_reason,
                trace: payload.trace,
                cache_hit: true,
            });
        }

        let timer = StageTimer::start(telemetry, "check.direct.cache_miss");
        let outcome = self.engine.run(request, telemetry)?;
        let output_digest = compute_outcome_digest(&outcome);
        let artifact = RunArtifact {
            evaluator: self.evaluator_id.clone(),
            case: case.clone(),
            output_digest,
            steps: outcome.steps,
            polls: outcome.polls,
        };
        let payload = CachedDirectPayload {
            cache_key,
            output_digest,
            steps: outcome.steps,
            polls: outcome.polls,
            states: outcome.states.clone(),
            stop_reason: outcome.stop_reason,
            trace: outcome.trace.clone(),
        };

        let blob_digest = self.cas.put_typed(ArtifactKind::ProjectionValue, &payload)?;
        let pointer_path = request_pointer_path(&self.cas, &cache_key);
        atomic_write(&pointer_path, blob_digest.to_string().as_bytes())?;
        self.cas.put(&artifact)?;

        let _elapsed = timer.with_count(outcome.steps).finish();

        Ok(DirectEvaluation {
            cache_key,
            artifact,
            states: outcome.states,
            stop_reason: outcome.stop_reason,
            trace: outcome.trace,
            cache_hit: false,
        })
    }

    fn lookup_cached(
        &self,
        cache_key: &ContentDigest,
    ) -> Result<Option<CachedDirectPayload>, CheckError> {
        let pointer_path = request_pointer_path(&self.cas, cache_key);
        let raw_hex = match fs::read_to_string(&pointer_path) {
            Ok(text) => text,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(CheckError::Io(err)),
        };
        let blob_digest = parse_digest_hex(raw_hex.trim())?;
        let Some(payload) = self
            .cas
            .get_typed::<CachedDirectPayload>(ArtifactKind::ProjectionValue, &blob_digest)?
        else {
            return Ok(None);
        };
        if payload.cache_key != *cache_key {
            return Ok(None);
        }
        Ok(Some(payload))
    }
}

impl fmt::Debug for DirectEvaluator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DirectEvaluator")
            .field("evaluator_id", &self.evaluator_id)
            .field("cas_root", &self.cas.root())
            .finish_non_exhaustive()
    }
}

/// Single evaluator observation produced for one case under a [`ProjectionKind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluatorObservation {
    /// Evaluator that produced this observation.
    pub evaluator: EvaluatorId,
    /// Projected value ready for verdict comparison via [`evaluate_check`].
    pub value: ProjectedValue,
    /// Optional raw execution artifact backing this observation.
    pub artifact: Option<RunArtifact>,
    /// Optional execution trace for rule-coverage accumulation.
    pub trace: Option<EvalTrace>,
    /// `true` when this observation was satisfied from cache.
    pub cache_hit: bool,
}

/// Common evaluator boundary implemented by in-process [`DirectEvaluator`] legs (baseline or
/// mutant) and external or callback-driven [`AdapterEvaluator`] legs.
pub trait CaseEvaluator: Send + Sync {
    /// Returns this evaluator's unique [`EvaluatorId`].
    fn evaluator_id(&self) -> &EvaluatorId;

    /// Evaluates `case` on `request` and projects the result under `projection`.
    ///
    /// # Errors
    /// Returns an error if execution, protocol framing, or store access fails.
    fn evaluate_projected(
        &self,
        case: &CaseId,
        request: &RunRequest,
        projection: &ProjectionKind,
        telemetry: &dyn TelemetrySink,
    ) -> Result<EvaluatorObservation, CheckError>;
}

impl CaseEvaluator for DirectEvaluator {
    fn evaluator_id(&self) -> &EvaluatorId {
        &self.evaluator_id
    }

    fn evaluate_projected(
        &self,
        case: &CaseId,
        request: &RunRequest,
        projection: &ProjectionKind,
        telemetry: &dyn TelemetrySink,
    ) -> Result<EvaluatorObservation, CheckError> {
        let eval = self.evaluate_case(case, request, telemetry)?;
        let value = project_direct_evaluation(&eval, projection);
        Ok(EvaluatorObservation {
            evaluator: self.evaluator_id.clone(),
            value,
            artifact: Some(eval.artifact),
            trace: eval.trace,
            cache_hit: eval.cache_hit,
        })
    }
}

type AdapterHandler =
    dyn Fn(&AdapterRequest) -> Result<AdapterResponse, CheckError> + Send + Sync;

/// Evaluator leg speaking the `kayo-adapter/1` request/response contract so external or
/// scripted adapter legs compose seamlessly with in-process [`DirectEvaluator`] legs.
pub struct AdapterEvaluator {
    evaluator_id: EvaluatorId,
    handler: Arc<AdapterHandler>,
    next_id: AtomicU64,
}

impl AdapterEvaluator {
    /// Creates an adapter evaluator leg backed by `handler`.
    #[must_use]
    pub fn new<F>(evaluator_id: EvaluatorId, handler: F) -> Self
    where
        F: Fn(&AdapterRequest) -> Result<AdapterResponse, CheckError> + Send + Sync + 'static,
    {
        Self {
            evaluator_id,
            handler: Arc::new(handler),
            next_id: AtomicU64::new(1),
        }
    }
}

impl fmt::Debug for AdapterEvaluator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AdapterEvaluator")
            .field("evaluator_id", &self.evaluator_id)
            .finish_non_exhaustive()
    }
}

impl CaseEvaluator for AdapterEvaluator {
    fn evaluator_id(&self) -> &EvaluatorId {
        &self.evaluator_id
    }

    fn evaluate_projected(
        &self,
        case: &CaseId,
        request: &RunRequest,
        projection: &ProjectionKind,
        telemetry: &dyn TelemetrySink,
    ) -> Result<EvaluatorObservation, CheckError> {
        let timer = StageTimer::start(telemetry, "check.adapter.run");
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        let mut frame = AdapterRequest::new(id, case.clone(), request.initial.to_kore_string());
        frame.projection = Some(projection.clone());
        frame.max_steps = request.budget.max_steps;
        frame.max_polls = request.budget.max_polls;

        let response = (self.handler)(&frame)?;
        if response.protocol != PROTOCOL_VERSION {
            return Err(CheckError::Protocol(format!(
                "adapter `{}` returned unsupported protocol `{}` (expected `{PROTOCOL_VERSION}`)",
                self.evaluator_id, response.protocol
            )));
        }

        let value = match response.status {
            AdapterStatus::Ok => {
                if let Some(projected) = response.value {
                    projected
                } else if let Some(hex) = &response.output_digest {
                    ProjectedValue::Digest(parse_digest_hex(hex)?)
                } else {
                    return Err(CheckError::Protocol(format!(
                        "adapter `{}` returned status `ok` without `value` or `output_digest`",
                        self.evaluator_id
                    )));
                }
            }
            AdapterStatus::Incomplete => ProjectedValue::Incomplete {
                reason: response
                    .message
                    .unwrap_or_else(|| "adapter reported incomplete evaluation".to_owned()),
            },
            AdapterStatus::Error => {
                return Err(CheckError::Protocol(format!(
                    "adapter `{}` reported error: {}",
                    self.evaluator_id,
                    response.message.as_deref().unwrap_or("unspecified error")
                )));
            }
        };

        let artifact = match &response.output_digest {
            Some(hex) => Some(RunArtifact {
                evaluator: self.evaluator_id.clone(),
                case: case.clone(),
                output_digest: parse_digest_hex(hex)?,
                steps: response.steps,
                polls: response.polls,
            }),
            None => None,
        };

        let _elapsed = timer.with_count(response.steps).finish();

        Ok(EvaluatorObservation {
            evaluator: self.evaluator_id.clone(),
            value,
            artifact,
            trace: None,
            cache_hit: false,
        })
    }
}

/// Projects a [`DirectEvaluation`] under `projection` into a comparable [`ProjectedValue`].
#[must_use]
pub fn project_direct_evaluation(
    eval: &DirectEvaluation,
    projection: &ProjectionKind,
) -> ProjectedValue {
    if eval.stop_reason != StopReason::Finished {
        return ProjectedValue::Incomplete {
            reason: format_stop_reason(eval.stop_reason).to_owned(),
        };
    }

    match projection {
        ProjectionKind::CanonicalOutput => ProjectedValue::Digest(eval.artifact.output_digest),
        ProjectionKind::Classify { .. } => ProjectedValue::Bucket(classify_states(&eval.states)),
        ProjectionKind::Cell { name } => ProjectedValue::Text(extract_cell_text(&eval.states, name)),
        ProjectionKind::RegexCitation { pattern } => {
            ProjectedValue::Citations(extract_citation_tokens(&eval.states, pattern))
        }
    }
}

/// Per-case result emitted by [`BatchRunner::run_batch`] in exact input index order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseRunResult {
    /// Executed case identifier.
    pub case: CaseId,
    /// Raw execution artifact stored in [`CasStore`].
    pub artifact: RunArtifact,
    /// Request-derived content-addressed cache key.
    pub cache_key: ContentDigest,
    /// Terminal or matched output patterns.
    pub states: Vec<Pattern>,
    /// Why execution stopped.
    pub stop_reason: StopReason,
    /// Optional rule-hit and consulted-bucket trace.
    pub trace: Option<EvalTrace>,
    /// `true` when this case hit [`CasStore`].
    pub cache_hit: bool,
    /// Case verdict under the batch judging policy.
    pub verdict: Verdict<CheckEvidence>,
}

/// Complete deterministic output of a single-evaluator [`BatchRunner::run_batch`] run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchRunOutput {
    /// Per-case results in the exact order of the input slice.
    pub results: Vec<CaseRunResult>,
    /// Deterministic check summary aggregated across all cases.
    pub summary: CheckSummary,
    /// Number of cases served from [`CasStore`].
    pub cache_hits: usize,
    /// Number of cases executed live through [`SymbolicEngine::run`].
    pub cache_misses: usize,
}

/// Per-case verdict produced by [`BatchRunner::run_check_batch`] across multiple evaluators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckCaseVerdict {
    /// Executed case identifier.
    pub case: CaseId,
    /// Deterministic verdict across all participating evaluators in the [`CheckDefinition`].
    pub verdict: Verdict<CheckEvidence>,
    /// Per-evaluator observations ordered identically to [`CheckDefinition::evaluators`].
    pub observations: Vec<EvaluatorObservation>,
}

/// Complete deterministic output of a multi-evaluator [`BatchRunner::run_check_batch`] run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckBatchOutput {
    /// Name of the evaluated [`CheckDefinition`].
    pub check_name: String,
    /// Per-case verdicts in the exact order of the input slice.
    pub verdicts: Vec<CheckCaseVerdict>,
    /// Deterministic check summary aggregated across all cases.
    pub summary: CheckSummary,
    /// Total cache hits across all `(case, evaluator)` evaluations.
    pub cache_hits: usize,
    /// Total cache misses across all `(case, evaluator)` evaluations.
    pub cache_misses: usize,
}

/// Deterministic parallel batch runner executing cases over the persistent [`check_thread_pool`].
pub struct BatchRunner<'a> {
    telemetry: &'a dyn TelemetrySink,
}

impl Default for BatchRunner<'static> {
    fn default() -> Self {
        Self::new(&NULL_TELEMETRY_SINK)
    }
}

impl<'a> BatchRunner<'a> {
    /// Creates a new [`BatchRunner`] emitting observational events to `telemetry`.
    #[must_use]
    pub const fn new(telemetry: &'a dyn TelemetrySink) -> Self {
        Self { telemetry }
    }

    /// Executes `cases` in parallel via `evaluator` on [`check_thread_pool`], preserving exact
    /// input index order, accumulating `EvalTrace` hits into `coverage`, and building a
    /// deterministic [`CheckSummary`].
    ///
    /// # Errors
    /// Returns an error if the thread pool cannot be initialized or any case evaluation fails.
    pub fn run_batch(
        &self,
        evaluator: &DirectEvaluator,
        cases: &[(CaseId, RunRequest)],
        projection: &ProjectionKind,
        policy: &JudgePolicy,
        coverage: Option<&mut CoverageModel>,
    ) -> Result<BatchRunOutput, CheckError> {
        let timer = StageTimer::start(self.telemetry, "check.batch.run");
        let single_check = CheckDefinition {
            name: evaluator.evaluator_id().to_string(),
            projection: projection.clone(),
            evaluators: vec![evaluator.evaluator_id().clone()],
        };
        let pool = check_thread_pool()?;
        let results = pool.install(|| {
            cases
                .par_iter()
                .map(|(case, request)| {
                    let eval = evaluator.evaluate_case(case, request, self.telemetry)?;
                    let projected = project_direct_evaluation(&eval, projection);
                    let verdict = evaluate_check(
                        &single_check,
                        &[(evaluator.evaluator_id().clone(), projected)],
                        policy,
                    );
                    Ok(CaseRunResult {
                        case: case.clone(),
                        artifact: eval.artifact,
                        cache_key: eval.cache_key,
                        states: eval.states,
                        stop_reason: eval.stop_reason,
                        trace: eval.trace,
                        cache_hit: eval.cache_hit,
                        verdict,
                    })
                })
                .collect::<Result<Vec<_>, CheckError>>()
        })?;

        let mut summary = CheckSummary::default();
        let mut cache_hits = 0_usize;
        let mut cache_misses = 0_usize;
        let mut coverage = coverage;

        for result in &results {
            if result.cache_hit {
                cache_hits += 1;
            } else {
                cache_misses += 1;
            }
            if let (Some(cov), Some(trace)) = (coverage.as_deref_mut(), &result.trace) {
                cov.record_eval_trace(trace);
            }
            summary.insert(result.case.0.clone(), result.verdict.kind());
        }

        let count = u64::try_from(results.len()).unwrap_or(u64::MAX);
        let _elapsed = timer.with_count(count).finish();

        Ok(BatchRunOutput {
            results,
            summary,
            cache_hits,
            cache_misses,
        })
    }

    /// Evaluates a multi-evaluator [`CheckDefinition`] across any mix of `Baseline`, `Mutant`, and
    /// `Adapter` evaluators in parallel on [`check_thread_pool`], returning deterministic
    /// index-ordered `Verdict<CheckEvidence>` results per case.
    ///
    /// # Errors
    /// Returns an error if the thread pool cannot be initialized or any evaluator leg fails.
    pub fn run_check_batch(
        &self,
        check: &CheckDefinition,
        evaluators: &[Arc<dyn CaseEvaluator>],
        cases: &[(CaseId, RunRequest, JudgePolicy)],
        coverage: Option<&mut CoverageModel>,
    ) -> Result<CheckBatchOutput, CheckError> {
        let timer = StageTimer::start(self.telemetry, "check.multi.run");
        let mut evaluator_map: FxHashMap<&EvaluatorId, &Arc<dyn CaseEvaluator>> =
            FxHashMap::default();
        for evaluator in evaluators {
            evaluator_map.insert(evaluator.evaluator_id(), evaluator);
        }

        let pool = check_thread_pool()?;
        let verdicts = pool.install(|| {
            cases
                .par_iter()
                .map(|(case, request, policy)| {
                    let mut observations = Vec::with_capacity(check.evaluators.len());
                    let mut projected_pairs = Vec::with_capacity(check.evaluators.len());
                    for eval_id in &check.evaluators {
                        if let Some(leg) = evaluator_map.get(eval_id) {
                            let obs = leg.evaluate_projected(
                                case,
                                request,
                                &check.projection,
                                self.telemetry,
                            )?;
                            projected_pairs.push((obs.evaluator.clone(), obs.value.clone()));
                            observations.push(obs);
                        }
                    }
                    let verdict = evaluate_check(check, &projected_pairs, policy);
                    Ok(CheckCaseVerdict {
                        case: case.clone(),
                        verdict,
                        observations,
                    })
                })
                .collect::<Result<Vec<_>, CheckError>>()
        })?;

        let mut summary = CheckSummary::default();
        let mut cache_hits = 0_usize;
        let mut cache_misses = 0_usize;
        let mut coverage = coverage;

        for entry in &verdicts {
            for obs in &entry.observations {
                if obs.cache_hit {
                    cache_hits += 1;
                } else {
                    cache_misses += 1;
                }
                if let (Some(cov), Some(trace)) = (coverage.as_deref_mut(), &obs.trace) {
                    cov.record_eval_trace(trace);
                }
            }
            summary.insert(entry.case.0.clone(), entry.verdict.kind());
        }

        let count = u64::try_from(verdicts.len()).unwrap_or(u64::MAX);
        let _elapsed = timer.with_count(count).finish();

        Ok(CheckBatchOutput {
            check_name: check.name.clone(),
            verdicts,
            summary,
            cache_hits,
            cache_misses,
        })
    }

    /// Evaluates a multi-evaluator [`CheckDefinition`] across `cases` using one uniform `policy`.
    ///
    /// # Errors
    /// Returns an error if the thread pool cannot be initialized or any evaluator leg fails.
    pub fn run_check_batch_uniform(
        &self,
        check: &CheckDefinition,
        evaluators: &[Arc<dyn CaseEvaluator>],
        cases: &[(CaseId, RunRequest)],
        policy: &JudgePolicy,
        coverage: Option<&mut CoverageModel>,
    ) -> Result<CheckBatchOutput, CheckError> {
        let with_policies: Vec<(CaseId, RunRequest, JudgePolicy)> = cases
            .iter()
            .map(|(case, req)| (case.clone(), req.clone(), policy.clone()))
            .collect();
        self.run_check_batch(check, evaluators, &with_policies, coverage)
    }
}

impl fmt::Debug for BatchRunner<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BatchRunner").finish_non_exhaustive()
    }
}

fn request_pointer_path(cas: &CasStore, cache_key: &ContentDigest) -> PathBuf {
    let hex = cache_key.to_string();
    cas.root()
        .join(REQUEST_CACHE_DIR)
        .join(&hex[..2])
        .join(format!("{hex}.digest"))
}

fn compute_outcome_digest(outcome: &RunOutcome) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(OUTCOME_DIGEST_DOMAIN);
    let stop_tag: u8 = match outcome.stop_reason {
        StopReason::Finished => 0,
        StopReason::StepLimit => 1,
        StopReason::PollLimit => 2,
        StopReason::DeadlineExceeded => 3,
        StopReason::OpenReading => 4,
        StopReason::HostRefused => 5,
        StopReason::MemoryLimit => 6,
    };
    hasher.update(&[stop_tag]);
    let state_count = u64::try_from(outcome.states.len()).unwrap_or(u64::MAX);
    hasher.update(&state_count.to_le_bytes());
    for state in &outcome.states {
        hasher.update(digest_pattern(state).as_bytes());
    }
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

const fn format_stop_reason(reason: StopReason) -> &'static str {
    match reason {
        StopReason::Finished => "finished",
        StopReason::StepLimit => "step_limit",
        StopReason::PollLimit => "poll_limit",
        StopReason::DeadlineExceeded => "deadline_exceeded",
        StopReason::OpenReading => "open_reading",
        StopReason::HostRefused => "host_refused",
        StopReason::MemoryLimit => "memory_limit",
    }
}

fn classify_states(states: &[Pattern]) -> String {
    let Some(first) = states.first() else {
        return "empty".to_owned();
    };
    match first {
        Pattern::Application { symbol, .. } => symbol.as_str().to_owned(),
        Pattern::DomainValue { value, .. } => value.clone(),
        Pattern::StringLiteral(text) => text.clone(),
        Pattern::Top { .. } => "top".to_owned(),
        Pattern::Bottom { .. } => "bottom".to_owned(),
        _ => "pattern".to_owned(),
    }
}

fn extract_cell_text(states: &[Pattern], cell_name: &str) -> String {
    let bracketed = format!("<{cell_name}>");
    let kore_label = format!("Lbl'-LT-'{cell_name}'-GT-'");
    for state in states {
        let mut found: Option<String> = None;
        let _ = visit_pattern(state, &mut |node| {
            if let Pattern::Application { symbol, args, .. } = node {
                let sym = symbol.as_str();
                if sym == cell_name || sym == bracketed || sym == kore_label {
                    let rendered = if args.len() == 1 {
                        args[0].to_kore_string()
                    } else {
                        node.to_kore_string()
                    };
                    found = Some(rendered);
                    return ControlFlow::Break(());
                }
            }
            ControlFlow::Continue(())
        });
        if let Some(text) = found {
            return text;
        }
    }
    states
        .iter()
        .map(Pattern::to_kore_string)
        .collect::<Vec<_>>()
        .join("\n")
}

fn extract_citation_tokens(states: &[Pattern], pattern: &str) -> Vec<String> {
    let mut citations = Vec::new();
    for state in states {
        let _ = visit_pattern(state, &mut |node| {
            match node {
                Pattern::StringLiteral(text) | Pattern::DomainValue { value: text, .. }
                    if text.contains(pattern) =>
                {
                    citations.push(text.clone());
                }
                _ => {}
            }
            ControlFlow::Continue(())
        });
    }
    citations
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use kayo_bundle::CollectingTelemetrySink;
    use kayo_kore::{Identifier, Pattern, Sort, digest_bytes};
    use kayo_symbolic::{
        CoverageConfig, EvalTrace, RunOutcome, RunRequest, RuntimeConfig, ScriptedSymbolicEngine,
        StopReason,
    };
    use tempfile::tempdir;

    use super::{
        AdapterEvaluator, BatchRunner, CHECK_WORKER_STACK_BYTES, CaseEvaluator, DirectEvaluator,
        check_thread_pool,
    };
    use crate::adapter::AdapterResponse;
    use crate::cas::CasStore;
    use crate::coverage::{CoverageModel, DelegationPolicy, RuleKind, RuleMetadata};
    use crate::model::{
        ArtifactStore, CaseId, CheckDefinition, EvaluatorId, JudgePolicy, ProjectedValue,
        ProjectionKind, SpecId, VerdictKind,
    };

    fn int_dv(value: &str) -> Pattern {
        Pattern::DomainValue {
            sort: Sort::Actual {
                name: Identifier::new("SortInt"),
                args: Box::new([]),
            },
            value: value.to_owned(),
        }
    }

    fn answer_cell(value: &str) -> Pattern {
        Pattern::Application {
            symbol: Identifier::new("answer"),
            sort_args: Box::new([]),
            args: Box::new([int_dv(value)]),
        }
    }

    fn build_parallel_cases_and_engine(
        config: &Arc<RuntimeConfig>,
    ) -> (Arc<ScriptedSymbolicEngine>, Vec<(CaseId, RunRequest)>) {
        let mut engine_builder =
            ScriptedSymbolicEngine::new(digest_bytes(b"runner-test-definition"), Arc::clone(config));
        let mut cases = Vec::with_capacity(64);
        for idx in 0_u32..64 {
            // Intentionally reverse-sorted case IDs to prove input index ordering is preserved.
            let case_id = CaseId(format!("case-{:03}", 63 - idx));
            let request = RunRequest::single_path(int_dv(&idx.to_string()))
                .with_coverage(CoverageConfig::rule_hits_only());
            let outcome = RunOutcome {
                states: vec![int_dv(&(idx + 100).to_string())],
                stop_reason: StopReason::Finished,
                stop_detail: None,
                steps: u64::from(idx) + 1,
                polls: u64::from(idx) * 2 + 1,
                trace: Some(EvalTrace {
                    hit_rules: vec![idx % 8],
                    consulted_buckets: Vec::new(),
                    retained_states: Vec::new(),
                    poll_profile: None,
                }),
            };
            engine_builder = engine_builder.with_response_for(&request, outcome);
            cases.push((case_id, request));
        }
        (Arc::new(engine_builder), cases)
    }

    fn build_eight_rule_coverage_model() -> CoverageModel {
        let rules: Vec<RuleMetadata> = (0_u32..8)
            .map(|rule_index| RuleMetadata {
                rule_index,
                package: "core".to_owned(),
                module: "MAIN".to_owned(),
                label: Some(format!("r{rule_index}")),
                kind: RuleKind::Normal,
                reachable: true,
            })
            .collect();
        CoverageModel::new(rules)
    }

    fn build_scripted_cell_engine(
        tag: &[u8],
        config: &Arc<RuntimeConfig>,
        pairs: &[(&RunRequest, &str)],
    ) -> Arc<ScriptedSymbolicEngine> {
        let mut engine = ScriptedSymbolicEngine::new(digest_bytes(tag), Arc::clone(config));
        for &(req, value) in pairs {
            engine = engine.with_response_for(
                req,
                RunOutcome {
                    states: vec![answer_cell(value)],
                    stop_reason: StopReason::Finished,
                    stop_detail: None,
                    steps: 2,
                    polls: 4,
                    trace: None,
                },
            );
        }
        Arc::new(engine)
    }

    #[test]
    fn persistent_pool_batch_preserves_order_hits_cas_warm_and_records_coverage() {
        let pool_a = check_thread_pool().expect("initialize pool");
        let pool_b = check_thread_pool().expect("reuse pool");
        assert!(std::ptr::eq(pool_a, pool_b));
        assert_eq!(CHECK_WORKER_STACK_BYTES, 64 * 1024 * 1024);

        let dir = tempdir().expect("create tempdir");
        let cas = Arc::new(CasStore::open(dir.path().join("cas")).expect("open cas"));
        let config = RuntimeConfig::new().into_arc();
        let (engine, cases) = build_parallel_cases_and_engine(&config);

        let eval_id = EvaluatorId::Baseline(SpecId("kore".to_owned()));
        let direct = DirectEvaluator::new(eval_id.clone(), engine.clone(), Arc::clone(&cas));
        let mut coverage = build_eight_rule_coverage_model();
        let telemetry = CollectingTelemetrySink::new();
        let runner = BatchRunner::new(&telemetry);

        let cold = runner
            .run_batch(
                &direct,
                &cases,
                &ProjectionKind::CanonicalOutput,
                &JudgePolicy::non_incomplete(),
                Some(&mut coverage),
            )
            .expect("cold batch succeeds");

        assert_eq!(cold.results.len(), 64);
        assert_eq!(cold.cache_hits, 0);
        assert_eq!(cold.cache_misses, 64);
        assert_eq!(cold.summary.total, 64);
        assert_eq!(cold.summary.passed, 64);
        assert_eq!(engine.recorded_runs().len(), 64);

        for (idx, result) in cold.results.iter().enumerate() {
            assert_eq!(result.case, cases[idx].0);
            assert!(!result.cache_hit);
            assert!(result.verdict.is_pass());
            let stored = cas
                .get(&eval_id, &result.case)
                .expect("read artifact from cas")
                .expect("artifact present in cas");
            assert_eq!(stored, result.artifact);
        }

        let cov_report = coverage.report(&DelegationPolicy::default());
        assert_eq!(cov_report.covered_rules, 8);
        assert!(
            telemetry
                .snapshot()
                .iter()
                .any(|ev| ev.stage == "check.batch.run" && ev.count == Some(64))
        );

        engine.clear_recorded_runs();
        let warm = runner
            .run_batch(
                &direct,
                &cases,
                &ProjectionKind::CanonicalOutput,
                &JudgePolicy::non_incomplete(),
                Some(&mut coverage),
            )
            .expect("warm batch succeeds");

        assert_eq!(warm.results.len(), 64);
        assert_eq!(warm.cache_hits, 64);
        assert_eq!(warm.cache_misses, 0);
        assert!(engine.recorded_runs().is_empty());

        for (idx, (cold_res, warm_res)) in cold.results.iter().zip(&warm.results).enumerate() {
            assert_eq!(warm_res.case, cases[idx].0);
            assert!(warm_res.cache_hit);
            assert_eq!(warm_res.artifact, cold_res.artifact);
            assert_eq!(warm_res.verdict, cold_res.verdict);
        }
        for rule_index in 0_u32..8 {
            assert_eq!(coverage.hit_count(rule_index), 16);
        }
    }

    #[test]
    fn multi_evaluator_check_batch_produces_pass_fail_and_waived_verdicts() {
        let dir = tempdir().expect("create tempdir");
        let cas = Arc::new(CasStore::open(dir.path().join("cas")).expect("open cas"));
        let config = RuntimeConfig::new().into_arc();

        let baseline_id = EvaluatorId::Baseline(SpecId("kore".to_owned()));
        let mutant_id = EvaluatorId::Mutant {
            spec: SpecId("kore".to_owned()),
            mutation: "flip-branch".to_owned(),
        };
        let adapter_id = EvaluatorId::Adapter("llvm-direct".to_owned());

        let req_pass = RunRequest::single_path(int_dv("1"));
        let req_fail = RunRequest::single_path(int_dv("2"));
        let req_waived = RunRequest::single_path(int_dv("3"));

        let base_engine = build_scripted_cell_engine(
            b"baseline-def",
            &config,
            &[(&req_pass, "10"), (&req_fail, "20"), (&req_waived, "30")],
        );
        let mutant_engine = build_scripted_cell_engine(
            b"mutant-def",
            &config,
            &[(&req_pass, "10"), (&req_fail, "999"), (&req_waived, "777")],
        );

        let baseline_leg: Arc<dyn CaseEvaluator> = Arc::new(DirectEvaluator::new(
            baseline_id.clone(),
            base_engine,
            Arc::clone(&cas),
        ));
        let mutant_leg: Arc<dyn CaseEvaluator> = Arc::new(DirectEvaluator::new(
            mutant_id.clone(),
            mutant_engine,
            Arc::clone(&cas),
        ));
        let adapter_leg: Arc<dyn CaseEvaluator> =
            Arc::new(AdapterEvaluator::new(adapter_id.clone(), |req| {
                let text = match req.case.0.as_str() {
                    "c-pass" => r#"\dv{SortInt{}}("10")"#,
                    "c-fail" => r#"\dv{SortInt{}}("20")"#,
                    _ => r#"\dv{SortInt{}}("30")"#,
                };
                Ok(AdapterResponse::ok(
                    req.id,
                    ProjectedValue::Text(text.to_owned()),
                    1,
                    1,
                ))
            }));

        let check = CheckDefinition {
            name: "three-leg-equivalence".to_owned(),
            projection: ProjectionKind::Cell {
                name: "answer".to_owned(),
            },
            evaluators: vec![baseline_id, mutant_id, adapter_id],
        };
        let cases = vec![
            (
                CaseId("c-pass".to_owned()),
                req_pass,
                JudgePolicy::baseline_agreement(),
            ),
            (
                CaseId("c-fail".to_owned()),
                req_fail,
                JudgePolicy::baseline_agreement(),
            ),
            (
                CaseId("c-waived".to_owned()),
                req_waived,
                JudgePolicy::baseline_agreement().with_waiver("known mutant divergence"),
            ),
        ];

        let telemetry = CollectingTelemetrySink::new();
        let output = BatchRunner::new(&telemetry)
            .run_check_batch(&check, &[baseline_leg, mutant_leg, adapter_leg], &cases, None)
            .expect("multi-evaluator check batch succeeds");

        assert_eq!(output.check_name, "three-leg-equivalence");
        assert_eq!(output.verdicts.len(), 3);
        assert!(output.verdicts[0].verdict.is_pass());
        assert!(output.verdicts[1].verdict.is_fail());
        assert!(output.verdicts[2].verdict.is_waived());
        assert_eq!(output.summary.total, 3);
        assert_eq!(output.summary.passed, 1);
        assert_eq!(output.summary.failed, 1);
        assert_eq!(output.summary.waived, 1);
        assert_eq!(output.summary.checks.get("c-pass"), Some(&VerdictKind::Pass));
        assert_eq!(output.summary.checks.get("c-fail"), Some(&VerdictKind::Fail));
        assert_eq!(
            output.summary.checks.get("c-waived"),
            Some(&VerdictKind::Waived)
        );
    }
}

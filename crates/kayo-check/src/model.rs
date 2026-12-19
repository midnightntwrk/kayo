//! Core checking algebra: specifications, cases, evaluators, projections, checks, properties,
//! judging policies, verdicts, and deterministic summaries.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::OnceLock;

use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Fixed per-worker stack size (`64 MiB`) for the persistent check Rayon thread pool.
pub const CHECK_WORKER_STACK_BYTES: usize = 64 * 1024 * 1024;

static CHECK_THREAD_POOL: OnceLock<Result<rayon::ThreadPool, String>> = OnceLock::new();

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

/// Current schema identifier for [`CheckSummary::summary_json`].
pub const CHECK_SUMMARY_SCHEMA: &str = "kayo-check-summary";

/// Current schema version for [`CheckSummary::summary_json`].
pub const CHECK_SUMMARY_SCHEMA_VERSION: u32 = 1;

/// Stable identifier of a specification or corpus entry.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SpecId(pub String);

impl fmt::Display for SpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Stable identifier of a single executable test case.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CaseId(pub String);

impl fmt::Display for CaseId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Subject capable of executing a case: baseline spec, mutated spec, or external adapter.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum EvaluatorId {
    /// Unmodified baseline semantics.
    Baseline(SpecId),
    /// Mutated semantics variant.
    Mutant {
        /// Baseline spec identifier.
        spec: SpecId,
        /// Unique mutation identifier.
        mutation: String,
    },
    /// External evaluator leg speaking `kayo-adapter/1`.
    Adapter(String),
}

impl fmt::Display for EvaluatorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Baseline(spec) => write!(f, "baseline:{spec}"),
            Self::Mutant { spec, mutation } => write!(f, "mutant:{spec}:{mutation}"),
            Self::Adapter(name) => write!(f, "adapter:{name}"),
        }
    }
}

/// Raw cached execution artifact stored in the content-addressed store.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunArtifact {
    /// Evaluator that produced the artifact.
    pub evaluator: EvaluatorId,
    /// Case that was executed.
    pub case: CaseId,
    /// Canonical digest of the normalized output.
    pub output_digest: ContentDigest,
    /// Total rewrite steps recorded.
    pub steps: u64,
    /// Total polls recorded.
    pub polls: u64,
}

/// Named projection mapping a [`RunArtifact`] to a comparable value or classifier bucket.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ProjectionKind {
    /// Compare canonical KORE output directly.
    CanonicalOutput,
    /// Classify output into a named finite bucket (for example `done` vs `refused`).
    Classify {
        /// Classifier name.
        name: String,
    },
    /// Extract a named cell or subterm projection.
    Cell {
        /// Cell name.
        name: String,
    },
    /// Extract ordered citation tokens matching a regular expression pattern.
    RegexCitation {
        /// Regular expression pattern used to extract citations.
        pattern: String,
    },
}

/// Alias for [`ProjectionKind`] in check and property definitions.
pub type Projection = ProjectionKind;

/// Value produced by applying a [`ProjectionKind`] to an evaluator's execution output.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ProjectedValue {
    /// Canonical 256-bit digest of a normalized output term.
    Digest(ContentDigest),
    /// Finite classifier bucket name.
    Bucket(String),
    /// Extracted textual cell or subterm value.
    Text(String),
    /// Ordered citation tokens matched by a regex projection.
    Citations(Vec<String>),
    /// Evaluator did not finish cleanly (for example budget exhaustion or timeout).
    Incomplete {
        /// Reason the evaluation did not complete.
        reason: String,
    },
}

impl ProjectedValue {
    /// Returns the incompleteness reason when this value is [`ProjectedValue::Incomplete`].
    #[must_use]
    pub fn incomplete_reason(&self) -> Option<&str> {
        match self {
            Self::Incomplete { reason } => Some(reason.as_str()),
            Self::Digest(_) | Self::Bucket(_) | Self::Text(_) | Self::Citations(_) => None,
        }
    }
}

/// Named check comparing one or more evaluators under a projection.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckDefinition {
    /// Unique check identifier.
    pub name: String,
    /// Projection applied to evaluator outputs before comparison.
    pub projection: ProjectionKind,
    /// Evaluators participating in this check.
    pub evaluators: Vec<EvaluatorId>,
}

/// Metamorphic relation required across a group of cases for each evaluator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MetamorphicRelation {
    /// Every case in the group must produce an identical projected value for a given evaluator.
    EquivalentOutputs,
    /// Every case in the group must produce a pairwise distinct projected value for a given evaluator.
    DistinctOutputs,
}

/// Cross-leg metamorphic property evaluated over an arbitrary set of evaluators and cases.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PropertyCheck {
    /// Unique property identifier.
    pub name: String,
    /// Projection applied before testing the relation.
    pub projection: ProjectionKind,
    /// Metamorphic relation required across `cases` for each evaluator.
    pub relation: MetamorphicRelation,
    /// Evaluators over which the property is verified.
    pub evaluators: Vec<EvaluatorId>,
    /// Related cases participating in the metamorphic group.
    pub cases: Vec<CaseId>,
}

/// Judging mode determining how projected evaluator outputs yield a verdict.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum JudgeMode {
    /// Participating evaluators must agree with the reference evaluator (defaulting to the first).
    BaselineAgreement {
        /// Explicit reference evaluator, or `None` to use `CheckDefinition::evaluators[0]`.
        reference: Option<EvaluatorId>,
    },
    /// Every participating evaluator must match an explicit expected projected value.
    Expectation {
        /// Expected projected value.
        expected: ProjectedValue,
    },
    /// Every participating evaluator must complete without producing an incomplete value.
    NonIncomplete,
}

/// Per-case judging policy combining mode and optional mismatch waiver.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct JudgePolicy {
    /// Judging rule applied to projected outputs.
    pub mode: JudgeMode,
    /// Optional waiver rationale converting a mismatching [`Verdict::Fail`] into [`Verdict::Waived`].
    pub waiver: Option<String>,
}

impl JudgePolicy {
    /// Creates a baseline-agreement policy using the check's first evaluator as reference.
    #[must_use]
    pub const fn baseline_agreement() -> Self {
        Self {
            mode: JudgeMode::BaselineAgreement { reference: None },
            waiver: None,
        }
    }

    /// Creates a baseline-agreement policy anchored on a specific reference evaluator.
    #[must_use]
    pub const fn baseline_against(reference: EvaluatorId) -> Self {
        Self {
            mode: JudgeMode::BaselineAgreement {
                reference: Some(reference),
            },
            waiver: None,
        }
    }

    /// Creates an explicit expectation policy requiring all evaluators to match `expected`.
    #[must_use]
    pub const fn expectation(expected: ProjectedValue) -> Self {
        Self {
            mode: JudgeMode::Expectation { expected },
            waiver: None,
        }
    }

    /// Creates a policy requiring all evaluators to complete without returning an incomplete value.
    #[must_use]
    pub const fn non_incomplete() -> Self {
        Self {
            mode: JudgeMode::NonIncomplete,
            waiver: None,
        }
    }

    /// Attaches a waiver rationale to this policy.
    #[must_use]
    pub fn with_waiver(mut self, reason: impl Into<String>) -> Self {
        self.waiver = Some(reason.into());
        self
    }
}

/// Coarse verdict classification suitable for lockfiles and machine-readable summaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerdictKind {
    /// Obligation satisfied.
    Pass,
    /// Obligation violated.
    Fail,
    /// Obligation intentionally waived.
    Waived,
    /// Obligation could not be decided (for example budget exhaustion).
    Inconclusive,
    /// Obligation was not evaluated (for example missing leg or skipped run).
    NotEvaluated,
    /// Underlying verifier, solver, or harness tool failed.
    ToolError,
}

impl VerdictKind {
    /// Returns `true` only when this verdict satisfies a fail-closed gate (`Pass` or `Waived`).
    #[must_use]
    pub const fn satisfies_gate(self) -> bool {
        matches!(self, Self::Pass | Self::Waived)
    }
}

/// Fail-closed mutant outcome lattice: invalid mutants, leg errors, and host crashes NEVER fold
/// into `Killed` or pass.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutantOutcome {
    /// Mutant was genuinely distinguished from the baseline by a valid witness.
    Killed {
        /// Witness identifying the killing case or property.
        witness: String,
    },
    /// Mutant produced outputs indistinguishable from baseline on all evaluated cases.
    Survived,
    /// Mutant patch failed to apply, parse, or elaborate.
    InvalidMutant {
        /// Reason the mutant itself was invalid.
        reason: String,
    },
    /// A backend leg reported an execution or compiler error on the mutant.
    LegError {
        /// Leg error diagnostic.
        reason: String,
    },
    /// The host/harness encountered an infrastructure failure (crash, OOM, timeout, I/O).
    HostError {
        /// Host error diagnostic.
        reason: String,
    },
}

impl MutantOutcome {
    /// Returns `true` ONLY when the mutant was genuinely killed (never on errors or invalid mutants).
    #[must_use]
    pub const fn is_killed(&self) -> bool {
        matches!(self, Self::Killed { .. })
    }
}

/// Shared fail-closed gate predicate: returns `true` ONLY when `obligations > 0` (unless
/// `allow_empty` is explicitly set) and every verdict is [`VerdictKind::Pass`] or
/// [`VerdictKind::Waived`].
#[must_use]
pub fn gate_passed(
    obligations: usize,
    allow_empty: bool,
    verdicts: impl IntoIterator<Item = VerdictKind>,
) -> bool {
    if obligations == 0 && !allow_empty {
        return false;
    }
    verdicts.into_iter().all(VerdictKind::satisfies_gate)
}

/// Universal typed verdict algebra shared across checking, mutation, comparison, and properties.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verdict<E> {
    /// Obligation satisfied with typed evidence.
    Pass(E),
    /// Obligation violated with typed counterexample evidence.
    Fail(E),
    /// Obligation intentionally waived with recorded rationale.
    Waived {
        /// Rationale explaining why this mismatch is waived.
        reason: String,
    },
    /// Obligation could not be decided (for example budget exhaustion).
    Inconclusive {
        /// Reason the obligation could not be decided.
        reason: String,
    },
    /// Obligation was not evaluated (missing leg or skipped execution).
    NotEvaluated {
        /// Reason the obligation was not evaluated.
        reason: String,
    },
    /// Underlying verifier, solver, or tool failed.
    ToolError {
        /// Tool failure diagnostic.
        reason: String,
    },
}

impl<E> Verdict<E> {
    /// Returns `true` when the verdict is [`Verdict::Pass`].
    #[must_use]
    pub const fn is_pass(&self) -> bool {
        matches!(self, Self::Pass(_))
    }

    /// Returns `true` when the verdict is [`Verdict::Fail`].
    #[must_use]
    pub const fn is_fail(&self) -> bool {
        matches!(self, Self::Fail(_))
    }

    /// Returns `true` when the verdict is [`Verdict::Waived`].
    #[must_use]
    pub const fn is_waived(&self) -> bool {
        matches!(self, Self::Waived { .. })
    }

    /// Returns `true` when the verdict is [`Verdict::Inconclusive`].
    #[must_use]
    pub const fn is_inconclusive(&self) -> bool {
        matches!(self, Self::Inconclusive { .. })
    }

    /// Returns `true` when the verdict is [`Verdict::NotEvaluated`].
    #[must_use]
    pub const fn is_not_evaluated(&self) -> bool {
        matches!(self, Self::NotEvaluated { .. })
    }

    /// Returns `true` when the verdict is [`Verdict::ToolError`].
    #[must_use]
    pub const fn is_tool_error(&self) -> bool {
        matches!(self, Self::ToolError { .. })
    }

    /// Returns the coarse [`VerdictKind`] without payload evidence.
    #[must_use]
    pub const fn kind(&self) -> VerdictKind {
        match self {
            Self::Pass(_) => VerdictKind::Pass,
            Self::Fail(_) => VerdictKind::Fail,
            Self::Waived { .. } => VerdictKind::Waived,
            Self::Inconclusive { .. } => VerdictKind::Inconclusive,
            Self::NotEvaluated { .. } => VerdictKind::NotEvaluated,
            Self::ToolError { .. } => VerdictKind::ToolError,
        }
    }
}

/// Mismatch recorded for a single evaluator during check evaluation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvaluatorMismatch {
    /// Evaluator whose projected value diverged.
    pub evaluator: EvaluatorId,
    /// Expected or reference projected value (when applicable).
    pub expected: Option<ProjectedValue>,
    /// Actual projected value observed from `evaluator`.
    pub actual: ProjectedValue,
}

/// Typed evidence attached to a [`Verdict`] produced by [`evaluate_check`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckEvidence {
    /// Check name.
    pub check_name: String,
    /// Optional reference value used for comparison.
    pub reference_value: Option<ProjectedValue>,
    /// Observed `(evaluator, value)` pairs in deterministic evaluator order.
    pub observations: Vec<(EvaluatorId, ProjectedValue)>,
    /// Any diverging evaluators (empty on pass).
    pub mismatches: Vec<EvaluatorMismatch>,
}

/// Single counterexample recorded when a [`PropertyCheck`] fails for an evaluator.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PropertyViolation {
    /// Evaluator on which the metamorphic relation failed.
    pub evaluator: EvaluatorId,
    /// First case participating in the violation.
    pub first_case: CaseId,
    /// Second case participating in the violation.
    pub second_case: CaseId,
    /// Projected value for `first_case`.
    pub first_value: ProjectedValue,
    /// Projected value for `second_case`.
    pub second_value: ProjectedValue,
}

/// Typed evidence attached to a [`Verdict`] produced by [`evaluate_property`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PropertyEvidence {
    /// Property name.
    pub property_name: String,
    /// Metamorphic relation that was checked.
    pub relation: MetamorphicRelation,
    /// Number of evaluators verified.
    pub evaluated_legs: usize,
    /// Counterexamples observed (empty on pass).
    pub violations: Vec<PropertyViolation>,
}

/// Evaluates a [`CheckDefinition`] against observed projected evaluator outputs under `policy`.
#[must_use]
pub fn evaluate_check(
    check: &CheckDefinition,
    observations: &[(EvaluatorId, ProjectedValue)],
    policy: &JudgePolicy,
) -> Verdict<CheckEvidence> {
    if check.evaluators.is_empty() {
        return Verdict::Inconclusive {
            reason: format!("check `{}` declares no evaluators", check.name),
        };
    }

    let mut observed_map: BTreeMap<&EvaluatorId, &ProjectedValue> = BTreeMap::new();
    for (evaluator, value) in observations {
        observed_map.insert(evaluator, value);
    }

    let mut ordered_observations = Vec::with_capacity(check.evaluators.len());
    for evaluator in &check.evaluators {
        let Some(value) = observed_map.get(evaluator) else {
            return Verdict::Inconclusive {
                reason: format!("missing observation for evaluator `{evaluator}`"),
            };
        };
        ordered_observations.push((evaluator.clone(), (*value).clone()));
    }

    match &policy.mode {
        JudgeMode::NonIncomplete => {
            evaluate_non_incomplete(&check.name, ordered_observations, policy.waiver.as_deref())
        }
        JudgeMode::BaselineAgreement { reference } => evaluate_baseline_agreement(
            check,
            &observed_map,
            ordered_observations,
            reference.as_ref(),
            policy.waiver.as_deref(),
        ),
        JudgeMode::Expectation { expected } => evaluate_expectation(
            &check.name,
            ordered_observations,
            expected,
            policy.waiver.as_deref(),
        ),
    }
}

fn first_incomplete_reason(observations: &[(EvaluatorId, ProjectedValue)]) -> Option<String> {
    observations.iter().find_map(|(evaluator, value)| {
        value
            .incomplete_reason()
            .map(|reason| format!("evaluator `{evaluator}` incomplete: {reason}"))
    })
}

fn evaluate_non_incomplete(
    check_name: &str,
    ordered_observations: Vec<(EvaluatorId, ProjectedValue)>,
    waiver: Option<&str>,
) -> Verdict<CheckEvidence> {
    let mismatches = ordered_observations
        .iter()
        .filter(|(_, value)| value.incomplete_reason().is_some())
        .map(|(evaluator, value)| EvaluatorMismatch {
            evaluator: evaluator.clone(),
            expected: None,
            actual: value.clone(),
        })
        .collect();
    finalize_check_verdict(
        CheckEvidence {
            check_name: check_name.to_owned(),
            reference_value: None,
            observations: ordered_observations,
            mismatches,
        },
        waiver,
    )
}

fn evaluate_baseline_agreement(
    check: &CheckDefinition,
    observed_map: &BTreeMap<&EvaluatorId, &ProjectedValue>,
    ordered_observations: Vec<(EvaluatorId, ProjectedValue)>,
    reference: Option<&EvaluatorId>,
    waiver: Option<&str>,
) -> Verdict<CheckEvidence> {
    if let Some(reason) = first_incomplete_reason(&ordered_observations) {
        return Verdict::Inconclusive { reason };
    }
    let reference_eval = reference.unwrap_or(&check.evaluators[0]);
    let Some(reference_value) = observed_map.get(reference_eval).copied().cloned() else {
        return Verdict::Inconclusive {
            reason: format!("missing observation for reference evaluator `{reference_eval}`"),
        };
    };
    if let Some(reason) = reference_value.incomplete_reason() {
        return Verdict::Inconclusive {
            reason: format!("reference evaluator `{reference_eval}` incomplete: {reason}"),
        };
    }
    let mismatches = ordered_observations
        .iter()
        .filter(|(_, value)| *value != reference_value)
        .map(|(evaluator, value)| EvaluatorMismatch {
            evaluator: evaluator.clone(),
            expected: Some(reference_value.clone()),
            actual: value.clone(),
        })
        .collect();
    finalize_check_verdict(
        CheckEvidence {
            check_name: check.name.clone(),
            reference_value: Some(reference_value),
            observations: ordered_observations,
            mismatches,
        },
        waiver,
    )
}

fn evaluate_expectation(
    check_name: &str,
    ordered_observations: Vec<(EvaluatorId, ProjectedValue)>,
    expected: &ProjectedValue,
    waiver: Option<&str>,
) -> Verdict<CheckEvidence> {
    if let Some(reason) = first_incomplete_reason(&ordered_observations) {
        return Verdict::Inconclusive { reason };
    }
    let mismatches = ordered_observations
        .iter()
        .filter(|(_, value)| value != expected)
        .map(|(evaluator, value)| EvaluatorMismatch {
            evaluator: evaluator.clone(),
            expected: Some(expected.clone()),
            actual: value.clone(),
        })
        .collect();
    finalize_check_verdict(
        CheckEvidence {
            check_name: check_name.to_owned(),
            reference_value: Some(expected.clone()),
            observations: ordered_observations,
            mismatches,
        },
        waiver,
    )
}

fn finalize_check_verdict(evidence: CheckEvidence, waiver: Option<&str>) -> Verdict<CheckEvidence> {
    if evidence.mismatches.is_empty() {
        Verdict::Pass(evidence)
    } else if let Some(reason) = waiver {
        Verdict::Waived {
            reason: reason.to_owned(),
        }
    } else {
        Verdict::Fail(evidence)
    }
}

/// Evaluates a cross-leg [`PropertyCheck`] across all participating evaluators and cases.
#[must_use]
pub fn evaluate_property(
    property: &PropertyCheck,
    observations: &BTreeMap<(EvaluatorId, CaseId), ProjectedValue>,
    waiver: Option<&str>,
) -> Verdict<PropertyEvidence> {
    if property.evaluators.is_empty() {
        return Verdict::Inconclusive {
            reason: format!("property `{}` declares no evaluators", property.name),
        };
    }
    if property.cases.len() < 2 {
        return Verdict::Inconclusive {
            reason: format!(
                "property `{}` requires at least two cases (found {})",
                property.name,
                property.cases.len()
            ),
        };
    }

    let mut violations = Vec::new();

    for evaluator in &property.evaluators {
        let mut values = Vec::with_capacity(property.cases.len());
        for case in &property.cases {
            let Some(value) = observations.get(&(evaluator.clone(), case.clone())) else {
                return Verdict::Inconclusive {
                    reason: format!(
                        "missing observation for evaluator `{evaluator}` on case `{case}`"
                    ),
                };
            };
            if let Some(reason) = value.incomplete_reason() {
                return Verdict::Inconclusive {
                    reason: format!(
                        "evaluator `{evaluator}` incomplete on case `{case}`: {reason}"
                    ),
                };
            }
            values.push((case, value));
        }

        match property.relation {
            MetamorphicRelation::EquivalentOutputs => {
                let (first_case, first_value) = values[0];
                for &(case, value) in &values[1..] {
                    if value != first_value {
                        violations.push(PropertyViolation {
                            evaluator: evaluator.clone(),
                            first_case: first_case.clone(),
                            second_case: case.clone(),
                            first_value: first_value.clone(),
                            second_value: value.clone(),
                        });
                    }
                }
            }
            MetamorphicRelation::DistinctOutputs => {
                let mut seen: BTreeMap<&ProjectedValue, &CaseId> = BTreeMap::new();
                for &(case, value) in &values {
                    if let Some(&prior_case) = seen.get(value) {
                        violations.push(PropertyViolation {
                            evaluator: evaluator.clone(),
                            first_case: prior_case.clone(),
                            second_case: case.clone(),
                            first_value: value.clone(),
                            second_value: value.clone(),
                        });
                    } else {
                        seen.insert(value, case);
                    }
                }
            }
        }
    }

    let evidence = PropertyEvidence {
        property_name: property.name.clone(),
        relation: property.relation,
        evaluated_legs: property.evaluators.len(),
        violations,
    };

    if evidence.violations.is_empty() {
        Verdict::Pass(evidence)
    } else if let Some(reason) = waiver {
        Verdict::Waived {
            reason: reason.to_owned(),
        }
    } else {
        Verdict::Fail(evidence)
    }
}

/// Deterministic summary of check verdicts and assumption counts with canonical JSON export.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckSummary {
    /// Machine-readable schema identifier.
    pub schema: String,
    /// Machine-readable schema version.
    pub schema_version: u32,
    /// Total checks recorded.
    pub total: u64,
    /// Count of passing checks.
    pub passed: u64,
    /// Count of failing checks.
    pub failed: u64,
    /// Count of waived checks.
    pub waived: u64,
    /// Count of inconclusive checks.
    pub inconclusive: u64,
    /// Count of not-evaluated checks.
    #[serde(default)]
    pub not_evaluated: u64,
    /// Count of tool-error checks.
    #[serde(default)]
    pub tool_errors: u64,
    /// Per-check verdict classification ordered lexicographically by check name.
    pub checks: BTreeMap<String, VerdictKind>,
    /// Reachable assumed-total rules counted for this run.
    pub assumed_totals: u64,
    /// Reachable underspecified rules counted for this run.
    pub underspecified: u64,
}

impl Default for CheckSummary {
    fn default() -> Self {
        Self {
            schema: CHECK_SUMMARY_SCHEMA.to_owned(),
            schema_version: CHECK_SUMMARY_SCHEMA_VERSION,
            total: 0,
            passed: 0,
            failed: 0,
            waived: 0,
            inconclusive: 0,
            not_evaluated: 0,
            tool_errors: 0,
            checks: BTreeMap::new(),
            assumed_totals: 0,
            underspecified: 0,
        }
    }
}

impl CheckSummary {
    /// Builds a deterministic summary from named check verdicts.
    #[must_use]
    pub fn from_verdicts<'a, E: 'a>(
        verdicts: impl IntoIterator<Item = (&'a str, &'a Verdict<E>)>,
    ) -> Self {
        let mut summary = Self::default();
        for (name, verdict) in verdicts {
            summary.checks.insert(name.to_owned(), verdict.kind());
        }
        summary.recompute_counts();
        summary
    }

    /// Inserts or replaces a single check verdict and updates aggregate counters.
    pub fn insert(&mut self, name: impl Into<String>, kind: VerdictKind) {
        self.checks.insert(name.into(), kind);
        self.recompute_counts();
    }

    /// Attaches reachable assumed-total and underspecified rule counts to the summary.
    #[must_use]
    pub const fn with_assumptions(mut self, assumed_totals: u64, underspecified: u64) -> Self {
        self.assumed_totals = assumed_totals;
        self.underspecified = underspecified;
        self
    }

    /// Serializes this summary to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns an error if JSON serialization fails.
    pub fn summary_json(&self) -> Result<String, CheckError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("check summary JSON: {err}")))
    }

    /// Returns `true` only under the fail-closed gate rule (`total > 0 || allow_empty` and all
    /// verdicts are `Pass` or `Waived`).
    #[must_use]
    pub fn passed(&self, allow_empty: bool) -> bool {
        gate_passed(
            self.checks.len(),
            allow_empty,
            self.checks.values().copied(),
        )
    }

    fn recompute_counts(&mut self) {
        self.total = u64::try_from(self.checks.len()).unwrap_or(u64::MAX);
        self.passed = 0;
        self.failed = 0;
        self.waived = 0;
        self.inconclusive = 0;
        self.not_evaluated = 0;
        self.tool_errors = 0;
        for kind in self.checks.values() {
            match kind {
                VerdictKind::Pass => self.passed += 1,
                VerdictKind::Fail => self.failed += 1,
                VerdictKind::Waived => self.waived += 1,
                VerdictKind::Inconclusive => self.inconclusive += 1,
                VerdictKind::NotEvaluated => self.not_evaluated += 1,
                VerdictKind::ToolError => self.tool_errors += 1,
            }
        }
    }
}

/// Errors produced by `kayo-check` storage, corpus loading, protocol framing, or evaluation.
#[derive(Debug, Error)]
pub enum CheckError {
    /// Underlying filesystem error.
    #[error("check I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// Underlying symbolic execution error.
    #[error("symbolic error: {0}")]
    Symbolic(#[from] kayo_symbolic::SymbolicError),
    /// Underlying frontend error.
    #[error("frontend error: {0}")]
    Frontend(#[from] kayo_k_frontend::FrontendError),
    /// Cache, index, or checksum verification error.
    #[error("store integrity error: {0}")]
    StoreIntegrity(String),
    /// Serialization or deserialization failure for lockfiles, hints, or summaries.
    #[error("serialization error: {0}")]
    Serialization(String),
    /// Adapter wire framing or protocol version error.
    #[error("adapter protocol error: {0}")]
    Protocol(String),
    /// Fail-closed garbage collection abort due to an unreadable or malformed active-key source.
    #[error("garbage collection aborted (fail-closed): {0}")]
    GcAborted(String),
}

/// Content-addressed artifact store boundary for raw evaluator run artifacts.
pub trait ArtifactStore: Send + Sync {
    /// Fetches a raw artifact by `(evaluator, case)` if cached.
    ///
    /// # Errors
    /// Returns an error if the underlying store cannot be read or fails checksum verification.
    fn get(
        &self,
        evaluator: &EvaluatorId,
        case: &CaseId,
    ) -> Result<Option<RunArtifact>, CheckError>;

    /// Atomically persists a raw artifact.
    ///
    /// # Errors
    /// Returns an error if the underlying store cannot be written.
    fn put(&self, artifact: &RunArtifact) -> Result<(), CheckError>;
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use kayo_kore::ContentDigest;

    use super::{
        CaseId, CheckDefinition, CheckSummary, EvaluatorId, JudgePolicy, MetamorphicRelation,
        ProjectedValue, ProjectionKind, PropertyCheck, SpecId, Verdict, VerdictKind,
        evaluate_check, evaluate_property,
    };

    fn baseline() -> EvaluatorId {
        EvaluatorId::Baseline(SpecId("kore".to_owned()))
    }

    fn adapter() -> EvaluatorId {
        EvaluatorId::Adapter("llvm-direct".to_owned())
    }

    fn mutant() -> EvaluatorId {
        EvaluatorId::Mutant {
            spec: SpecId("kore".to_owned()),
            mutation: "m001".to_owned(),
        }
    }

    #[test]
    fn check_verdict_matrix_covers_pass_fail_waived_and_inconclusive() {
        let check = CheckDefinition {
            name: "canonical-equivalence".to_owned(),
            projection: ProjectionKind::CanonicalOutput,
            evaluators: vec![baseline(), adapter()],
        };
        let d1 = ProjectedValue::Digest(ContentDigest::from_bytes([1_u8; 32]));
        let d2 = ProjectedValue::Digest(ContentDigest::from_bytes([2_u8; 32]));

        let pass = evaluate_check(
            &check,
            &[(baseline(), d1.clone()), (adapter(), d1.clone())],
            &JudgePolicy::baseline_agreement(),
        );
        assert!(pass.is_pass());

        let fail = evaluate_check(
            &check,
            &[(baseline(), d1.clone()), (adapter(), d2.clone())],
            &JudgePolicy::baseline_agreement(),
        );
        assert!(fail.is_fail());

        let waived = evaluate_check(
            &check,
            &[(baseline(), d1.clone()), (adapter(), d2)],
            &JudgePolicy::baseline_agreement().with_waiver("known divergence"),
        );
        assert!(waived.is_waived());

        let incomplete = evaluate_check(
            &check,
            &[
                (baseline(), d1),
                (
                    adapter(),
                    ProjectedValue::Incomplete {
                        reason: "poll budget exceeded".to_owned(),
                    },
                ),
            ],
            &JudgePolicy::baseline_agreement(),
        );
        assert!(incomplete.is_inconclusive());
    }

    #[test]
    fn expectation_and_non_incomplete_policies_and_regex_projection() {
        let check = CheckDefinition {
            name: "citations".to_owned(),
            projection: ProjectionKind::RegexCitation {
                pattern: r"ref:[0-9]+".to_owned(),
            },
            evaluators: vec![baseline(), mutant()],
        };
        let expected = ProjectedValue::Citations(vec!["ref:1".to_owned(), "ref:2".to_owned()]);

        let pass = evaluate_check(
            &check,
            &[(baseline(), expected.clone()), (mutant(), expected.clone())],
            &JudgePolicy::expectation(expected),
        );
        assert!(pass.is_pass());

        let non_inc_fail = evaluate_check(
            &check,
            &[
                (baseline(), ProjectedValue::Bucket("done".to_owned())),
                (
                    mutant(),
                    ProjectedValue::Incomplete {
                        reason: "step limit".to_owned(),
                    },
                ),
            ],
            &JudgePolicy::non_incomplete(),
        );
        assert!(non_inc_fail.is_fail());
    }

    #[test]
    fn metamorphic_property_checks_across_multiple_legs() {
        let c1 = CaseId("theory_a".to_owned());
        let c2 = CaseId("theory_b".to_owned());
        let prop = PropertyCheck {
            name: "equivalent-theories".to_owned(),
            projection: ProjectionKind::Classify {
                name: "outcome".to_owned(),
            },
            relation: MetamorphicRelation::EquivalentOutputs,
            evaluators: vec![baseline(), adapter()],
            cases: vec![c1.clone(), c2.clone()],
        };

        let mut obs = BTreeMap::new();
        obs.insert(
            (baseline(), c1.clone()),
            ProjectedValue::Bucket("valid".to_owned()),
        );
        obs.insert(
            (baseline(), c2.clone()),
            ProjectedValue::Bucket("valid".to_owned()),
        );
        obs.insert(
            (adapter(), c1.clone()),
            ProjectedValue::Bucket("valid".to_owned()),
        );
        obs.insert((adapter(), c2), ProjectedValue::Bucket("valid".to_owned()));

        assert!(evaluate_property(&prop, &obs, None).is_pass());

        obs.insert(
            (adapter(), c1),
            ProjectedValue::Bucket("refused".to_owned()),
        );
        let failed = evaluate_property(&prop, &obs, None);
        assert!(failed.is_fail());
        let waived = evaluate_property(&prop, &obs, Some("tracked issue"));
        assert!(waived.is_waived());
    }

    #[test]
    fn summary_json_is_deterministic() {
        let v_pass: Verdict<&str> = Verdict::Pass("ok");
        let v_fail: Verdict<&str> = Verdict::Fail("diff");
        let v_waived: Verdict<&str> = Verdict::Waived {
            reason: "known".to_owned(),
        };

        let s1 = CheckSummary::from_verdicts([("b", &v_fail), ("a", &v_pass), ("c", &v_waived)])
            .with_assumptions(2, 1);
        let s2 = CheckSummary::from_verdicts([("c", &v_waived), ("a", &v_pass), ("b", &v_fail)])
            .with_assumptions(2, 1);

        assert_eq!(s1.total, 3);
        assert_eq!(s1.passed, 1);
        assert_eq!(s1.failed, 1);
        assert_eq!(s1.waived, 1);
        assert_eq!(s1.checks.get("a"), Some(&VerdictKind::Pass));
        assert_eq!(
            s1.summary_json().expect("serialize s1"),
            s2.summary_json().expect("serialize s2")
        );
    }
}

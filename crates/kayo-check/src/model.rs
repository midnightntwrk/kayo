//! Core checking vocabulary: specifications, cases, evaluators, run artifacts, verdicts, and
//! deterministic summaries.

use std::collections::BTreeMap;
use std::fmt;

use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};
use thiserror::Error;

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

/// Coarse verdict classification suitable for lockfiles and machine-readable summaries.
pub use kayo_verify::{MutantOutcome, VerdictKind, gate_passed};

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
    /// A persistent store refused a ref keyed by a non-persistable toolchain identity.
    #[error("refusing persistent ref in `{namespace}` under ephemeral toolchain `{exe_digest}`")]
    EphemeralToolchain {
        /// Ref namespace of the refused write.
        namespace: String,
        /// Offending executable identity.
        exe_digest: String,
    },
}

impl From<kayo_cas_core::store::StoreError> for CheckError {
    fn from(err: kayo_cas_core::store::StoreError) -> Self {
        use kayo_cas_core::store::StoreError;
        match err {
            StoreError::Io(err) => Self::Io(err),
            StoreError::Integrity(msg) => Self::StoreIntegrity(msg),
            StoreError::Serialization(msg) => Self::Serialization(msg),
            StoreError::GcAborted(msg) => Self::GcAborted(msg),
            StoreError::EphemeralToolchain {
                namespace,
                exe_digest,
            } => Self::EphemeralToolchain {
                namespace,
                exe_digest,
            },
        }
    }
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
    use super::{CheckSummary, Verdict, VerdictKind};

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

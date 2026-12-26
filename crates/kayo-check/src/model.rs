//! Core checking vocabulary: cases, verdicts, and errors.

use std::fmt;

use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Stable identifier of a single executable test case.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CaseId(pub String);

impl fmt::Display for CaseId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Coarse verdict classification suitable for lockfiles and machine-readable summaries.
pub use kayo_verify::{MutantOutcome, VerdictKind, gate_passed};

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

//! Kayo v2 four-plane content-addressed storage.
//!
//! - P1 immutable blobs: [`crate::ArtifactKind`] tags `17..=24` stored in `store::CasStore`.
//! - P2 sweepable judge index (`store` feature): [`JudgeKey`] → [`EdgeCert`] memoization.
//! - P3 append-only transparency log (`store` feature): never garbage-collected; revocations are
//!   permanent.
//! - P4 GC roots: every non-revoked log reference plus every revocation record.
//!
//! `BLAKE3-256` derive-key digests (`kayo/v2/<kind>/<fmt_ver>`) identify every internal
//! artifact; RFC 6962 `SHA-256` hashing is used only at the C2SP transparency boundary.

mod edges;
mod hash;
mod records;

#[cfg(all(feature = "store", not(target_arch = "wasm32")))]
mod crdt;
#[cfg(all(feature = "store", not(target_arch = "wasm32")))]
mod judge;
#[cfg(all(feature = "store", not(target_arch = "wasm32")))]
mod log;

use thiserror::Error;

use crate::ContentDigest;

pub use edges::EdgeSet;
pub use hash::{
    DigestAlg, RFC6962_LEAF_PREFIX, RFC6962_NODE_PREFIX, TaggedDigest, V2_FMT_VER, base64_std,
    derive_key_blake3, derive_kind_digest, hex_lower, parse_blake3_digest, parse_hex32,
    rfc6962_inclusion_proof, rfc6962_leaf_hash, rfc6962_node_hash, rfc6962_root,
    rfc6962_verify_inclusion, rfc9162_consistency_proof, v2_context, verify_consistency_proof,
};
pub use records::{
    EdgeCert, ImportPin, JudgeKey, KeyAction, LogEvent, ObligationKey, RevocationRecord,
    RevocationScope, SignOffRecord, ToolchainDigest, log_entry_digest,
};

#[cfg(all(feature = "store", not(target_arch = "wasm32")))]
pub use crdt::{
    CrdtMergeReport, CrdtSnapshot, MAX_CRDT_FILE_BYTES, REVOCATIONS_DIR, SIGNOFFS_DIR, load_crdt_dir, read_crdt_dir,
    write_revocation_crdt_toml, write_signoff_crdt_toml,
};
#[cfg(all(feature = "store", not(target_arch = "wasm32")))]
pub use judge::{
    CERT_INDEX_NAMESPACE, JUDGE_INDEX_NAMESPACE, JudgeIndex, JudgePut, JudgeSweepReport,
};
#[cfg(all(feature = "store", not(target_arch = "wasm32")))]
pub use log::{LOG_LEAF_MAGIC, LogCheckpoint, LogEntry, TransparencyLog};

/// Errors returned by v2 records, the judge index, and the transparency log.
#[derive(Debug, Error)]
pub enum V2Error {
    /// A record is structurally invalid.
    #[error("invalid v2 record: {0}")]
    Invalid(String),
    /// The certificate or its verdict is permanently revoked and must never be served or
    /// re-inserted.
    #[error("certificate or verdict {0} is permanently revoked")]
    Revoked(ContentDigest),
    /// The record is already present in the transparency log.
    #[error("record {0} is already present in the transparency log")]
    Duplicate(ContentDigest),
    /// Integrity failure (hash chain, digest, canonical form, or history rewrite).
    #[error("v2 integrity error: {0}")]
    Integrity(String),
    /// Serialization or deserialization failure.
    #[error("v2 serialization error: {0}")]
    Serialization(String),
    /// Filesystem failure.
    #[error("v2 I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// Underlying CAS store failure.
    #[cfg(all(feature = "store", not(target_arch = "wasm32")))]
    #[error(transparent)]
    Store(#[from] crate::store::StoreError),
}

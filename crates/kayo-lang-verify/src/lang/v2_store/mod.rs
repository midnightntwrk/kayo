//! Kayo v2 trust records, `SHA-256` checkpoint roots, and append-only transparency log.
//!
//! `BLAKE3-256` derive-key digests (`kayo/v2/<kind>/<fmt_ver>`) identify every internal
//! artifact; RFC 6962 `SHA-256` Merkle roots are computed strictly at the transparency-log
//! checkpoint boundary (non-`wasm32`).

mod hash;
#[cfg(not(target_arch = "wasm32"))]
mod log;
mod records;

pub use kayo_cas_core::v2::{
    EdgeSet, ImportPin, V2_FMT_VER, V2Error, derive_key_blake3, derive_kind_digest, hex_lower,
    parse_blake3_digest, parse_hex32, v2_context,
};

pub use hash::{DigestAlg, TaggedDigest};
#[cfg(not(target_arch = "wasm32"))]
pub use hash::{
    RFC6962_LEAF_PREFIX, RFC6962_NODE_PREFIX, rfc6962_leaf_hash, rfc6962_node_hash, rfc6962_root,
};
pub use records::{
    EdgeCert, JudgeKey, LogEvent, ObligationKey, RevocationRecord, RevocationScope, SignOffRecord,
    ToolchainDigest, log_entry_digest,
};
#[cfg(not(target_arch = "wasm32"))]
pub use log::{ActiveRevocation, LOG_LEAF_MAGIC, LogCheckpoint, LogEntry, TransparencyLog};

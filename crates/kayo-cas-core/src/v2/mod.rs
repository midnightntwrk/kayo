//! Pure-`BLAKE3` v2 dependency edges ([`EdgeSet`]) and per-declaration [`ImportPin`]s.
//!
//! Higher-layer trust records, `SHA-256` checkpoints, and the append-only transparency log live
//! in `kayo-lang-verify::lang::v2_store` so Depth-1 `kayo-cas-core` stays free of `sha2`.

mod edges;
mod import_pin;

use thiserror::Error;

use crate::ContentDigest;

pub use edges::EdgeSet;
pub use import_pin::{
    ImportPin, V2_FMT_VER, b3, derive_key_blake3, derive_kind_digest, hex_lower,
    parse_blake3_digest, parse_hex32, v2_context,
};

/// Errors returned by v2 records and the transparency log.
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
}

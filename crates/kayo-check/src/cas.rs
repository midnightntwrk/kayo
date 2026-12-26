//! Unified on-disk content-addressed store re-exported from [`kayo_cas_core::store`].

use std::path::Path;

pub use kayo_cas_core::store::{
    ActiveKeySource, CasLease, CasStats, CasStore, GC_REPORT_SCHEMA, GC_REPORT_SCHEMA_VERSION,
    GcOptions, GcReport, RUN_ARTIFACTS_NAMESPACE, RefPrunePolicy, RefPruneReport, StoreError,
    VerifyReport, parse_digest_hex,
};
pub use kayo_cas_core::{
    ArtifactKind, BLOB_DIGEST_DOMAIN, CAS_BLOB_SCHEMA_VERSION, CAS_REF_SCHEMA_VERSION,
    CacheBlob as StoredBlob, CasCacheKey, compute_blob_digest, compute_blob_digest_with_refs,
};

use crate::model::CheckError;

/// Returns the lower-hex `BLAKE3` digest of the pinned running executable.
///
/// `None` means no persistable identity is available, so callers must bypass persistent caches.
#[must_use]
pub fn current_exe_digest() -> Option<&'static str> {
    kayo_cas_core::exe_fingerprint()
}

/// Atomically writes `bytes` to `dest` via [`kayo_cas_core::atomic_replace`].
///
/// # Errors
/// Returns [`CheckError`] on parent directory creation, file write, or rename failure.
pub fn atomic_write(dest: &Path, bytes: &[u8]) -> Result<(), CheckError> {
    kayo_cas_core::atomic_replace(dest, bytes).map_err(CheckError::Io)
}

#[cfg(test)]
mod tests {
    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::{ArtifactKind, CasStore};
    use crate::model::CheckError;

    #[test]
    fn put_get_roundtrip_for_blobs() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        let digest = store
            .put_blob(ArtifactKind::ProjectionValue, b"canonical-value")
            .expect("put blob");
        let (kind, payload) = store
            .get_blob(&digest)
            .expect("get blob")
            .expect("blob present");
        assert_eq!(kind, ArtifactKind::ProjectionValue);
        assert_eq!(payload, b"canonical-value");
    }

    #[test]
    fn store_errors_keep_their_check_error_variant() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let err: CheckError = store
            .gc(&[])
            .expect_err("empty root set must abort")
            .into();
        assert!(matches!(err, CheckError::GcAborted(_)));
        let err: CheckError = store
            .ref_path("bad/namespace", &ContentDigest::default())
            .expect_err("unsafe namespace must be rejected")
            .into();
        assert!(matches!(err, CheckError::StoreIntegrity(_)));
    }
}

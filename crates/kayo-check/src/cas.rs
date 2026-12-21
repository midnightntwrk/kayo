//! Unified on-disk content-addressed store re-exported from [`kayo_cas_core::store`], plus the
//! `kayo-check` bindings that key run artifacts by `(evaluator, case)` and root garbage
//! collection in `kayo.lock` files.

use std::collections::BTreeSet;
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
use kayo_kore::ContentDigest;

use crate::lockfile::Lockfile;
use crate::model::{ArtifactStore, CaseId, CheckError, EvaluatorId, RunArtifact};

const RUN_ARTIFACT_KEY_DOMAIN: &[u8] = b"kayo-cas-run-artifact-key-v2\0";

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

/// Builds the GC root source retaining the run artifacts recorded for each `(evaluator, case)`.
#[must_use]
pub fn run_keys_source(keys: &BTreeSet<(EvaluatorId, CaseId)>) -> ActiveKeySource {
    ActiveKeySource::RunArtifactKeys(
        keys.iter()
            .map(|(evaluator, case)| run_artifact_ref_key(evaluator, case))
            .collect(),
    )
}

/// Builds the GC root source retaining every artifact digest referenced by the `kayo.lock` at
/// `path`.
///
/// # Errors
/// Returns [`CheckError::GcAborted`] if the lockfile is unreadable, malformed, or references an
/// invalid digest, so garbage collection fails closed before any entry is deleted.
pub fn lockfile_source(path: &Path) -> Result<ActiveKeySource, CheckError> {
    let lock = Lockfile::load(path).map_err(|err| {
        CheckError::GcAborted(format!(
            "unreadable or malformed lockfile `{}`: {err}",
            path.display()
        ))
    })?;
    let digests = lock.referenced_digests().map_err(|err| {
        CheckError::GcAborted(format!(
            "invalid digest in lockfile `{}`: {err}",
            path.display()
        ))
    })?;
    Ok(ActiveKeySource::Digests(digests))
}

impl ArtifactStore for CasStore {
    fn get(
        &self,
        evaluator: &EvaluatorId,
        case: &CaseId,
    ) -> Result<Option<RunArtifact>, CheckError> {
        let Some(payload) = self.get_run_artifact(&run_artifact_ref_key(evaluator, case))? else {
            return Ok(None);
        };
        postcard::from_bytes(&payload).map(Some).map_err(|err| {
            CheckError::StoreIntegrity(format!(
                "corrupt RunArtifact payload for ({evaluator}, {case}): {err}"
            ))
        })
    }

    fn put(&self, artifact: &RunArtifact) -> Result<(), CheckError> {
        let payload = postcard::to_allocvec(artifact)
            .map_err(|err| CheckError::Serialization(format!("RunArtifact encode: {err}")))?;
        self.put_run_artifact(
            &run_artifact_ref_key(&artifact.evaluator, &artifact.case),
            &payload,
        )?;
        Ok(())
    }
}

fn run_artifact_ref_key(evaluator: &EvaluatorId, case: &CaseId) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(RUN_ARTIFACT_KEY_DOMAIN);
    match evaluator {
        EvaluatorId::Baseline(spec) => {
            hasher.update(&[1]);
            kayo_cas_core::update_len_prefixed(&mut hasher, spec.0.as_bytes());
        }
        EvaluatorId::Mutant { spec, mutation } => {
            hasher.update(&[2]);
            kayo_cas_core::update_len_prefixed(&mut hasher, spec.0.as_bytes());
            kayo_cas_core::update_len_prefixed(&mut hasher, mutation.as_bytes());
        }
        EvaluatorId::Adapter(name) => {
            hasher.update(&[3]);
            kayo_cas_core::update_len_prefixed(&mut hasher, name.as_bytes());
        }
    }
    kayo_cas_core::update_len_prefixed(&mut hasher, case.0.as_bytes());
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::fs;

    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::{
        ArtifactKind, CasStore, lockfile_source, run_artifact_ref_key, run_keys_source,
    };
    use crate::model::{ArtifactStore, CaseId, CheckError, EvaluatorId, RunArtifact, SpecId};

    #[test]
    fn put_get_roundtrip_for_blobs_and_run_artifacts() {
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

        let eval = EvaluatorId::Baseline(SpecId("kore".to_owned()));
        let case = CaseId("case-alpha".to_owned());
        let artifact = RunArtifact {
            evaluator: eval.clone(),
            case: case.clone(),
            output_digest: ContentDigest::from_bytes([7_u8; 32]),
            steps: 12,
            polls: 34,
        };
        store.put(&artifact).expect("put run artifact");
        let loaded = store
            .get(&eval, &case)
            .expect("get run artifact")
            .expect("run artifact present");
        assert_eq!(loaded, artifact);

        let report = store
            .gc(&[run_keys_source(&BTreeSet::from([(eval.clone(), case.clone())]))])
            .expect("gc rooted by run keys");
        assert_eq!((report.kept_entries, report.swept_entries), (1, 1));
        assert_eq!(store.get(&eval, &case).expect("run artifact kept"), Some(artifact));
    }

    #[test]
    fn lockfile_source_fails_closed_on_malformed_lockfile() {
        let dir = tempdir().expect("create tempdir");
        let bad_lock = dir.path().join("broken.lock");
        fs::write(&bad_lock, "this = [not valid toml").expect("write broken lock");
        let err = lockfile_source(&bad_lock).expect_err("malformed lockfile must fail closed");
        assert!(matches!(err, CheckError::GcAborted(_)));
        let missing = lockfile_source(&dir.path().join("missing.lock"))
            .expect_err("missing lockfile must fail closed");
        assert!(matches!(missing, CheckError::GcAborted(_)));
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

    #[test]
    fn run_artifact_ref_key_v2_is_structural() {
        let case = CaseId("c".to_owned());
        let a = EvaluatorId::Mutant {
            spec: SpecId("a:b".to_owned()),
            mutation: "c".to_owned(),
        };
        let b = EvaluatorId::Mutant {
            spec: SpecId("a".to_owned()),
            mutation: "b:c".to_owned(),
        };
        assert_eq!(a.to_string(), b.to_string());
        assert_ne!(run_artifact_ref_key(&a, &case), run_artifact_ref_key(&b, &case));
        assert_ne!(
            run_artifact_ref_key(&EvaluatorId::Baseline(SpecId("x".to_owned())), &case),
            run_artifact_ref_key(&EvaluatorId::Adapter("x".to_owned()), &case)
        );
        assert_eq!(run_artifact_ref_key(&a, &case), run_artifact_ref_key(&a, &case));
    }
}

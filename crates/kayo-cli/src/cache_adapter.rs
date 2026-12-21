//! CLI adapter bridging `kayo-dsl`'s storage-agnostic [`ArtifactCache`] trait to
//! `kayo-check`'s locked on-disk [`CasStore`].

use std::ffi::OsString;
use std::path::PathBuf;
use std::sync::Arc;

use kayo_check::{CasStore, CheckError};
use kayo_dsl::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheBlob, CacheError, CacheKey, CacheLeaseGuard,
};
use kayo_kore::ContentDigest;

/// Returns the default per-UID user CAS directory (`$XDG_CACHE_HOME/kayo/cas` or
/// `$HOME/.cache/kayo/cas`), or `None` when neither yields an absolute path.
///
/// Never falls back to a working-directory-relative path.
#[must_use]
pub fn default_user_cas_dir() -> Option<PathBuf> {
    user_cas_dir_from(std::env::var_os("XDG_CACHE_HOME"), std::env::var_os("HOME"))
}

/// Resolves the user CAS directory from explicit `XDG_CACHE_HOME` and `HOME` values.
///
/// Empty or relative values are ignored, so the result is always absolute or `None`.
#[must_use]
pub fn user_cas_dir_from(xdg: Option<OsString>, home: Option<OsString>) -> Option<PathBuf> {
    let absolute = |value: Option<OsString>| {
        value
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
    };
    absolute(xdg)
        .map(|xdg| xdg.join("kayo").join("cas"))
        .or_else(|| absolute(home).map(|home| home.join(".cache").join("kayo").join("cas")))
}

/// [`ArtifactCache`] adapter backed by `kayo-check`'s locked, self-verifying [`CasStore`].
#[derive(Clone, Debug)]
pub struct CasArtifactCache {
    store: Arc<CasStore>,
}

impl CasArtifactCache {
    /// Wraps an already-opened [`CasStore`].
    #[must_use]
    pub const fn new(store: Arc<CasStore>) -> Self {
        Self { store }
    }

    /// Opens or initializes a [`CasStore`] at `root` and wraps it as an [`ArtifactCache`].
    ///
    /// # Errors
    /// Returns [`CacheError`] if the store directory cannot be created.
    pub fn open(root: impl Into<PathBuf>) -> Result<Self, CacheError> {
        let store = CasStore::open(root).map_err(map_check_error)?;
        Ok(Self {
            store: Arc::new(store),
        })
    }

    /// Returns a reference to the underlying [`CasStore`].
    #[must_use]
    pub fn store(&self) -> &CasStore {
        &self.store
    }
}

impl ArtifactCache for CasArtifactCache {
    fn put_blob(
        &self,
        kind: CacheArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError> {
        self.store
            .put_blob_with_refs(kind, schema, refs, payload)
            .map_err(map_check_error)
    }

    fn get_blob(&self, digest: &ContentDigest) -> Result<Option<CacheBlob>, CacheError> {
        let Some(stored) = self
            .store
            .get_blob_envelope(digest)
            .map_err(map_check_error)?
        else {
            return Ok(None);
        };
        Ok(Some(CacheBlob {
            kind: stored.kind,
            schema: stored.schema,
            refs: stored.refs,
            payload: stored.payload,
        }))
    }

    fn put_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
        target: ContentDigest,
    ) -> Result<(), CacheError> {
        self.store
            .put_cache_ref(namespace, key, target)
            .map_err(map_check_error)
    }

    fn get_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
    ) -> Result<Option<ContentDigest>, CacheError> {
        self.store
            .get_cache_ref(namespace, key)
            .map_err(map_check_error)
    }

    fn acquire_lease(&self, owner: &str) -> Result<CacheLeaseGuard, CacheError> {
        let lease = self.store.acquire_lease(owner).map_err(map_check_error)?;
        Ok(CacheLeaseGuard::wrap(lease))
    }

    fn is_persistent(&self) -> bool {
        true
    }
}

fn map_check_error(err: CheckError) -> CacheError {
    match err {
        CheckError::StoreIntegrity(msg) => CacheError::Integrity(msg),
        CheckError::Serialization(msg) => CacheError::Serialization(msg),
        CheckError::EphemeralToolchain {
            namespace,
            exe_digest,
        } => CacheError::EphemeralToolchain {
            namespace,
            exe_digest,
        },
        other => CacheError::Io(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::OsString;
    use std::path::PathBuf;

    use kayo_dsl::lang::cache::{
        ArtifactCache, CacheArtifactKind, CacheError, CacheKey, ToolchainId,
        compute_cache_blob_digest,
    };
    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::{CasArtifactCache, user_cas_dir_from};

    fn persistable_test_toolchain() -> ToolchainId {
        ToolchainId {
            exe_digest: "0123456789abcdef".repeat(4),
            ..ToolchainId::ephemeral()
        }
    }

    #[test]
    fn user_cas_dir_from_never_relative() {
        assert_eq!(user_cas_dir_from(None, None), None);
        assert_eq!(
            user_cas_dir_from(Some(OsString::new()), Some(OsString::from("/tmp/kayo-test-user"))),
            Some(PathBuf::from("/tmp/kayo-test-user/.cache/kayo/cas"))
        );
        assert_eq!(
            user_cas_dir_from(Some(OsString::from("/xdg")), Some(OsString::from("/tmp/kayo-test-user"))),
            Some(PathBuf::from("/xdg/kayo/cas"))
        );
        assert_eq!(
            user_cas_dir_from(Some(OsString::from("rel")), Some(OsString::from("also-rel"))),
            None
        );
        assert_eq!(user_cas_dir_from(None, Some(OsString::new())), None);
        if let Some(dir) = super::default_user_cas_dir() {
            assert!(dir.is_absolute());
        }
    }

    #[test]
    fn cas_adapter_rejects_ephemeral() {
        let dir = tempdir().expect("create tempdir");
        let cache = CasArtifactCache::open(dir.path().join("cas")).expect("open cas adapter");
        assert!(cache.is_persistent());
        let target = cache
            .put_blob(CacheArtifactKind::OutcomeRecord, 1, &[], b"x")
            .expect("put blob");
        let key = CacheKey::from_parts("ns", 1, ToolchainId::ephemeral(), &[b"in"]);
        let err = cache
            .put_ref("ns", &key, target)
            .expect_err("persistent adapter must refuse ephemeral identity");
        assert!(matches!(err, CacheError::EphemeralToolchain { .. }));
        assert_eq!(cache.get_ref("ns", &key).expect("lookup"), None);
    }

    #[test]
    fn cas_artifact_cache_roundtrip_digest_parity_and_gc_survival() {
        let dir = tempdir().expect("create tempdir");
        let cache = CasArtifactCache::open(dir.path().join("cas")).expect("open cas adapter");

        let lease = cache.acquire_lease("adapter-test").expect("acquire lease");
        let leaf = cache
            .put_blob(CacheArtifactKind::DepSet, 1, &[], b"dep-leaf")
            .expect("put leaf");
        let expected_leaf =
            compute_cache_blob_digest(CacheArtifactKind::DepSet, 1, &[], b"dep-leaf");
        assert_eq!(
            leaf, expected_leaf,
            "kayo-dsl and kayo-check blob digests must agree byte-for-byte"
        );

        let parent = cache
            .put_blob(CacheArtifactKind::ElaboratedCore, 1, &[leaf], b"core-ir")
            .expect("put parent");
        let key = CacheKey::new(
            "elaborated-core",
            1,
            persistable_test_toolchain(),
            ContentDigest::from_bytes(*blake3::hash(b"source-file").as_bytes()),
        );
        cache
            .put_ref("elaborated-core", &key, parent)
            .expect("put ref");
        drop(lease);

        let orphan = cache
            .put_blob(CacheArtifactKind::LalrTable, 1, &[], b"orphan-table")
            .expect("put orphan");

        let report = cache.store().gc(&[]).expect("GC keeps ref-rooted graph");
        assert_eq!(report.kept_entries, 2);
        assert_eq!(report.swept_entries, 1);

        assert_eq!(
            cache.get_ref("elaborated-core", &key).expect("get ref"),
            Some(parent)
        );
        let loaded = cache
            .get_blob(&parent)
            .expect("get parent")
            .expect("parent survives GC");
        assert_eq!(loaded.kind, CacheArtifactKind::ElaboratedCore);
        assert_eq!(loaded.refs, vec![leaf]);
        assert_eq!(loaded.payload, b"core-ir");
        assert!(cache.get_blob(&leaf).expect("leaf survives GC").is_some());
        assert!(cache.get_blob(&orphan).expect("orphan swept").is_none());
    }

    #[test]
    fn eval_program_cached_persists_witness_and_depset_across_cas_gc() {
        use kayo_dsl::lang::depset::eval_program_cached;
        use kayo_dsl::lang::elaborate_spec;

        let dir = tempdir().expect("create tempdir");
        let cas_path = dir.path().join("cas");
        let cache = CasArtifactCache::open(&cas_path).expect("open cas adapter");
        let tc = persistable_test_toolchain();

        let base_src = r"
fn hot(x: Int) -> Int { x + 1 }
fn cold(x: Int) -> Int { x + 100 }
fn entry(x: Int) -> Int { if (x > 0) { hot(x) } else { cold(x) } }
test positive { entry(5) }
";
        let base = elaborate_spec(base_src).expect("base");
        let first =
            eval_program_cached(&base, &cache, &tc, "cli-cas/positive").expect("first cached eval");
        assert!(!first.cache_hit);

        let orphan = cache
            .put_blob(CacheArtifactKind::LalrTable, 1, &[], b"unreachable")
            .expect("put orphan");
        let gc = cache
            .store()
            .gc(&[])
            .expect("GC keeps OutcomeRecord + DepSet");
        assert_eq!(gc.kept_entries, 2);
        assert_eq!(gc.swept_entries, 1);
        assert!(cache.get_blob(&orphan).expect("check orphan").is_none());

        // Re-open CAS from disk and verify dead-branch Spec-EMI edit hits the persisted witness.
        let reopened = CasArtifactCache::open(&cas_path).expect("reopen cas adapter");
        let dead_branch_mut =
            elaborate_spec(&base_src.replace("x + 100", "x * 555")).expect("mutated");
        assert_ne!(base.semantic_digest, dead_branch_mut.semantic_digest);
        let hit = eval_program_cached(&dead_branch_mut, &reopened, &tc, "cli-cas/positive")
            .expect("reopened Spec-EMI hit");
        assert!(hit.cache_hit);
        assert_eq!(hit.witness.outcome_summary, first.witness.outcome_summary);
    }
}

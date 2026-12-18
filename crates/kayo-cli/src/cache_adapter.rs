//! CLI adapter bridging `kayo-dsl`'s storage-agnostic [`ArtifactCache`] trait to
//! `kayo-check`'s locked on-disk [`CasStore`].

use std::path::PathBuf;
use std::sync::Arc;

use kayo_check::{ArtifactKind, CasStore, CheckError};
use kayo_dsl::lang::cache::{
    ArtifactCache, CacheArtifactKind, CacheBlob, CacheError, CacheKey, CacheLeaseGuard,
};
use kayo_kore::ContentDigest;

/// Returns the default per-UID user CAS directory (`$XDG_CACHE_HOME/kayo/cas` or
/// `$HOME/.cache/kayo/cas`).
#[must_use]
pub fn default_user_cas_dir() -> PathBuf {
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
        && !xdg.trim().is_empty()
    {
        return PathBuf::from(xdg).join("kayo").join("cas");
    }
    if let Ok(home) = std::env::var("HOME")
        && !home.trim().is_empty()
    {
        return PathBuf::from(home).join(".cache").join("kayo").join("cas");
    }
    PathBuf::from(".kayo").join("cas")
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
        let cas_kind = to_cas_kind(kind)?;
        self.store
            .put_blob_with_refs(cas_kind, schema, refs, payload)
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
        let kind = from_cas_kind(stored.kind)?;
        Ok(Some(CacheBlob {
            kind,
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
            .put_ref(namespace, &key.digest(), target)
            .map_err(map_check_error)
    }

    fn get_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
    ) -> Result<Option<ContentDigest>, CacheError> {
        self.store
            .get_ref(namespace, &key.digest())
            .map_err(map_check_error)
    }

    fn acquire_lease(&self, owner: &str) -> Result<CacheLeaseGuard, CacheError> {
        let lease = self.store.acquire_lease(owner).map_err(map_check_error)?;
        Ok(CacheLeaseGuard::wrap(lease))
    }
}

fn to_cas_kind(kind: CacheArtifactKind) -> Result<ArtifactKind, CacheError> {
    ArtifactKind::from_domain_tag(kind.domain_tag()).ok_or_else(|| {
        CacheError::Integrity(format!(
            "unmapped CacheArtifactKind tag {}",
            kind.domain_tag()
        ))
    })
}

fn from_cas_kind(kind: ArtifactKind) -> Result<CacheArtifactKind, CacheError> {
    CacheArtifactKind::from_domain_tag(kind.domain_tag()).ok_or_else(|| {
        CacheError::Integrity(format!("unmapped ArtifactKind tag {}", kind.domain_tag()))
    })
}

fn map_check_error(err: CheckError) -> CacheError {
    match err {
        CheckError::StoreIntegrity(msg) => CacheError::Integrity(msg),
        CheckError::Serialization(msg) => CacheError::Serialization(msg),
        other => CacheError::Io(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use kayo_dsl::lang::cache::{
        ArtifactCache, CacheArtifactKind, CacheKey, ToolchainId, compute_cache_blob_digest,
    };
    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::CasArtifactCache;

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
            ToolchainId::dev(),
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
        let tc = ToolchainId::dev();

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

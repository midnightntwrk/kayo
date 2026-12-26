#![forbid(unsafe_code)]
//! Content-addressed toolchain identity and storage-agnostic [`ArtifactCache`] adapter for
//! `kayo-dsl`, backed by the unified workspace primitives in [`kayo_cas_core`].

#[cfg(not(target_arch = "wasm32"))]
use std::sync::OnceLock;

pub use kayo_cas_core::{
    ArtifactCache, ArtifactKind as CacheArtifactKind, CacheBlob, CacheError, CacheKey,
    CacheLeaseGuard, MemoryCache, NoopCache, TOOLCHAIN_CANON_VERSION, TOOLCHAIN_DRIVER_VERSION,
    TOOLCHAIN_EVAL_VERSION, TOOLCHAIN_PROJECTION_VERSION, ToolchainId,
    compute_blob_digest_with_refs as compute_cache_blob_digest, update_len_prefixed,
    update_opt_len_prefixed,
};
use serde::{Deserialize, Serialize};

mod keys;
pub use keys::*;

#[cfg(not(target_arch = "wasm32"))]
static LEAN_VERSION: OnceLock<Option<String>> = OnceLock::new();

/// Builds [`ToolchainId::current`] populated with the runtime `rustc -vV` and `z3` identities
/// (resolved once per process), `lean --version`, and the `kore-lean` binary digest.
#[must_use]
pub fn detect_external_tools() -> ToolchainId {
    #[cfg_attr(target_arch = "wasm32", expect(unused_mut, reason = "no host tools on wasm32"))]
    let mut id = ToolchainId::current();
    #[cfg(not(target_arch = "wasm32"))]
    {
        use kayo_process::tools::{ResolvedZ3, resolved_rustc, resolved_z3};
        id.rustc_version = resolved_rustc().map(|rustc| rustc.version_verbose.clone());
        id.z3_version = resolved_z3().map(ResolvedZ3::cache_label);
        id.lean_version.clone_from(
            LEAN_VERSION.get_or_init(|| probe_command_stdout("lean", &["--version"])),
        );
        id.kore_lean_digest = kore_lean_digest();
    }
    id
}

#[cfg(unix)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FileStatKey {
    dev: u64,
    ino: u64,
    size: u64,
    mtime: i64,
    mtime_nsec: i64,
    ctime: i64,
    ctime_nsec: i64,
}

#[cfg(unix)]
impl FileStatKey {
    fn of(meta: &std::fs::Metadata) -> Self {
        use std::os::unix::fs::MetadataExt as _;
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            size: meta.size(),
            mtime: meta.mtime(),
            mtime_nsec: meta.mtime_nsec(),
            ctime: meta.ctime(),
            ctime_nsec: meta.ctime_nsec(),
        }
    }
}

#[cfg(all(not(unix), not(target_arch = "wasm32")))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FileStatKey {
    size: u64,
    modified: Option<std::time::SystemTime>,
}

#[cfg(all(not(unix), not(target_arch = "wasm32")))]
impl FileStatKey {
    fn of(meta: &std::fs::Metadata) -> Self {
        Self {
            size: meta.len(),
            modified: meta.modified().ok(),
        }
    }
}

/// Returns the `BLAKE3` digest of the resolved `kore-lean` binary.
///
/// The digest is memoized under the binary's `(dev, ino, size, mtime, ctime)` stat key, so a
/// long-lived process re-hashes after an in-place rebuild while Nix store paths (fixed `mtime`)
/// stay distinguished by inode. Non-unix hosts key on `(len, modified)`, which is weaker.
#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub fn kore_lean_digest() -> Option<String> {
    kore_lean_digest_at(&super::compare::resolve_kore_lean_binary()?)
}

#[cfg(not(target_arch = "wasm32"))]
fn kore_lean_digest_at(path: &std::path::Path) -> Option<String> {
    type Memo = Option<(std::path::PathBuf, FileStatKey, String)>;
    static MEMO: std::sync::Mutex<Memo> = std::sync::Mutex::new(None);

    let file = std::fs::File::open(path).ok()?;
    let stat = FileStatKey::of(&file.metadata().ok()?);
    {
        let memo = MEMO.lock().ok()?;
        if let Some((memo_path, memo_stat, digest)) = memo.as_ref()
            && memo_path == path
            && *memo_stat == stat
        {
            return Some(digest.clone());
        }
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-lang-verify:v1:kore-lean-binary\0");
    let mut reader: &std::fs::File = &file;
    std::io::copy(&mut reader, &mut hasher).ok()?;
    let digest = hasher.finalize().to_hex().to_string();
    if let Ok(mut memo) = MEMO.lock() {
        *memo = Some((path.to_path_buf(), stat, digest.clone()));
    }
    Some(digest)
}

const DOMAIN_HOOKS_DIGEST: &[u8] = b"kayo-lang-verify:v2:hooks-digest\0";

/// Fingerprint the configured hook providers.
///
/// Each binding folds its name, its engine identity, and
/// [`kayo_hooks::WasmHookRuntime::runtime_digest`], which covers the module identity, the
/// sorted runtime digests of linked providers, the compilation target, the pooling-allocator
/// mode, and every [`kayo_hooks::GuestPoolConfig`] field.
#[must_use]
pub fn compute_hooks_digest(
    wasm_hooks: &std::collections::BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN_HOOKS_DIGEST);
    h.update(&u64::try_from(wasm_hooks.len()).unwrap_or(u64::MAX).to_le_bytes());
    for (name, rt) in wasm_hooks {
        update_len_prefixed(&mut h, name.as_bytes());
        update_len_prefixed(&mut h, rt.engine_identity().as_bytes());
        h.update(&rt.runtime_digest());
    }
    h.finalize().to_hex().to_string()
}

fn cache_result<T>(
    key: &CacheKey,
    operation: &str,
    result: Result<T, impl std::fmt::Display>,
) -> Option<T> {
    result
        .inspect_err(|err| {
            eprintln!(
                "{} cache {operation} failed for {}: {err}",
                key.domain,
                key.digest()
            );
        })
        .ok()
}

/// Read a JSON outcome record. Report broken references and malformed records before recomputation.
pub fn load_outcome_record<T: serde::de::DeserializeOwned>(
    cache: &dyn ArtifactCache,
    key: &CacheKey,
) -> Option<T> {
    let digest = cache_result(key, "read reference", cache.get_ref(key.domain, key))??;
    let blob = cache_result(key, "read blob", cache.get_blob(&digest))?;
    let blob = cache_result(
        key,
        "read blob",
        blob.ok_or_else(|| format!("missing blob {digest}")),
    )?;
    if blob.kind != CacheArtifactKind::OutcomeRecord || blob.schema != key.schema_version {
        eprintln!(
            "{} cache invalid envelope for {}: {:?} schema {}, expected outcome schema {}",
            key.domain,
            key.digest(),
            blob.kind,
            blob.schema,
            key.schema_version
        );
        return None;
    }
    cache_result(key, "decode", serde_json::from_slice(&blob.payload))
}

/// Publish a JSON outcome record. Cache failures are diagnostic and leave the computed result usable.
pub fn store_outcome_record<T: Serialize>(cache: &dyn ArtifactCache, key: &CacheKey, value: &T) {
    if let Some(bytes) = cache_result(key, "encode", serde_json::to_vec(value))
        && let Some(digest) = cache_result(
            key,
            "write blob",
            cache.put_blob(
                CacheArtifactKind::OutcomeRecord,
                key.schema_version,
                &[],
                &bytes,
            ),
        )
    {
        cache_result(
            key,
            "write reference",
            cache.put_ref(key.domain, key, digest),
        );
    }
}

/// Load the outcome of `key`, or compute and store it.
///
/// `compute` is a plain `fn` so that it cannot capture an input missing from `key`.
pub fn cached_outcome_record<K: TypedCacheKey, V: Serialize + serde::de::DeserializeOwned>(
    cache: &dyn ArtifactCache,
    toolchain: ToolchainId,
    key: &K,
    compute: fn(&K) -> V,
) -> V {
    let cache_key = key.cache_key(toolchain);
    load_outcome_record(cache, &cache_key).unwrap_or_else(|| {
        let value = compute(key);
        store_outcome_record(cache, &cache_key, &value);
        value
    })
}

/// Deterministically persistable backend outcome.
///
/// Structurally excludes `Incomplete` (fuel/timeout/OOM/signal), `Error` (tool/environment
/// failures), `NotRun`, and `NotApplicable` so non-deterministic or transient outcomes can
/// never be serialized into the content-addressed cache.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PersistableOutcome {
    /// Deterministic finished value (canonical string encoding, zero `Debug` formatting).
    Finished {
        /// Canonical value representation.
        value: String,
    },
    /// Deterministic static or runtime refusal.
    Refused {
        /// Canonical kebab-case refusal code.
        code: String,
        /// Static vs runtime refusal phase.
        phase: super::compare::RefusalPhase,
    },
}

impl TryFrom<&super::compare::CanonicalOutcome> for PersistableOutcome {
    type Error = ();

    fn try_from(outcome: &super::compare::CanonicalOutcome) -> Result<Self, Self::Error> {
        match outcome {
            super::compare::CanonicalOutcome::Finished { value } => {
                Ok(Self::Finished { value: value.clone() })
            }
            super::compare::CanonicalOutcome::Refused { code, phase } => Ok(Self::Refused {
                code: code.clone(),
                phase: *phase,
            }),
            super::compare::CanonicalOutcome::Incomplete { .. }
            | super::compare::CanonicalOutcome::Error { .. }
            | super::compare::CanonicalOutcome::SoundnessFault { .. }
            | super::compare::CanonicalOutcome::NotRun { .. }
            | super::compare::CanonicalOutcome::NotApplicable => Err(()),
        }
    }
}

impl From<PersistableOutcome> for super::compare::CanonicalOutcome {
    fn from(outcome: PersistableOutcome) -> Self {
        match outcome {
            PersistableOutcome::Finished { value } => Self::Finished { value },
            PersistableOutcome::Refused { code, phase } => Self::Refused { code, phase },
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn probe_command_stdout(program: &str, args: &[&str]) -> Option<String> {
    let mut spec = kayo_process::ProcessSpec::new(program)
        .args(args)
        .timeout(std::time::Duration::from_secs(30))
        .without_concurrency_limit();
    if program == "lean"
        && let Some(dir) =
            kayo_process::find_repo_resource(Some("KAYO_PRELUDE_DIR"), "lean/kayo-prelude")
    {
        spec = spec.current_dir(dir);
    }
    let output = kayo_process::run(&spec).ok()?;
    if !output.success() {
        return None;
    }
    let text = String::from_utf8(output.stdout).ok()?;
    let trimmed = text.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed.to_owned())
    }
}

#[cfg(test)]
mod tests {
    use kayo_kore::ContentDigest;

    use super::{
        ArtifactCache, CacheArtifactKind, CacheKey, MemoryCache, NoopCache, ToolchainId,
        compute_cache_blob_digest,
    };

    #[test]
    fn toolchain_id_digest_is_deterministic_and_sensitive_to_every_tool() {
        let base = ToolchainId::ephemeral();
        assert_eq!(base.digest(), ToolchainId::ephemeral().digest());
        if kayo_cas_core::exe_fingerprint().is_some() {
            assert_ne!(base.digest(), ToolchainId::current().digest());
        }
        assert_ne!(
            base.digest(),
            base.clone().with_kore_lean_digest("abc").digest()
        );
        assert_ne!(
            base.digest(),
            base.clone().with_rustc_version("rustc 1.90.0").digest()
        );
        assert_ne!(
            base.digest(),
            base.clone().with_wasmtime_version("29.0.0").digest()
        );
        assert_ne!(
            base.digest(),
            base.clone().with_z3_version("4.13.0").digest()
        );
        assert_ne!(
            base.digest(),
            base.clone().with_lean_version("4.14.0").digest()
        );
    }

    #[test]
    fn memory_cache_roundtrip_and_key_isolation() {
        let cache = MemoryCache::new();
        let leaf = cache
            .put_blob(CacheArtifactKind::CaseCoverage, 1, &[], b"leaf")
            .expect("put leaf");
        let parent = cache
            .put_blob(CacheArtifactKind::OutcomeRecord, 1, &[leaf], b"parent")
            .expect("put parent");
        assert_eq!(cache.blob_count(), 2);

        let loaded = cache
            .get_blob(&parent)
            .expect("get parent")
            .expect("parent present");
        assert_eq!(loaded.kind, CacheArtifactKind::OutcomeRecord);
        assert_eq!(loaded.schema, 1);
        assert_eq!(loaded.refs, vec![leaf]);
        assert_eq!(loaded.payload, b"parent");

        let payload_digest = ContentDigest::from_bytes(*blake3::hash(b"input-1").as_bytes());
        let key_a = CacheKey::new("test-ns", 1, ToolchainId::ephemeral(), payload_digest);
        let key_b = CacheKey::new(
            "test-ns",
            1,
            ToolchainId::ephemeral().with_z3_version("4.13.0"),
            payload_digest,
        );
        let _lease = cache.acquire_lease("test").expect("lease");
        cache
            .put_ref("test-ns", &key_a, parent)
            .expect("put ref key_a");
        assert_eq!(
            cache.get_ref("test-ns", &key_a).expect("get ref key_a"),
            Some(parent)
        );
        assert_eq!(
            cache.get_ref("test-ns", &key_b).expect("get ref key_b"),
            None
        );
    }

    #[test]
    fn detect_external_tools_has_no_compile_time_rustc() {
        let source = include_str!("cache.rs");
        let forbidden = concat!("rustc_version", "_verbose");
        assert!(!source.contains(forbidden));
        let detected = super::detect_external_tools();
        assert_eq!(
            detected.rustc_version.as_deref(),
            kayo_process::tools::resolved_rustc().map(|r| r.version_verbose.as_str())
        );
        assert!(
            !detected.exe_digest.contains(':'),
            "kore-lean digest must live in its own field"
        );
    }

    #[cfg(unix)]
    #[test]
    fn kore_lean_digest_revalidates_on_ctime() {
        use std::os::unix::fs::MetadataExt as _;

        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("kore-lean");
        std::fs::write(&path, b"binary-A").expect("write A");
        let first = super::kore_lean_digest_at(&path).expect("digest A");
        assert_eq!(super::kore_lean_digest_at(&path), Some(first.clone()));

        let before = std::fs::metadata(&path).expect("stat A");
        let mtime = before.modified().expect("mtime A");
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        loop {
            std::fs::write(&path, b"binary-B").expect("rewrite in place");
            std::fs::File::options()
                .write(true)
                .open(&path)
                .expect("open B")
                .set_modified(mtime)
                .expect("restore mtime");
            let after = std::fs::metadata(&path).expect("stat B");
            if (after.ctime(), after.ctime_nsec()) != (before.ctime(), before.ctime_nsec())
                || std::time::Instant::now() > deadline
            {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let second = super::kore_lean_digest_at(&path).expect("digest B");
        assert_ne!(first, second, "same length + restored mtime must still re-hash via ctime");
    }

    #[test]
    fn hooks_digest_is_domain_separated_and_reads_runtime_digest() {
        let empty = std::collections::BTreeMap::new();
        let digest = super::compute_hooks_digest(&empty);
        assert_eq!(digest, super::compute_hooks_digest(&empty));
        assert_ne!(digest, blake3::Hasher::new().finalize().to_hex().to_string());
        let source = include_str!("cache.rs");
        let body = source
            .split("pub fn compute_hooks_digest(")
            .nth(1)
            .and_then(|rest| rest.split("\n}\n").next())
            .expect("compute_hooks_digest body");
        assert!(body.contains(".runtime_digest()"));
        assert!(!body.contains(".module_identity()"));
    }

    #[test]
    fn noop_cache_always_misses_and_tags_roundtrip() {
        let noop = NoopCache;
        let d = noop
            .put_blob(CacheArtifactKind::LalrTable, 1, &[], b"table")
            .expect("put noop");
        assert_eq!(
            d,
            compute_cache_blob_digest(CacheArtifactKind::LalrTable, 1, &[], b"table")
        );
        assert_eq!(noop.get_blob(&d).expect("get noop"), None);

        for kind in CacheArtifactKind::ALL {
            assert_eq!(
                CacheArtifactKind::from_domain_tag(kind.domain_tag()),
                Some(kind)
            );
        }
    }
}

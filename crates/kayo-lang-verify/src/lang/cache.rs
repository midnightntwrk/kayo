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
static DETECTED_EXTERNAL_TOOLS: OnceLock<ExternalToolVersions> = OnceLock::new();

#[cfg(not(target_arch = "wasm32"))]
#[derive(Clone, Debug)]
struct ExternalToolVersions {
    rustc: Option<String>,
    z3: Option<String>,
    lean: Option<String>,
}

/// Builds [`ToolchainId::current`] populated with lazily probed `rustc -vV`, `z3 --version`,
/// `lean --version`, and `kore-lean` binary digests on native hosts.
#[must_use]
pub fn detect_external_tools() -> ToolchainId {
    #[cfg_attr(target_arch = "wasm32", allow(unused_mut))]
    let mut id = ToolchainId::current();
    #[cfg(not(target_arch = "wasm32"))]
    {
        let probed = DETECTED_EXTERNAL_TOOLS.get_or_init(|| ExternalToolVersions {
            rustc: runtime_rustc_version(probe_command_stdout("rustc", &["-vV"])),
            z3: probe_command_stdout("z3", &["--version"]),
            lean: probe_command_stdout("lean", &["--version"]),
        });
        id.rustc_version.clone_from(&probed.rustc);
        id.z3_version.clone_from(&probed.z3);
        id.lean_version.clone_from(&probed.lean);
        if let Some(path) = super::compare::resolve_kore_lean_binary()
            && let Ok(bytes) = std::fs::read(path)
        {
            id.exe_digest.push(':');
            id.exe_digest.push_str(&blake3::hash(&bytes).to_hex());
        }
    }
    id
}

/// Fingerprint the configured hook providers and their execution limits.
#[must_use]
pub fn compute_hooks_digest(
    wasm_hooks: &std::collections::BTreeMap<String, std::sync::Arc<kayo_hooks::WasmHookRuntime>>,
) -> String {
    let mut h = blake3::Hasher::new();
    for (name, rt) in wasm_hooks {
        update_len_prefixed(&mut h, name.as_bytes());
        update_len_prefixed(&mut h, rt.engine_identity().as_bytes());
        let cfg = rt.pool_config();
        h.update(&cfg.max_instances.to_le_bytes());
        h.update(&[u8::from(cfg.fallback_to_ondemand)]);
        h.update(&cfg.fuel_per_call.to_le_bytes());
        let mem = u64::try_from(cfg.max_memory_bytes).unwrap_or(u64::MAX);
        h.update(&mem.to_le_bytes());
        update_len_prefixed(&mut h, rt.wasm_bytes());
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
fn runtime_rustc_version(live: Option<String>) -> Option<String> {
    live.or_else(|| {
        let built = kayo_cas_core::rustc_version_verbose();
        (!built.is_empty()).then(|| built.to_owned())
    })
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

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn toolchain_prefers_live_rustc_and_falls_back_on_probe_failure() {
        let live = "live rustc".to_owned();
        assert_eq!(super::runtime_rustc_version(Some(live.clone())), Some(live));
        assert_eq!(
            super::runtime_rustc_version(None).as_deref(),
            Some(kayo_cas_core::rustc_version_verbose())
        );
        if let Some(version) = super::probe_command_stdout("rustc", &["-vV"]) {
            assert_eq!(super::detect_external_tools().rustc_version, Some(version));
        }
    }

    #[test]
    fn toolchain_id_digest_is_deterministic_and_sensitive_to_every_tool() {
        let base = ToolchainId::dev();
        assert_eq!(base.digest(), ToolchainId::dev().digest());
        assert_ne!(base.digest(), ToolchainId::current().digest());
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
        let key_a = CacheKey::new("test-ns", 1, ToolchainId::dev(), payload_digest);
        let key_b = CacheKey::new(
            "test-ns",
            1,
            ToolchainId::dev().with_z3_version("4.13.0"),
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

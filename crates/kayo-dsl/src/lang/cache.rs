//! Content-addressed toolchain identity (`ToolchainId`) and storage-agnostic [`ArtifactCache`]
//! boundary for `kayo-dsl`.
//!
//! Kept strictly free of native-only compression/locking crates so `kayo-dsl` continues to
//! compile cleanly for `wasm32` browser targets while CLI callers supply a `CasStore`-backed
//! adapter.

use std::any::Any;
use std::collections::BTreeMap;
use std::sync::{OnceLock, RwLock};

use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Current semantic evaluator version folded into [`ToolchainId`].
pub const TOOLCHAIN_EVAL_VERSION: u32 = 1;

/// Current canonicalization / hashing version folded into [`ToolchainId`].
pub const TOOLCHAIN_CANON_VERSION: u32 = 1;

/// Current projection engine version folded into [`ToolchainId`].
pub const TOOLCHAIN_PROJECTION_VERSION: u32 = 1;

/// Current native/wasm driver version folded into [`ToolchainId`].
pub const TOOLCHAIN_DRIVER_VERSION: u32 = 1;

const TOOLCHAIN_ID_DOMAIN: &[u8] = b"kayo-dsl:v1:toolchain-id\0";
const CACHE_KEY_DOMAIN: &[u8] = b"kayo-dsl:v1:cache-key\0";
const CACHE_BLOB_DIGEST_DOMAIN: &[u8] = b"kayo-cas-blob-v2\0";

static CURRENT_EXE_DIGEST: OnceLock<String> = OnceLock::new();
#[cfg(not(target_arch = "wasm32"))]
static DETECTED_EXTERNAL_TOOLS: OnceLock<ExternalToolVersions> = OnceLock::new();

#[cfg(not(target_arch = "wasm32"))]
#[derive(Clone, Debug)]
struct ExternalToolVersions {
    rustc: Option<String>,
    z3: Option<String>,
    lean: Option<String>,
}

/// Feeds a length-prefixed byte slice (`u64::to_le_bytes(len) || bytes`) into `hasher`
/// for unambiguous canonical framing.
pub fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

/// Feeds an optional string (`0` when `None`, `1 || len_prefixed(s)` when `Some`) into `hasher`.
pub fn update_opt_len_prefixed(hasher: &mut blake3::Hasher, value: Option<&str>) {
    match value {
        Some(text) => {
            hasher.update(&[1]);
            update_len_prefixed(hasher, text.as_bytes());
        }
        None => {
            hasher.update(&[0]);
        }
    }
}

/// Compiler, evaluator, and external-tool identity required by every content-addressed cache key.
///
/// Intentionally does **not** implement [`Default`] so callers cannot accidentally omit
/// toolchain identity when constructing a [`CacheKey`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ToolchainId {
    /// Evaluator semantics version.
    pub eval_version: u32,
    /// Canonicalization and content-hashing version.
    pub canon_version: u32,
    /// Projection schema/evaluator version.
    pub projection_version: u32,
    /// Native/WASM compilation driver version.
    pub driver_version: u32,
    /// Hex-encoded `BLAKE3` digest of the running binary (or explicit `"dev"` / `"wasm32"`).
    pub exe_digest: String,
    /// Optional `rustc -vV` identity for native compilation artifacts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rustc_version: Option<String>,
    /// Optional Wasmtime runtime version for WASM execution artifacts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub wasmtime_version: Option<String>,
    /// Optional Z3 solver version for SMT proof/refutation artifacts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub z3_version: Option<String>,
    /// Optional Lean 4 version for kernel proof receipts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_version: Option<String>,
}

impl ToolchainId {
    /// Builds the [`ToolchainId`] for the currently executing binary using its `BLAKE3` digest.
    #[must_use]
    pub fn current() -> Self {
        Self {
            eval_version: TOOLCHAIN_EVAL_VERSION,
            canon_version: TOOLCHAIN_CANON_VERSION,
            projection_version: TOOLCHAIN_PROJECTION_VERSION,
            driver_version: TOOLCHAIN_DRIVER_VERSION,
            exe_digest: current_exe_digest().to_owned(),
            rustc_version: None,
            wasmtime_version: None,
            z3_version: None,
            lean_version: None,
        }
    }

    /// Builds a [`ToolchainId`] with an explicit `"dev"` binary opt-out for deterministic tests
    /// that must not vary across test-binary rebuilds.
    #[must_use]
    pub fn dev() -> Self {
        Self {
            eval_version: TOOLCHAIN_EVAL_VERSION,
            canon_version: TOOLCHAIN_CANON_VERSION,
            projection_version: TOOLCHAIN_PROJECTION_VERSION,
            driver_version: TOOLCHAIN_DRIVER_VERSION,
            exe_digest: "dev".to_owned(),
            rustc_version: None,
            wasmtime_version: None,
            z3_version: None,
            lean_version: None,
        }
    }

    /// Builds [`Self::current`] populated with lazily probed `rustc -vV`, `z3 --version`, and
    /// `lean --version` outputs on native hosts.
    #[must_use]
    pub fn detect_external_tools() -> Self {
        let mut id = Self::current();
        #[cfg(not(target_arch = "wasm32"))]
        {
            let probed = DETECTED_EXTERNAL_TOOLS.get_or_init(|| ExternalToolVersions {
                rustc: probe_command_stdout("rustc", &["-vV"]),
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

    /// Attaches an explicit `rustc -vV` version string.
    #[must_use]
    pub fn with_rustc_version(mut self, version: impl Into<String>) -> Self {
        self.rustc_version = Some(version.into());
        self
    }

    /// Attaches an explicit Wasmtime version string.
    #[must_use]
    pub fn with_wasmtime_version(mut self, version: impl Into<String>) -> Self {
        self.wasmtime_version = Some(version.into());
        self
    }

    /// Attaches an explicit Z3 version string.
    #[must_use]
    pub fn with_z3_version(mut self, version: impl Into<String>) -> Self {
        self.z3_version = Some(version.into());
        self
    }

    /// Attaches an explicit Lean 4 version string.
    #[must_use]
    pub fn with_lean_version(mut self, version: impl Into<String>) -> Self {
        self.lean_version = Some(version.into());
        self
    }

    /// Computes a deterministic, length-prefixed `BLAKE3` digest over all toolchain fields.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = blake3::Hasher::new();
        hasher.update(TOOLCHAIN_ID_DOMAIN);
        hasher.update(&self.eval_version.to_le_bytes());
        hasher.update(&self.canon_version.to_le_bytes());
        hasher.update(&self.projection_version.to_le_bytes());
        hasher.update(&self.driver_version.to_le_bytes());
        update_len_prefixed(&mut hasher, self.exe_digest.as_bytes());
        update_opt_len_prefixed(&mut hasher, self.rustc_version.as_deref());
        update_opt_len_prefixed(&mut hasher, self.wasmtime_version.as_deref());
        update_opt_len_prefixed(&mut hasher, self.z3_version.as_deref());
        update_opt_len_prefixed(&mut hasher, self.lean_version.as_deref());
        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
    }
}

/// Append-only artifact kind domain tags mirroring `kayo_check::ArtifactKind` (`1..=16`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CacheArtifactKind {
    /// Compiled bundle manifest reference (tag `1`).
    CompiledBundleRef,
    /// Raw execution artifact (tag `2`).
    RunArtifact,
    /// Dense rule-hit coverage snapshot (tag `3`).
    CoverageSnapshot,
    /// Cached projected value (tag `4`).
    ProjectionValue,
    /// Content-addressed execution outcome record (tag `5`).
    OutcomeRecord,
    /// Dependency set for selective invalidation (tag `6`).
    DepSet,
    /// Per-case coverage witness (tag `7`).
    CaseCoverage,
    /// Cached external oracle outcome (tag `8`).
    OracleOutcome,
    /// Prepared corpus or test vector (tag `9`).
    PreparedVector,
    /// Mutant kill witness (tag `10`).
    MutantKillWitness,
    /// Z3 counterexample / refutation witness (tag `11`).
    Z3Refutation,
    /// Z3 proof / unsat certificate (tag `12`).
    Z3Proof,
    /// Lean proof verification receipt (tag `13`).
    LeanReceipt,
    /// Cached compiler/IR transformation result (tag `14`).
    TransformResult,
    /// Serialized LALR(1) grammar parse table (tag `15`).
    LalrTable,
    /// Elaborated core IR artifact (tag `16`).
    ElaboratedCore,
}

impl CacheArtifactKind {
    /// Every [`CacheArtifactKind`] variant in canonical tag order.
    pub const ALL: [Self; 16] = [
        Self::CompiledBundleRef,
        Self::RunArtifact,
        Self::CoverageSnapshot,
        Self::ProjectionValue,
        Self::OutcomeRecord,
        Self::DepSet,
        Self::CaseCoverage,
        Self::OracleOutcome,
        Self::PreparedVector,
        Self::MutantKillWitness,
        Self::Z3Refutation,
        Self::Z3Proof,
        Self::LeanReceipt,
        Self::TransformResult,
        Self::LalrTable,
        Self::ElaboratedCore,
    ];

    /// Returns the stable append-only domain byte matching `kayo_check::ArtifactKind::domain_tag`.
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    pub const fn domain_tag(self) -> u8 {
        match self {
            Self::CompiledBundleRef => 1,
            Self::RunArtifact => 2,
            Self::CoverageSnapshot => 3,
            Self::ProjectionValue => 4,
            Self::OutcomeRecord => 5,
            Self::DepSet => 6,
            Self::CaseCoverage => 7,
            Self::OracleOutcome => 8,
            Self::PreparedVector => 9,
            Self::MutantKillWitness => 10,
            Self::Z3Refutation => 11,
            Self::Z3Proof => 12,
            Self::LeanReceipt => 13,
            Self::TransformResult => 14,
            Self::LalrTable => 15,
            Self::ElaboratedCore => 16,
        }
    }

    /// Resolves a [`CacheArtifactKind`] from its append-only domain byte.
    #[must_use]
    pub const fn from_domain_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::CompiledBundleRef),
            2 => Some(Self::RunArtifact),
            3 => Some(Self::CoverageSnapshot),
            4 => Some(Self::ProjectionValue),
            5 => Some(Self::OutcomeRecord),
            6 => Some(Self::DepSet),
            7 => Some(Self::CaseCoverage),
            8 => Some(Self::OracleOutcome),
            9 => Some(Self::PreparedVector),
            10 => Some(Self::MutantKillWitness),
            11 => Some(Self::Z3Refutation),
            12 => Some(Self::Z3Proof),
            13 => Some(Self::LeanReceipt),
            14 => Some(Self::TransformResult),
            15 => Some(Self::LalrTable),
            16 => Some(Self::ElaboratedCore),
            _ => None,
        }
    }
}

const _: () = {
    let mut seen = [false; 256];
    let mut i = 0;
    while i < CacheArtifactKind::ALL.len() {
        let tag = CacheArtifactKind::ALL[i].domain_tag();
        assert!(tag != 0, "CacheArtifactKind tags must be non-zero");
        assert!(!seen[tag as usize], "CacheArtifactKind tags must be unique");
        seen[tag as usize] = true;
        i += 1;
    }
};

/// Computes the canonical `BLAKE3` digest for a cached blob envelope, matching
/// `kayo_check::cas::compute_blob_digest_with_refs` byte-for-byte.
#[must_use]
pub fn compute_cache_blob_digest(
    kind: CacheArtifactKind,
    schema: u16,
    refs: &[ContentDigest],
    payload: &[u8],
) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CACHE_BLOB_DIGEST_DOMAIN);
    hasher.update(&[kind.domain_tag()]);
    hasher.update(&schema.to_le_bytes());
    let ref_count = u64::try_from(refs.len()).unwrap_or(u64::MAX);
    hasher.update(&ref_count.to_le_bytes());
    for target in refs {
        hasher.update(target.as_bytes());
    }
    hasher.update(payload);
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

/// Strongly-typed cache lookup key requiring domain separation, schema version, and a
/// mandatory [`ToolchainId`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CacheKey {
    /// Static domain separator for this cache namespace.
    pub domain: &'static str,
    /// Schema version of the cached value format.
    pub schema_version: u16,
    /// Required toolchain identity that invalidates stale entries on upgrades.
    pub toolchain: ToolchainId,
    /// Content digest of the canonical input payload.
    pub payload_digest: ContentDigest,
}

impl CacheKey {
    /// Constructs a [`CacheKey`] with explicit domain, schema version, toolchain identity,
    /// and canonical input digest.
    #[must_use]
    pub const fn new(
        domain: &'static str,
        schema_version: u16,
        toolchain: ToolchainId,
        payload_digest: ContentDigest,
    ) -> Self {
        Self {
            domain,
            schema_version,
            toolchain,
            payload_digest,
        }
    }

    /// Constructs a [`CacheKey`] by length-prefixed `BLAKE3` hashing of canonical input parts.
    #[must_use]
    pub fn from_parts(
        domain: &'static str,
        schema_version: u16,
        toolchain: ToolchainId,
        parts: &[&[u8]],
    ) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(domain.as_bytes());
        hasher.update(&[0]);
        for part in parts {
            update_len_prefixed(&mut hasher, part);
        }
        Self::new(
            domain,
            schema_version,
            toolchain,
            ContentDigest::from_bytes(*hasher.finalize().as_bytes()),
        )
    }

    /// Computes the deterministic `BLAKE3` digest for this lookup key.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = blake3::Hasher::new();
        hasher.update(CACHE_KEY_DOMAIN);
        update_len_prefixed(&mut hasher, self.domain.as_bytes());
        hasher.update(&self.schema_version.to_le_bytes());
        hasher.update(self.toolchain.digest().as_bytes());
        hasher.update(self.payload_digest.as_bytes());
        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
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

/// Verified blob returned by [`ArtifactCache::get_blob`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheBlob {
    /// Artifact kind domain tag.
    pub kind: CacheArtifactKind,
    /// Payload schema version.
    pub schema: u16,
    /// Outgoing content digests traced transitively during GC.
    pub refs: Vec<ContentDigest>,
    /// Raw payload bytes.
    pub payload: Vec<u8>,
}

/// Opaque RAII lease guard returned by [`ArtifactCache::acquire_lease`].
///
/// Dropping this value releases the underlying store's GC lease (if any).
#[must_use = "dropping a CacheLeaseGuard immediately releases GC protection"]
#[derive(Debug)]
pub struct CacheLeaseGuard {
    _inner: Option<Box<dyn Any + Send + Sync>>,
}

impl CacheLeaseGuard {
    /// Returns a no-op lease guard for in-memory or disabled caches.
    pub const fn noop() -> Self {
        Self { _inner: None }
    }

    /// Wraps an arbitrary backend lease guard so dropping this guard drops `inner`.
    pub fn wrap<T: Any + Send + Sync + 'static>(inner: T) -> Self {
        Self {
            _inner: Some(Box::new(inner)),
        }
    }
}

/// Errors returned by [`ArtifactCache`] implementations.
#[derive(Debug, Error)]
pub enum CacheError {
    /// Underlying I/O or lock failure.
    #[error("artifact cache I/O error: {0}")]
    Io(String),
    /// Checksum, schema, or structural integrity failure.
    #[error("artifact cache integrity error: {0}")]
    Integrity(String),
    /// Serialization or deserialization error.
    #[error("artifact cache serialization error: {0}")]
    Serialization(String),
}

/// Storage-agnostic content-addressed artifact cache trait for `kayo-dsl` subsystems.
pub trait ArtifactCache: Send + Sync {
    /// Stores a blob with explicit `schema` and outgoing `refs`, returning its content digest.
    ///
    /// # Errors
    /// Returns [`CacheError`] if encoding or persistence fails.
    fn put_blob(
        &self,
        kind: CacheArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError>;

    /// Loads and verifies a blob by its content `digest`.
    ///
    /// # Errors
    /// Returns [`CacheError::Integrity`] on checksum mismatch or corruption.
    fn get_blob(&self, digest: &ContentDigest) -> Result<Option<CacheBlob>, CacheError>;

    /// Records a pointer in named ref table `namespace` mapping `key -> target`.
    ///
    /// # Errors
    /// Returns [`CacheError`] if `namespace` is invalid or persistence fails.
    fn put_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
        target: ContentDigest,
    ) -> Result<(), CacheError>;

    /// Looks up a pointer in named ref table `namespace` for `key`.
    ///
    /// # Errors
    /// Returns [`CacheError::Integrity`] if the stored ref entry is corrupted.
    fn get_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
    ) -> Result<Option<ContentDigest>, CacheError>;

    /// Acquires an RAII lease protecting newly written blobs from concurrent GC.
    ///
    /// # Errors
    /// Returns [`CacheError`] if acquiring the lease fails.
    fn acquire_lease(&self, owner: &str) -> Result<CacheLeaseGuard, CacheError>;
}

/// Disabled cache implementation that always misses and never persists data.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoopCache;

impl ArtifactCache for NoopCache {
    fn put_blob(
        &self,
        kind: CacheArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError> {
        Ok(compute_cache_blob_digest(kind, schema, refs, payload))
    }

    fn get_blob(&self, _digest: &ContentDigest) -> Result<Option<CacheBlob>, CacheError> {
        Ok(None)
    }

    fn put_ref(
        &self,
        _namespace: &str,
        _key: &CacheKey,
        _target: ContentDigest,
    ) -> Result<(), CacheError> {
        Ok(())
    }

    fn get_ref(
        &self,
        _namespace: &str,
        _key: &CacheKey,
    ) -> Result<Option<ContentDigest>, CacheError> {
        Ok(None)
    }

    fn acquire_lease(&self, _owner: &str) -> Result<CacheLeaseGuard, CacheError> {
        Ok(CacheLeaseGuard::noop())
    }
}

#[derive(Debug, Default)]
struct MemoryCacheState {
    blobs: BTreeMap<ContentDigest, CacheBlob>,
    refs: BTreeMap<(String, ContentDigest), ContentDigest>,
}

/// Thread-safe, `wasm32`-compatible in-memory [`ArtifactCache`] implementation for tests and
/// browser runtimes.
#[derive(Debug, Default)]
pub struct MemoryCache {
    state: RwLock<MemoryCacheState>,
}

impl MemoryCache {
    /// Creates an empty [`MemoryCache`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the number of stored blobs.
    #[must_use]
    pub fn blob_count(&self) -> usize {
        self.state.read().map_or(0, |guard| guard.blobs.len())
    }
}

impl ArtifactCache for MemoryCache {
    fn put_blob(
        &self,
        kind: CacheArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError> {
        let digest = compute_cache_blob_digest(kind, schema, refs, payload);
        self.state
            .write()
            .map_err(|err| CacheError::Io(format!("memory cache lock poisoned: {err}")))?
            .blobs
            .entry(digest)
            .or_insert_with(|| CacheBlob {
                kind,
                schema,
                refs: refs.to_vec(),
                payload: payload.to_vec(),
            });
        Ok(digest)
    }

    fn get_blob(&self, digest: &ContentDigest) -> Result<Option<CacheBlob>, CacheError> {
        let Some(blob) = self
            .state
            .read()
            .map_err(|err| CacheError::Io(format!("memory cache lock poisoned: {err}")))?
            .blobs
            .get(digest)
            .cloned()
        else {
            return Ok(None);
        };
        let actual = compute_cache_blob_digest(blob.kind, blob.schema, &blob.refs, &blob.payload);
        if actual != *digest {
            return Err(CacheError::Integrity(format!(
                "memory cache digest mismatch: expected {digest}, computed {actual}"
            )));
        }
        Ok(Some(blob))
    }

    fn put_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
        target: ContentDigest,
    ) -> Result<(), CacheError> {
        self.state
            .write()
            .map_err(|err| CacheError::Io(format!("memory cache lock poisoned: {err}")))?
            .refs
            .insert((namespace.to_owned(), key.digest()), target);
        Ok(())
    }

    fn get_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
    ) -> Result<Option<ContentDigest>, CacheError> {
        let guard = self
            .state
            .read()
            .map_err(|err| CacheError::Io(format!("memory cache lock poisoned: {err}")))?;
        Ok(guard
            .refs
            .get(&(namespace.to_owned(), key.digest()))
            .copied())
    }

    fn acquire_lease(&self, _owner: &str) -> Result<CacheLeaseGuard, CacheError> {
        Ok(CacheLeaseGuard::noop())
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn current_exe_digest() -> &'static str {
    use std::fs::File;
    use std::io::Read;
    use std::time::{SystemTime, UNIX_EPOCH};

    CURRENT_EXE_DIGEST.get_or_init(|| {
        let fallback = || {
            let now = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            format!("unreadable-exe-pid-{}-{now}", std::process::id())
        };
        let Ok(path) = std::env::current_exe() else {
            return fallback();
        };
        let Ok(mut file) = File::open(path) else {
            return fallback();
        };
        let mut hasher = blake3::Hasher::new();
        let mut buf = vec![0_u8; 64 * 1024];
        loop {
            match file.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    hasher.update(&buf[..n]);
                }
                Err(_) => return fallback(),
            }
        }
        hasher.finalize().to_hex().to_string()
    })
}

#[cfg(target_arch = "wasm32")]
fn current_exe_digest() -> &'static str {
    CURRENT_EXE_DIGEST.get_or_init(|| "wasm32".to_owned())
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

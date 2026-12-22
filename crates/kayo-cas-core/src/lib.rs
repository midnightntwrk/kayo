#![forbid(unsafe_code)]
//! Dependency-free content-addressed cache primitives, unified [`ArtifactKind`], the runtime
//! pinned-executable fingerprint ([`exe_fingerprint`]), canonical framing helpers, and
//! `wasm32`-clean [`ArtifactCache`] traits shared across the entire Kayo workspace.
//!
//! The [`v2`] module adds typed dependency edges, per-declaration import pins, edge
//! certificates, judge keys, and the `BLAKE3` / RFC 6962 `SHA-256` hash boundary.
//!
//! The `store` feature adds the locked on-disk content-addressed store (`store::CasStore`), the
//! sweepable v2 judge index, and the append-only transparency log.

mod digest;
mod exe;
#[cfg(all(feature = "store", not(target_arch = "wasm32")))]
pub mod store;
pub mod v2;

pub use digest::{ContentDigest, digest_bytes};
pub use exe::{
    EPHEMERAL_EXE_DIGEST, ExeFingerprintError, ExeStat, FileStat, WASM32_EXE_DIGEST,
    exe_fingerprint, exe_fingerprint_status, is_dynamic_loader_name, is_lower_hex_digest,
    pin_current_exe, pinned_exe_stat,
};

use std::any::Any;
use std::collections::BTreeMap;
use std::sync::RwLock;

use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Default envelope schema version for content-addressed blobs.
pub const CAS_BLOB_SCHEMA_VERSION: u16 = 1;

/// Current binary schema version for verified ref-table and GC-root entries.
pub const CAS_REF_SCHEMA_VERSION: u16 = 1;

/// Canonical domain separator for content-addressed blob digests.
pub const BLOB_DIGEST_DOMAIN: &[u8] = b"kayo-cas-blob-v2\0";

/// Current semantic evaluator version folded into [`ToolchainId`].
pub const TOOLCHAIN_EVAL_VERSION: u32 = 1;

/// Current canonicalization / hashing version folded into [`ToolchainId`].
pub const TOOLCHAIN_CANON_VERSION: u32 = 1;

/// Current projection engine version folded into [`ToolchainId`].
pub const TOOLCHAIN_PROJECTION_VERSION: u32 = 1;

/// Current native/wasm driver version folded into [`ToolchainId`].
pub const TOOLCHAIN_DRIVER_VERSION: u32 = 1;

const TOOLCHAIN_ID_DOMAIN: &[u8] = b"kayo-dsl:v2:toolchain-id\0";
const CACHE_KEY_DOMAIN: &[u8] = b"kayo-dsl:v1:cache-key\0";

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

/// Unified, append-only artifact kind domain tags stored inside the content-addressed store.
///
/// Existing tags (`1..=16`) are never renumbered; v2 tags occupy `17..=24`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ArtifactKind {
    /// Reference to a compiled bundle manifest and digest (tag `1`).
    CompiledBundleRef,
    /// Raw execution artifact from an evaluator on a case (tag `2`).
    RunArtifact,
    /// Dense rule-hit coverage snapshot (tag `3`).
    CoverageSnapshot,
    /// Cached projected value for an evaluator and case (tag `4`).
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
    /// Witness proving a mutant kill (tag `10`).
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
    /// Per-declaration v2 import pin (tag `17`).
    ImportPin,
    /// v2 dependency-edge certificate recording the frozen 6-tuple (tag `18`).
    EdgeCert,
    /// v2 judge memoization key (tag `19`).
    JudgeKey,
    /// Recorded hook execution tape (tag `20`).
    HookTape,
    /// LRAT unsatisfiability certificate (tag `21`).
    LratCert,
    /// Transparency-log sign-off record (tag `22`).
    SignOffRecord,
    /// Transparency-log revocation record (tag `23`).
    RevocationRecord,
    /// C2SP transparency-log checkpoint (tag `24`).
    TransparencyCheckpoint,
}

impl ArtifactKind {
    /// Every [`ArtifactKind`] variant in canonical tag order.
    pub const ALL: [Self; 24] = [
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
        Self::ImportPin,
        Self::EdgeCert,
        Self::JudgeKey,
        Self::HookTape,
        Self::LratCert,
        Self::SignOffRecord,
        Self::RevocationRecord,
        Self::TransparencyCheckpoint,
    ];

    /// Returns the stable, append-only domain separation byte for this artifact kind.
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
            Self::ImportPin => 17,
            Self::EdgeCert => 18,
            Self::JudgeKey => 19,
            Self::HookTape => 20,
            Self::LratCert => 21,
            Self::SignOffRecord => 22,
            Self::RevocationRecord => 23,
            Self::TransparencyCheckpoint => 24,
        }
    }

    /// Returns the stable variant name used in v2 `BLAKE3` derive-key contexts
    /// (`kayo/v2/<name>/<fmt_ver>`).
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    pub const fn name(self) -> &'static str {
        match self {
            Self::CompiledBundleRef => "CompiledBundleRef",
            Self::RunArtifact => "RunArtifact",
            Self::CoverageSnapshot => "CoverageSnapshot",
            Self::ProjectionValue => "ProjectionValue",
            Self::OutcomeRecord => "OutcomeRecord",
            Self::DepSet => "DepSet",
            Self::CaseCoverage => "CaseCoverage",
            Self::OracleOutcome => "OracleOutcome",
            Self::PreparedVector => "PreparedVector",
            Self::MutantKillWitness => "MutantKillWitness",
            Self::Z3Refutation => "Z3Refutation",
            Self::Z3Proof => "Z3Proof",
            Self::LeanReceipt => "LeanReceipt",
            Self::TransformResult => "TransformResult",
            Self::LalrTable => "LalrTable",
            Self::ElaboratedCore => "ElaboratedCore",
            Self::ImportPin => "ImportPin",
            Self::EdgeCert => "EdgeCert",
            Self::JudgeKey => "JudgeKey",
            Self::HookTape => "HookTape",
            Self::LratCert => "LratCert",
            Self::SignOffRecord => "SignOffRecord",
            Self::RevocationRecord => "RevocationRecord",
            Self::TransparencyCheckpoint => "TransparencyCheckpoint",
        }
    }

    /// Resolves an [`ArtifactKind`] from its append-only domain tag.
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
            17 => Some(Self::ImportPin),
            18 => Some(Self::EdgeCert),
            19 => Some(Self::JudgeKey),
            20 => Some(Self::HookTape),
            21 => Some(Self::LratCert),
            22 => Some(Self::SignOffRecord),
            23 => Some(Self::RevocationRecord),
            24 => Some(Self::TransparencyCheckpoint),
            _ => None,
        }
    }
}

const _: () = {
    let mut seen = [false; 256];
    let mut i = 0;
    while i < ArtifactKind::ALL.len() {
        let tag = ArtifactKind::ALL[i].domain_tag();
        assert!(tag != 0, "ArtifactKind domain tags must be non-zero");
        assert!(!seen[tag as usize], "ArtifactKind domain tags must be unique");
        assert!(
            tag as usize == i + 1,
            "ArtifactKind::ALL must list domain tags densely in ascending order"
        );
        seen[tag as usize] = true;
        i += 1;
    }
};

/// Computes the domain-separated `BLAKE3` content digest for an artifact kind, schema,
/// outgoing blob references, and payload.
#[must_use]
pub fn compute_blob_digest_with_refs(
    kind: ArtifactKind,
    schema: u16,
    refs: &[ContentDigest],
    payload: &[u8],
) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(BLOB_DIGEST_DOMAIN);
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

/// Computes the canonical `BLAKE3` content digest for a leaf blob with no outgoing references.
#[must_use]
pub fn compute_blob_digest(kind: ArtifactKind, payload: &[u8]) -> ContentDigest {
    compute_blob_digest_with_refs(kind, CAS_BLOB_SCHEMA_VERSION, &[], payload)
}

/// Unified domain-separated `BLAKE3` cache key builder shared across `kayo-check`,
/// `kayo-cli`, and corpus tools.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CasCacheKey {
    digest: ContentDigest,
}

impl CasCacheKey {
    /// Constructs a canonical cache key from `(domain, schema, engine_id, parts)`.
    ///
    /// Every field, including `domain`, is length-prefixed so no two inputs share a byte stream.
    #[must_use]
    pub fn new(domain: &[u8], schema: u16, engine_id: &str, parts: &[&[u8]]) -> Self {
        let mut hasher = blake3::Hasher::new();
        update_len_prefixed(&mut hasher, domain);
        hasher.update(&schema.to_le_bytes());
        update_len_prefixed(&mut hasher, engine_id.as_bytes());
        for part in parts {
            update_len_prefixed(&mut hasher, part);
        }
        Self {
            digest: ContentDigest::from_bytes(*hasher.finalize().as_bytes()),
        }
    }

    /// Returns the underlying 32-byte `BLAKE3` [`ContentDigest`].
    #[must_use]
    pub const fn digest(&self) -> ContentDigest {
        self.digest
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
    /// Lower-hex `BLAKE3` digest of the pinned running executable, or a non-hex ephemeral marker
    /// (for example [`EPHEMERAL_EXE_DIGEST`]) that persistent stores reject.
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
    /// Optional `BLAKE3` digest of the `kore-lean` checker binary.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kore_lean_digest: Option<String>,
}

impl ToolchainId {
    /// Builds the [`ToolchainId`] for the pinned running executable.
    ///
    /// Falls back to [`EPHEMERAL_EXE_DIGEST`] when no fingerprint is available, which makes the
    /// identity non-persistable.
    #[must_use]
    pub fn current() -> Self {
        Self {
            exe_digest: exe_fingerprint().unwrap_or(EPHEMERAL_EXE_DIGEST).to_owned(),
            ..Self::ephemeral()
        }
    }

    /// Builds a non-persistable [`ToolchainId`] keyed by [`EPHEMERAL_EXE_DIGEST`], valid only for
    /// in-memory caches and deterministic unit tests.
    #[must_use]
    pub fn ephemeral() -> Self {
        Self {
            eval_version: TOOLCHAIN_EVAL_VERSION,
            canon_version: TOOLCHAIN_CANON_VERSION,
            projection_version: TOOLCHAIN_PROJECTION_VERSION,
            driver_version: TOOLCHAIN_DRIVER_VERSION,
            exe_digest: EPHEMERAL_EXE_DIGEST.to_owned(),
            rustc_version: None,
            wasmtime_version: None,
            z3_version: None,
            lean_version: None,
            kore_lean_digest: None,
        }
    }

    /// Returns `true` when this identity may key entries in a persistent store.
    #[must_use]
    pub fn is_persistable(&self) -> bool {
        is_lower_hex_digest(&self.exe_digest)
    }

    /// Attaches an explicit `kore-lean` binary digest.
    #[must_use]
    pub fn with_kore_lean_digest(mut self, digest: impl Into<String>) -> Self {
        self.kore_lean_digest = Some(digest.into());
        self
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

    /// Attaches an explicit Z3 solver version string.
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
        update_opt_len_prefixed(&mut hasher, self.kore_lean_digest.as_deref());
        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
    }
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

/// Verified blob returned by [`ArtifactCache::get_blob`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheBlob {
    /// Artifact kind domain tag.
    pub kind: ArtifactKind,
    /// Payload schema version.
    pub schema: u16,
    /// Outgoing content digests traced transitively during GC.
    pub refs: Vec<ContentDigest>,
    /// Raw payload bytes.
    pub payload: Vec<u8>,
}

/// Opaque RAII lease guard returned by [`ArtifactCache::acquire_lease`].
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
    /// A persistent store refused a ref keyed by a non-persistable [`ToolchainId`].
    #[error("refusing persistent ref in `{namespace}` under ephemeral toolchain `{exe_digest}`")]
    EphemeralToolchain {
        /// Ref namespace of the refused write.
        namespace: String,
        /// Offending executable identity.
        exe_digest: String,
    },
}

/// Storage-agnostic content-addressed artifact cache trait.
pub trait ArtifactCache: Send + Sync {
    /// Stores a blob with explicit `schema` and outgoing `refs`, returning its content digest.
    ///
    /// # Errors
    /// Returns [`CacheError`] if encoding or persistence fails.
    fn put_blob(
        &self,
        kind: ArtifactKind,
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

    /// Returns `true` when entries outlive the process, so refs require a persistable
    /// [`ToolchainId`].
    fn is_persistent(&self) -> bool {
        false
    }
}

/// Disabled cache implementation that always misses and never persists data.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoopCache;

impl ArtifactCache for NoopCache {
    fn put_blob(
        &self,
        kind: ArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError> {
        Ok(compute_blob_digest_with_refs(kind, schema, refs, payload))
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

/// Thread-safe, `wasm32`-compatible in-memory [`ArtifactCache`] implementation.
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
        kind: ArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError> {
        let digest = compute_blob_digest_with_refs(kind, schema, refs, payload);
        self.state
            .write()
            .map_err(|_| CacheError::Io("memory cache lock poisoned".to_owned()))?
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
            .map_err(|_| CacheError::Io("memory cache lock poisoned".to_owned()))?
            .blobs
            .get(digest)
            .cloned()
        else {
            return Ok(None);
        };
        let actual =
            compute_blob_digest_with_refs(blob.kind, blob.schema, &blob.refs, &blob.payload);
        if &actual != digest {
            return Err(CacheError::Integrity(format!(
                "memory cache blob digest mismatch: expected {digest}, computed {actual}"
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
        if namespace.is_empty()
            || !namespace
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
        {
            return Err(CacheError::Integrity(format!(
                "invalid cache ref namespace `{namespace}`"
            )));
        }
        self.state
            .write()
            .map_err(|_| CacheError::Io("memory cache lock poisoned".to_owned()))?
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
            .map_err(|_| CacheError::Io("memory cache lock poisoned".to_owned()))?;
        Ok(guard
            .refs
            .get(&(namespace.to_owned(), key.digest()))
            .copied())
    }

    fn acquire_lease(&self, _owner: &str) -> Result<CacheLeaseGuard, CacheError> {
        Ok(CacheLeaseGuard::noop())
    }
}

/// Flushes the entries of directory `dir`; a no-op where directories cannot be opened.
#[cfg(not(target_arch = "wasm32"))]
fn sync_dir(dir: &std::path::Path) -> std::io::Result<()> {
    if cfg!(unix) {
        std::fs::File::open(dir)?.sync_all()?;
    }
    Ok(())
}

#[cfg(not(target_arch = "wasm32"))]
fn create_dir_all_synced(dir: &std::path::Path) -> std::io::Result<()> {
    let missing: Vec<&std::path::Path> = dir
        .ancestors()
        .take_while(|ancestor| !ancestor.as_os_str().is_empty() && !ancestor.exists())
        .collect();
    std::fs::create_dir_all(dir)?;
    for created in missing {
        let holder = created
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or_else(|| std::path::Path::new("."));
        sync_dir(holder)?;
    }
    Ok(())
}

/// Atomically and durably replaces `path` with `bytes` using a sibling temp file, `sync_all`,
/// `rename`, and a sync of the parent directory.
///
/// # Errors
/// Returns an [`std::io::Error`] if directory creation, file writing, syncing, or renaming fails.
/// A failed directory sync is reported after the rename, when `path` already holds `bytes`.
#[cfg(not(target_arch = "wasm32"))]
pub fn atomic_replace(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    atomic_replace_inner(path, bytes, true)
}

/// Atomically replaces a derived, self-verifying cache file at `path` via sibling temp file and
/// `rename` without per-file `fsync` (avoiding thousands of sequential journal flushes on cold
/// cache population while still preventing torn reads across concurrent processes).
///
/// # Errors
/// Returns an [`std::io::Error`] if directory creation, file writing, or renaming fails.
#[cfg(not(target_arch = "wasm32"))]
pub fn atomic_replace_cached(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    atomic_replace_inner(path, bytes, false)
}

#[cfg(not(target_arch = "wasm32"))]
fn atomic_replace_inner(path: &std::path::Path, bytes: &[u8], sync: bool) -> std::io::Result<()> {
    use std::fs::{self, OpenOptions};
    use std::io::Write as _;
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| std::path::Path::new("."));
    if sync {
        create_dir_all_synced(parent)?;
    } else {
        fs::create_dir_all(parent)?;
    }
    let stem = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("blob");
    let pid = std::process::id();
    let mut attempt = 0_u32;
    loop {
        let seq = NEXT_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let temp_path = parent.join(format!(".{stem}.tmp.{pid}.{seq}"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temp_path)
        {
            Ok(mut file) => {
                let write_res = file.write_all(bytes).and_then(|()| {
                    if sync {
                        file.sync_all()
                    } else {
                        Ok(())
                    }
                });
                if let Err(err) = write_res {
                    let _ = fs::remove_file(&temp_path);
                    return Err(err);
                }
                drop(file);
                if let Err(err) = fs::rename(&temp_path, path) {
                    let _ = fs::remove_file(&temp_path);
                    return Err(err);
                }
                return if sync { sync_dir(parent) } else { Ok(()) };
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists && attempt < 32 => {
                attempt += 1;
            }
            Err(err) => return Err(err),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toolchain_id_v2_layout_and_persistability() {
        let eph = ToolchainId::ephemeral();
        assert_eq!(eph.exe_digest, EPHEMERAL_EXE_DIGEST);
        assert!(!eph.is_persistable());
        assert_eq!(eph.kore_lean_digest, None);
        assert_eq!(eph.digest(), ToolchainId::ephemeral().digest());

        let current = ToolchainId::current();
        assert_eq!(
            current.exe_digest,
            exe_fingerprint().unwrap_or(EPHEMERAL_EXE_DIGEST)
        );
        assert_eq!(current.is_persistable(), exe_fingerprint().is_some());

        let with_kl = eph.clone().with_kore_lean_digest("k");
        assert_eq!(with_kl.kore_lean_digest.as_deref(), Some("k"));
        assert_ne!(with_kl.digest(), eph.digest());
    }

    #[test]
    fn cas_cache_key_length_prefixes_domain() {
        let a = CasCacheKey::new(b"ab", 1, "c", &[]);
        let b = CasCacheKey::new(b"a", 1, "bc", &[]);
        assert_ne!(a.digest(), b.digest());
    }

    #[test]
    fn caches_default_to_non_persistent() {
        assert!(!MemoryCache::new().is_persistent());
        assert!(!NoopCache.is_persistent());
        let cache = MemoryCache::new();
        let key = CacheKey::from_parts("test", 1, ToolchainId::ephemeral(), &[b"input"]);
        let digest = cache
            .put_blob(ArtifactKind::OutcomeRecord, 1, &[], b"x")
            .expect("put_blob");
        cache
            .put_ref("test", &key, digest)
            .expect("memory cache accepts ephemeral identity");
    }

    #[test]
    fn artifact_kind_tags_roundtrip_and_match_blob_digest() {
        for kind in ArtifactKind::ALL {
            assert_eq!(ArtifactKind::from_domain_tag(kind.domain_tag()), Some(kind));
        }
        assert_eq!(ArtifactKind::from_domain_tag(0), None);
        assert_eq!(ArtifactKind::from_domain_tag(25), None);
        assert_eq!(ArtifactKind::from_domain_tag(255), None);
        for tag in 1..=24_u8 {
            let kind = ArtifactKind::from_domain_tag(tag).expect("dense tag");
            assert_eq!(kind.domain_tag(), tag);
            assert_eq!(ArtifactKind::ALL[usize::from(tag) - 1], kind);
        }
        let names: std::collections::BTreeSet<&str> =
            ArtifactKind::ALL.iter().map(|kind| kind.name()).collect();
        assert_eq!(names.len(), ArtifactKind::ALL.len());
        assert_eq!(ArtifactKind::ImportPin.domain_tag(), 17);
        assert_eq!(ArtifactKind::EdgeCert.domain_tag(), 18);
        assert_eq!(ArtifactKind::JudgeKey.domain_tag(), 19);
        assert_eq!(ArtifactKind::HookTape.domain_tag(), 20);
        assert_eq!(ArtifactKind::LratCert.domain_tag(), 21);
        assert_eq!(ArtifactKind::SignOffRecord.domain_tag(), 22);
        assert_eq!(ArtifactKind::RevocationRecord.domain_tag(), 23);
        assert_eq!(ArtifactKind::TransparencyCheckpoint.domain_tag(), 24);
        let d1 = compute_blob_digest(ArtifactKind::OutcomeRecord, b"payload");
        let d2 = compute_blob_digest(ArtifactKind::DepSet, b"payload");
        assert_ne!(d1, d2);
    }

    #[test]
    fn memory_cache_and_atomic_replace_roundtrip() {
        let cache = MemoryCache::new();
        let digest = cache
            .put_blob(ArtifactKind::OutcomeRecord, 1, &[], b"hello")
            .expect("put_blob");
        assert_eq!(
            digest,
            compute_blob_digest(ArtifactKind::OutcomeRecord, b"hello")
        );
        let blob = cache.get_blob(&digest).expect("get_blob").expect("present");
        assert_eq!(blob.payload, b"hello");

        let dir = std::env::temp_dir().join(format!("kayo-cas-core-test-{}", std::process::id()));
        let target = dir.join("entry.bin");
        atomic_replace(&dir.join("a/b/c.bin"), b"nested").expect("nested parents");
        atomic_replace(&target, b"v1").expect("write v1");
        atomic_replace(&target, b"v2").expect("replace v2");
        assert_eq!(std::fs::read(&target).expect("read"), b"v2");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

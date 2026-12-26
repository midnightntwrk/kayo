//! Unified pure-Rust binary on-disk content-addressed store (CAS) with cross-process file
//! locking, `BLAKE3` integrity verification, named ref tables, concurrent leases, verify →
//! quarantine → miss recovery, and locked fail-closed mark-and-sweep garbage collection.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::fs::{Durability, ReplaceSpec, TempPlacement, decode_bounded};
use crate::{
    ArtifactCache, ArtifactKind, CAS_BLOB_SCHEMA_VERSION, CAS_REF_SCHEMA_VERSION, CacheBlob,
    CacheError, CacheKey, CacheLeaseGuard, ContentDigest, compute_blob_digest_with_refs,
};

static NEXT_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Machine-readable schema identifier for [`GcReport`].
pub const GC_REPORT_SCHEMA: &str = "kayo-cas-gc";

/// Machine-readable schema version for [`GcReport`].
pub const GC_REPORT_SCHEMA_VERSION: u32 = 1;

/// Name of the ref table holding run-artifact pointers (`run-artifacts/`).
pub const RUN_ARTIFACTS_NAMESPACE: &str = "run-artifacts";

/// Name of the ref table holding toolchain-scoped cache entries (`refs/toolchains/`).
pub const TOOLCHAINS_NAMESPACE: &str = "toolchains";

const LOCK_FILE_NAME: &str = "cas.lock";
const BLOBS_DIR_NAME: &str = "blobs";
const REFS_DIR_NAME: &str = "refs";
const GC_ROOTS_DIR_NAME: &str = "gcroots";
const LEASES_DIR_NAME: &str = "leases";
const CORRUPT_DIR_NAME: &str = "corrupt";
const TMP_DIR_NAME: &str = "tmp";
const QUARANTINE_EXTENSION: &str = "quarantined";
const STALE_CORRUPT_LEASE_SECS: u64 = 24 * 60 * 60;
const ORPHAN_TEMP_AGE_SECS: u64 = 60 * 60;
const ZSTD_COMPRESSION_LEVEL: i32 = 1;

/// Upper bound on the decoded size of one stored blob envelope (1 GiB).
pub const MAX_DECODED_BLOB_BYTES: usize = 1 << 30;

/// Hard cap on the number of unique blobs traversed by [`CasStore::pin_blob_graph`].
pub const MAX_PIN_GRAPH_BLOBS: usize = 1_048_576;

/// Errors returned by [`CasStore`].
#[derive(Debug, Error)]
pub enum StoreError {
    /// Underlying filesystem or lock error.
    #[error("CAS I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// Checksum, schema, name, or structural integrity failure.
    #[error("CAS integrity error: {0}")]
    Integrity(String),
    /// Serialization or deserialization failure.
    #[error("CAS serialization error: {0}")]
    Serialization(String),
    /// Fail-closed garbage collection abort due to an unreadable or malformed active-key source
    /// or an empty root set.
    #[error("CAS garbage collection aborted (fail-closed): {0}")]
    GcAborted(String),
    /// A persistent ref write was refused because its toolchain identity is not persistable.
    #[error("refusing persistent ref in `{namespace}` under ephemeral toolchain `{exe_digest}`")]
    EphemeralToolchain {
        /// Ref namespace of the refused write.
        namespace: String,
        /// Offending executable identity.
        exe_digest: String,
    },
}

impl From<StoreError> for CacheError {
    fn from(err: StoreError) -> Self {
        match err {
            StoreError::Integrity(msg) => Self::Integrity(msg),
            StoreError::Serialization(msg) => Self::Serialization(msg),
            StoreError::EphemeralToolchain {
                namespace,
                exe_digest,
            } => Self::EphemeralToolchain {
                namespace,
                exe_digest,
            },
            other @ (StoreError::Io(_) | StoreError::GcAborted(_)) => Self::Io(other.to_string()),
        }
    }
}

/// Parses a 64-character hexadecimal string into a [`ContentDigest`].
///
/// # Errors
/// Returns [`StoreError::Integrity`] if `hex` is not exactly 64 hexadecimal characters.
pub fn parse_digest_hex(hex: &str) -> Result<ContentDigest, StoreError> {
    let raw = hex.as_bytes();
    if raw.len() != 64 {
        return Err(StoreError::Integrity(format!(
            "invalid digest length {} (expected 64 hex characters)",
            raw.len()
        )));
    }
    let mut bytes = [0_u8; 32];
    for (idx, pair) in raw.as_chunks::<2>().0.iter().enumerate() {
        let hi = decode_hex_nibble(pair[0])?;
        let lo = decode_hex_nibble(pair[1])?;
        bytes[idx] = (hi << 4) | lo;
    }
    Ok(ContentDigest::from_bytes(bytes))
}

fn decode_hex_nibble(byte: u8) -> Result<u8, StoreError> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        b'A'..=b'F' => Ok(byte - b'A' + 10),
        _ => Err(StoreError::Integrity(format!(
            "invalid hex character byte 0x{byte:02x} in digest"
        ))),
    }
}

#[derive(Debug)]
struct FileLockGuard {
    file: File,
}

impl FileLockGuard {
    fn open_lock_file(path: &Path) -> Result<File, StoreError> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)?;
        Ok(file)
    }

    fn lock_shared(path: &Path) -> Result<Self, StoreError> {
        let file = Self::open_lock_file(path)?;
        file.lock_shared()?;
        Ok(Self { file })
    }

    fn lock_exclusive(path: &Path) -> Result<Self, StoreError> {
        let file = Self::open_lock_file(path)?;
        file.lock()?;
        Ok(Self { file })
    }
}

impl Drop for FileLockGuard {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct BlobEnvelope {
    kind: ArtifactKind,
    schema: u16,
    refs: Vec<ContentDigest>,
    payload: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct SignedRecordEnvelope {
    checksum: ContentDigest,
    payload_bytes: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct RefPayload {
    schema_version: u16,
    namespace: String,
    key: ContentDigest,
    target: ContentDigest,
    updated_unix_secs: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct GcRootPayload {
    schema_version: u16,
    name: String,
    target: ContentDigest,
    updated_unix_secs: u64,
}

/// Verified persistent GC root pin entry stored under `gcroots/<name>.root`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GcRootEntry {
    /// Safe identifier of the GC root pin.
    pub name: String,
    /// Root blob digest protected from garbage collection.
    pub target: ContentDigest,
    /// Unix timestamp in seconds when this GC root pin was last written.
    pub updated_unix_secs: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct LeaseRecord {
    pid: u32,
    created_unix_secs: u64,
    owner: String,
}

/// RAII lease protecting concurrently written CAS blobs from garbage collection.
///
/// While this guard is alive, GC retains any blob whose modification timestamp is at or
/// after the oldest live lease creation timestamp.
#[must_use = "dropping a CasLease immediately releases GC protection"]
#[derive(Debug)]
pub struct CasLease {
    path: PathBuf,
}

impl CasLease {
    /// Returns the filesystem path of this lease marker file.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for CasLease {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// Source of active roots that must be retained during garbage collection.
///
/// Garbage collection is strictly fail-closed: if any source cannot be read or parsed,
/// GC aborts immediately without deleting a single entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActiveKeySource {
    /// Explicit set of active content digests.
    Digests(BTreeSet<ContentDigest>),
    /// Keys in the [`RUN_ARTIFACTS_NAMESPACE`] ref table whose targets must be kept.
    RunArtifactKeys(BTreeSet<ContentDigest>),
    /// Path to a JSON file containing an array of hex-encoded 64-character `BLAKE3` digests.
    DigestListFile(PathBuf),
}

/// Configuration controlling [`CasStore::gc_with_config`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "explicit orthogonal GC safety switches"
)]
pub struct GcOptions {
    /// Report reclaimable entries without deleting any files.
    pub dry_run: bool,
    /// Permit sweeping when the combined root set is empty (defaults to `false`, fail-closed).
    pub allow_empty_roots: bool,
    /// Automatically include all live named ref tables under `refs/` as GC roots.
    pub include_ref_tables: bool,
    /// Automatically include all registered pins under `gcroots/` as GC roots.
    pub include_gc_roots: bool,
    /// Protect blobs written at or after the oldest live process lease under `leases/`.
    pub respect_leases: bool,
}

impl Default for GcOptions {
    fn default() -> Self {
        Self {
            dry_run: false,
            allow_empty_roots: false,
            include_ref_tables: true,
            include_gc_roots: true,
            respect_leases: true,
        }
    }
}

/// Report returned by [`CasStore::gc`], [`CasStore::gc_with_options`], and
/// [`CasStore::gc_with_config`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GcReport {
    /// Machine-readable schema identifier.
    pub schema: String,
    /// Machine-readable schema version.
    pub schema_version: u32,
    /// Whether GC ran in dry-run mode without deleting files.
    pub dry_run: bool,
    /// Total stored blobs before GC.
    pub total_before: u64,
    /// Total stored blobs retained after GC.
    pub kept_entries: u64,
    /// Total unreachable blobs swept (or eligible in dry-run mode).
    pub swept_entries: u64,
    /// Compressed bytes retained.
    pub kept_bytes: u64,
    /// Compressed bytes reclaimed (or reclaimable in dry-run mode).
    pub swept_bytes: u64,
    /// Total GC wall time in microseconds.
    pub elapsed_micros: u64,
    /// Corrupt blobs and refs moved to `corrupt/` while tracing (never counted as kept or swept).
    #[serde(default)]
    pub quarantined_entries: u64,
}

impl GcReport {
    /// Serializes this GC report to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns [`StoreError::Serialization`] if JSON serialization fails.
    pub fn summary_json(&self) -> Result<String, StoreError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| StoreError::Serialization(format!("gc report JSON: {err}")))
    }
}

/// Selection of named refs removed by [`CasStore::prune_refs`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefPrunePolicy {
    /// Remove refs last written more than this many seconds ago.
    pub max_age_secs: Option<u64>,
    /// Remove refs under `refs/toolchains/` last written before the running executable was
    /// modified; non-toolchain namespaces (`v2-judge`, `v2-cert`, `campaign-latest`, etc.) are
    /// never pruned by this flag.
    pub non_current_toolchain: bool,
    /// Report what would be removed without deleting anything.
    pub dry_run: bool,
}

/// Report returned by [`CasStore::prune_refs`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefPruneReport {
    /// Refs inspected across every named ref table.
    pub inspected: u64,
    /// Refs removed (or removable in dry-run mode).
    pub pruned: u64,
    /// Corrupt refs moved to `corrupt/`.
    pub quarantined: u64,
    /// Whether no file was deleted.
    pub dry_run: bool,
}

/// Report returned by [`CasStore::verify`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyReport {
    /// Blobs whose `BLAKE3` digest verified.
    pub blobs_ok: u64,
    /// Blobs that failed verification.
    pub blobs_corrupt: u64,
    /// Named and run-artifact refs that verified.
    pub refs_ok: u64,
    /// Refs that failed verification.
    pub refs_corrupt: u64,
    /// Refs pointing at a missing blob.
    pub refs_dangling: u64,
    /// Entries moved to `corrupt/` by this run.
    pub quarantined: u64,
    /// Path and reason of each corrupt entry (capped at 64).
    pub failures: Vec<String>,
}

/// Report returned by [`CasStore::stats`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CasStats {
    /// Stored blobs.
    pub blobs: u64,
    /// Compressed bytes of stored blobs.
    pub blob_bytes: u64,
    /// Ref count per named ref table.
    pub refs_by_namespace: BTreeMap<String, u64>,
    /// Run-artifact refs.
    pub run_artifact_refs: u64,
    /// Registered GC root pins.
    pub gc_roots: u64,
    /// Lease marker files.
    pub leases: u64,
    /// Entries quarantined under `corrupt/`.
    pub quarantined: u64,
    /// Bytes held by quarantined entries.
    pub quarantined_bytes: u64,
}

/// Unified binary content-addressed store backed by self-verifying sharded
/// `blobs/<2-hex>/<64-hex>.zst` payloads, locked named ref tables (`refs/`), the run-artifact
/// ref table (`run-artifacts/`), GC root pins (`gcroots/`), and concurrent writer leases
/// (`leases/`).
#[derive(Clone, Debug)]
pub struct CasStore {
    root: PathBuf,
}

impl CasStore {
    /// Opens or initializes a [`CasStore`] rooted at `root`.
    ///
    /// # Errors
    /// Returns an error if the store directory hierarchy cannot be created.
    pub fn open(root: impl Into<PathBuf>) -> Result<Self, StoreError> {
        let root = root.into();
        fs::create_dir_all(root.join(BLOBS_DIR_NAME))?;
        Ok(Self { root })
    }

    /// Returns the filesystem root directory of this store.
    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Returns the path of the cross-process lock file (`cas.lock`).
    #[must_use]
    pub fn lock_path(&self) -> PathBuf {
        self.root.join(LOCK_FILE_NAME)
    }

    /// Returns the directory holding in-flight temporary files (`tmp/`); garbage collection
    /// sweeps entries older than one hour.
    #[must_use]
    pub fn tmp_dir(&self) -> PathBuf {
        self.root.join(TMP_DIR_NAME)
    }

    fn write_file(
        &self,
        dest: &Path,
        bytes: &[u8],
        durability: Durability,
    ) -> Result<(), StoreError> {
        let tmp = self.tmp_dir();
        let spec = ReplaceSpec::new(dest)
            .with_durability(durability)
            .with_temp(TempPlacement::Dir(&tmp));
        crate::fs::atomic_replace(spec, bytes)
            .map(drop)
            .map_err(StoreError::Io)
    }

    /// Removes regular files under `tmp/` older than [`ORPHAN_TEMP_AGE_SECS`]. Called under the
    /// exclusive lock, where no store writer is active.
    fn sweep_orphan_temps_unlocked(&self) -> Result<u64, StoreError> {
        let entries = match fs::read_dir(self.tmp_dir()) {
            Ok(rd) => rd,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(0),
            Err(err) => return Err(StoreError::Io(err)),
        };
        let now = unix_now_secs();
        let mut removed = 0_u64;
        for entry in entries {
            let entry = entry?;
            let meta = entry.metadata()?;
            if !meta.file_type().is_file() {
                continue;
            }
            let mtime = meta
                .modified()
                .ok()
                .and_then(|ts| ts.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |dur| dur.as_secs());
            if now.saturating_sub(mtime) >= ORPHAN_TEMP_AGE_SECS
                && remove_file_if_present(&entry.path())?
            {
                removed += 1;
            }
        }
        Ok(removed)
    }

    /// Returns the sharded filesystem path (`blobs/<2-hex>/<64-hex>.zst`) for `digest`.
    #[must_use]
    pub fn blob_path(&self, digest: &ContentDigest) -> PathBuf {
        let hex = digest.to_string();
        let shard = &hex[..2];
        self.root
            .join(BLOBS_DIR_NAME)
            .join(shard)
            .join(format!("{hex}.zst"))
    }

    /// Returns the sharded filesystem path (`refs/<namespace>/<2-hex>/<64-hex>.ref`) for a ref.
    ///
    /// # Errors
    /// Returns [`StoreError::Integrity`] if `namespace` is not a valid safe identifier.
    pub fn ref_path(&self, namespace: &str, key: &ContentDigest) -> Result<PathBuf, StoreError> {
        validate_safe_name("ref namespace", namespace)?;
        let hex = key.to_string();
        let shard = &hex[..2];
        Ok(self
            .root
            .join(REFS_DIR_NAME)
            .join(namespace)
            .join(shard)
            .join(format!("{hex}.ref")))
    }

    fn run_artifact_ref_path(&self, key: &ContentDigest) -> PathBuf {
        let hex = key.to_string();
        let shard = &hex[..2];
        self.root
            .join(RUN_ARTIFACTS_NAMESPACE)
            .join(shard)
            .join(format!("{hex}.ref"))
    }

    fn gc_root_path(&self, name: &str) -> Result<PathBuf, StoreError> {
        validate_safe_name("gc root name", name)?;
        Ok(self
            .root
            .join(GC_ROOTS_DIR_NAME)
            .join(format!("{name}.root")))
    }

    /// Acquires an RAII [`CasLease`] protecting concurrently written blobs from GC.
    ///
    /// # Errors
    /// Returns an error if the lease marker file cannot be persisted.
    pub fn acquire_lease(&self, owner: &str) -> Result<CasLease, StoreError> {
        let pid = std::process::id();
        let seq = NEXT_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let created_unix_secs = unix_now_secs();
        let path = self
            .root
            .join(LEASES_DIR_NAME)
            .join(format!("{created_unix_secs}-{pid}-{seq}.lease"));
        let record = LeaseRecord {
            pid,
            created_unix_secs,
            owner: owner.to_owned(),
        };
        let bytes = encode_signed_record(&record)?;
        self.with_shared_lock(|| self.write_file(&path, &bytes, Durability::Durable))?;
        Ok(CasLease { path })
    }

    /// Atomically stores a raw blob of `kind` with default schema and no outgoing references.
    ///
    /// Runs in O(1) without reading or rewriting any global index.
    ///
    /// # Errors
    /// Returns an error if locking, compression, or disk persistence fails.
    pub fn put_blob(
        &self,
        kind: ArtifactKind,
        payload: &[u8],
    ) -> Result<ContentDigest, StoreError> {
        self.put_blob_with_refs(kind, CAS_BLOB_SCHEMA_VERSION, &[], payload)
    }

    /// Atomically stores a raw blob with explicit `schema` version and outgoing `refs`
    /// traced transitively by garbage collection.
    ///
    /// # Errors
    /// Returns an error if locking, compression, or disk persistence fails.
    pub fn put_blob_with_refs(
        &self,
        kind: ArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, StoreError> {
        self.with_shared_lock(|| {
            self.write_blob_unlocked(kind, schema, refs, payload, Durability::Cached)
        })
    }

    /// Atomically stores a raw blob with explicit `schema` version and outgoing `refs`,
    /// explicitly fsyncing the blob file and its parent shard directory even when an intact copy
    /// is already present on disk.
    ///
    /// # Errors
    /// Returns an error if locking, compression, or durable disk persistence fails.
    pub fn put_blob_durable_with_refs(
        &self,
        kind: ArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, StoreError> {
        self.with_shared_lock(|| {
            self.write_blob_unlocked(kind, schema, refs, payload, Durability::Durable)
        })
    }

    /// Atomically stores a batch of `(kind, payload)` blobs under a single shared lock,
    /// returning their digests in input order.
    ///
    /// # Errors
    /// Returns an error if locking, compression, or disk persistence fails.
    pub fn put_blobs_batch(
        &self,
        items: &[(ArtifactKind, Vec<u8>)],
    ) -> Result<Vec<ContentDigest>, StoreError> {
        self.with_shared_lock(|| {
            let chunks = kayo_par::map_chunks(items, 32, 4, |chunk| {
                chunk
                    .iter()
                    .map(|(kind, payload)| {
                        self.write_blob_unlocked(
                            *kind,
                            CAS_BLOB_SCHEMA_VERSION,
                            &[],
                            payload,
                            Durability::Cached,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()
            });
            let mut digests = Vec::with_capacity(items.len());
            for chunk in chunks {
                digests.extend(chunk?);
            }
            Ok(digests)
        })
    }

    /// Reads and verifies a full blob envelope directly from `blobs/<shard>/<digest>.zst`
    /// in O(1) without reading any global index.
    ///
    /// # Errors
    /// Returns an error on locking or I/O failure; a blob that fails verification is
    /// quarantined and reported as absent.
    pub fn get_blob_envelope(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<CacheBlob>, StoreError> {
        self.with_shared_lock(|| {
            let Some(envelope) = self.read_and_verify_blob_optional_unlocked(digest)? else {
                return Ok(None);
            };
            Ok(Some(CacheBlob {
                kind: envelope.kind,
                schema: envelope.schema,
                refs: envelope.refs,
                payload: envelope.payload,
            }))
        })
    }

    /// Reads and verifies a blob by `digest`, returning its [`ArtifactKind`] and raw payload.
    ///
    /// Runs in O(1) directly against the self-verifying blob file.
    ///
    /// # Errors
    /// Returns an error on locking or I/O failure; a blob that fails verification is
    /// quarantined and reported as absent.
    pub fn get_blob(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<(ArtifactKind, Vec<u8>)>, StoreError> {
        Ok(self
            .get_blob_envelope(digest)?
            .map(|blob| (blob.kind, blob.payload)))
    }

    /// Serializes `value` with `postcard`, compresses, and stores it under `kind`.
    ///
    /// # Errors
    /// Returns an error if serialization, compression, locking, or disk I/O fails.
    pub fn put_typed<T: Serialize>(
        &self,
        kind: ArtifactKind,
        value: &T,
    ) -> Result<ContentDigest, StoreError> {
        self.put_typed_with_refs(kind, CAS_BLOB_SCHEMA_VERSION, &[], value)
    }

    /// Serializes `value` with `postcard` and stores it with explicit `schema` and outgoing `refs`.
    ///
    /// # Errors
    /// Returns an error if serialization, compression, locking, or disk I/O fails.
    pub fn put_typed_with_refs<T: Serialize>(
        &self,
        kind: ArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        value: &T,
    ) -> Result<ContentDigest, StoreError> {
        let bytes = postcard::to_allocvec(value)
            .map_err(|err| StoreError::Serialization(format!("postcard encode: {err}")))?;
        self.put_blob_with_refs(kind, schema, refs, &bytes)
    }

    /// Fetches, verifies, and deserializes a typed artifact stored under `expected_kind`.
    ///
    /// # Errors
    /// Returns [`StoreError::Integrity`] on kind mismatch or decode failure.
    pub fn get_typed<T: DeserializeOwned>(
        &self,
        expected_kind: ArtifactKind,
        digest: &ContentDigest,
    ) -> Result<Option<T>, StoreError> {
        let Some(envelope) =
            self.with_shared_lock(|| self.read_and_verify_blob_optional_unlocked(digest))?
        else {
            return Ok(None);
        };
        decode_typed_envelope(expected_kind, digest, &envelope).map(Some)
    }

    /// Stores a verified pointer in named ref table `namespace` mapping `key -> target`.
    ///
    /// Named ref tables are locked against concurrent GC and treated as live roots by default.
    ///
    /// # Errors
    /// Returns an error if `namespace` is invalid, serialization fails, or disk I/O fails.
    pub fn put_ref(
        &self,
        namespace: &str,
        key: &ContentDigest,
        target: ContentDigest,
    ) -> Result<(), StoreError> {
        let path = self.ref_path(namespace, key)?;
        let record = RefPayload {
            schema_version: CAS_REF_SCHEMA_VERSION,
            namespace: namespace.to_owned(),
            key: *key,
            target,
            updated_unix_secs: unix_now_secs(),
        };
        let bytes = encode_signed_record(&record)?;
        self.with_shared_lock(|| self.write_file(&path, &bytes, Durability::Cached))
    }

    /// Stores a batch of `(key, target)` entries in named ref table `namespace` under one lock.
    ///
    /// # Errors
    /// Returns an error if `namespace` is invalid, serialization fails, or disk I/O fails.
    pub fn put_refs_batch(
        &self,
        namespace: &str,
        entries: &[(ContentDigest, ContentDigest)],
    ) -> Result<(), StoreError> {
        validate_safe_name("ref namespace", namespace)?;
        let now = unix_now_secs();
        self.with_shared_lock(|| {
            let chunks = kayo_par::map_chunks(entries, 32, 4, |chunk| {
                for &(key, target) in chunk {
                    let path = self.ref_path(namespace, &key)?;
                    let record = RefPayload {
                        schema_version: CAS_REF_SCHEMA_VERSION,
                        namespace: namespace.to_owned(),
                        key,
                        target,
                        updated_unix_secs: now,
                    };
                    let bytes = encode_signed_record(&record)?;
                    self.write_file(&path, &bytes, Durability::Cached)?;
                }
                Ok::<(), StoreError>(())
            });
            for chunk in chunks {
                chunk?;
            }
            Ok(())
        })
    }

    /// Reads and verifies a pointer from named ref table `namespace`.
    ///
    /// # Errors
    /// Returns an error if `namespace` is invalid or on locking or I/O failure; a corrupted or
    /// mismatched ref is quarantined and reported as absent.
    pub fn get_ref(
        &self,
        namespace: &str,
        key: &ContentDigest,
    ) -> Result<Option<ContentDigest>, StoreError> {
        let path = self.ref_path(namespace, key)?;
        self.with_shared_lock(|| {
            Ok(self
                .read_ref_unlocked(&path, namespace, Some(key))?
                .map(|record| record.target))
        })
    }

    /// Stores a ref keyed by a typed [`CacheKey`], refusing non-persistable toolchain identities.
    ///
    /// # Errors
    /// Returns [`StoreError::EphemeralToolchain`] when `key.toolchain` is not persistable, or any
    /// error of [`Self::put_ref`].
    pub fn put_cache_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
        target: ContentDigest,
    ) -> Result<(), StoreError> {
        if !key.toolchain.is_persistable() {
            return Err(StoreError::EphemeralToolchain {
                namespace: namespace.to_owned(),
                exe_digest: key.toolchain.exe_digest.clone(),
            });
        }
        self.put_ref(namespace, &key.digest(), target)
    }

    /// Looks up a ref keyed by a typed [`CacheKey`]; a non-persistable identity always misses,
    /// so refs written under legacy ephemeral identities are never served.
    ///
    /// # Errors
    /// Returns any error of [`Self::get_ref`].
    pub fn get_cache_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
    ) -> Result<Option<ContentDigest>, StoreError> {
        if !key.toolchain.is_persistable() {
            return Ok(None);
        }
        self.get_ref(namespace, &key.digest())
    }

    /// Reads and verifies a batch of refs from `namespace` under one shared lock, preserving
    /// input order.
    ///
    /// # Errors
    /// Returns an error if `namespace` is invalid or on locking or I/O failure.
    pub fn get_refs_batch(
        &self,
        namespace: &str,
        keys: &[ContentDigest],
    ) -> Result<Vec<Option<ContentDigest>>, StoreError> {
        validate_safe_name("ref namespace", namespace)?;
        self.with_shared_lock(|| {
            let chunks = kayo_par::map_chunks(keys, 32, 4, |chunk| {
                chunk
                    .iter()
                    .map(|key| {
                        let path = self.ref_path(namespace, key)?;
                        Ok(self
                            .read_ref_unlocked(&path, namespace, Some(key))?
                            .map(|record| record.target))
                    })
                    .collect::<Result<Vec<_>, StoreError>>()
            });
            let mut out = Vec::with_capacity(keys.len());
            for chunk in chunks {
                out.extend(chunk?);
            }
            Ok(out)
        })
    }

    /// Fetches, verifies, and deserializes a batch of typed artifacts under one shared lock,
    /// preserving input order.
    ///
    /// # Errors
    /// Returns [`StoreError::Integrity`] on kind mismatch or decode failure.
    pub fn get_typed_batch<T: DeserializeOwned + Send>(
        &self,
        expected_kind: ArtifactKind,
        digests: &[ContentDigest],
    ) -> Result<Vec<Option<T>>, StoreError> {
        self.with_shared_lock(|| {
            let chunks = kayo_par::map_chunks(digests, 32, 4, |chunk| {
                chunk
                    .iter()
                    .map(|digest| {
                        let Some(envelope) = self.read_and_verify_blob_optional_unlocked(digest)?
                        else {
                            return Ok(None);
                        };
                        decode_typed_envelope(expected_kind, digest, &envelope).map(Some)
                    })
                    .collect::<Result<Vec<_>, StoreError>>()
            });
            let mut out = Vec::with_capacity(digests.len());
            for chunk in chunks {
                out.extend(chunk?);
            }
            Ok(out)
        })
    }

    /// Deletes a ref entry from named ref table `namespace`, returning whether it existed.
    ///
    /// # Errors
    /// Returns an error if `namespace` is invalid or removal fails.
    pub fn delete_ref(&self, namespace: &str, key: &ContentDigest) -> Result<bool, StoreError> {
        let path = self.ref_path(namespace, key)?;
        self.with_shared_lock(|| remove_file_if_present(&path))
    }

    /// Lists all verified `(key -> target)` pointers in named ref table `namespace`.
    ///
    /// # Errors
    /// Returns an error if `namespace` is invalid or on locking or I/O failure; corrupted refs
    /// are quarantined and omitted.
    pub fn list_refs(
        &self,
        namespace: &str,
    ) -> Result<BTreeMap<ContentDigest, ContentDigest>, StoreError> {
        validate_safe_name("ref namespace", namespace)?;
        self.with_shared_lock(|| {
            let mut out = BTreeMap::new();
            let ns_dir = self.root.join(REFS_DIR_NAME).join(namespace);
            for path in collect_files_with_extension(&ns_dir, "ref")? {
                if let Some(record) = self.read_ref_unlocked(&path, namespace, None)? {
                    out.insert(record.key, record.target);
                }
            }
            Ok(out)
        })
    }

    /// Stores a run-artifact `payload` as an [`ArtifactKind::RunArtifact`] blob and points
    /// `ref_key` in the [`RUN_ARTIFACTS_NAMESPACE`] table at it, under one shared lock.
    ///
    /// # Errors
    /// Returns an error if serialization, compression, locking, or disk I/O fails.
    pub fn put_run_artifact(
        &self,
        ref_key: &ContentDigest,
        payload: &[u8],
    ) -> Result<ContentDigest, StoreError> {
        let path = self.run_artifact_ref_path(ref_key);
        self.with_shared_lock(|| {
            let digest = self.write_blob_unlocked(
                ArtifactKind::RunArtifact,
                CAS_BLOB_SCHEMA_VERSION,
                &[],
                payload,
                Durability::Cached,
            )?;
            let record = RefPayload {
                schema_version: CAS_REF_SCHEMA_VERSION,
                namespace: RUN_ARTIFACTS_NAMESPACE.to_owned(),
                key: *ref_key,
                target: digest,
                updated_unix_secs: unix_now_secs(),
            };
            let bytes = encode_signed_record(&record)?;
            self.write_file(&path, &bytes, Durability::Cached)?;
            Ok(digest)
        })
    }

    /// Resolves `ref_key` in the [`RUN_ARTIFACTS_NAMESPACE`] table and returns the verified
    /// [`ArtifactKind::RunArtifact`] payload it points at.
    ///
    /// A corrupt ref, a corrupt blob, or a pointer to a missing blob is quarantined and
    /// reported as absent.
    ///
    /// # Errors
    /// Returns [`StoreError::Integrity`] if the target blob is not a run artifact, or an error on
    /// locking or I/O failure.
    pub fn get_run_artifact(&self, ref_key: &ContentDigest) -> Result<Option<Vec<u8>>, StoreError> {
        let path = self.run_artifact_ref_path(ref_key);
        self.with_shared_lock(|| {
            let Some(record) =
                self.read_ref_unlocked(&path, RUN_ARTIFACTS_NAMESPACE, Some(ref_key))?
            else {
                return Ok(None);
            };
            let Some(envelope) = self.read_and_verify_blob_optional_unlocked(&record.target)?
            else {
                self.quarantine_unlocked(
                    &path,
                    &format!(
                        "dangling run artifact pointer {ref_key} -> {}",
                        record.target
                    ),
                )?;
                return Ok(None);
            };
            if envelope.kind != ArtifactKind::RunArtifact {
                return Err(StoreError::Integrity(format!(
                    "expected RunArtifact blob for {}, found {:?}",
                    record.target, envelope.kind
                )));
            }
            Ok(Some(envelope.payload))
        })
    }

    /// Registers a named persistent GC root pin under `gcroots/<name>.root`.
    ///
    /// # Errors
    /// Returns an error if `name` is invalid or persistence fails.
    pub fn register_gc_root(&self, name: &str, target: ContentDigest) -> Result<(), StoreError> {
        self.with_shared_lock(|| self.register_gc_root_unlocked(name, target))
    }

    fn register_gc_root_unlocked(
        &self,
        name: &str,
        target: ContentDigest,
    ) -> Result<(), StoreError> {
        let path = self.gc_root_path(name)?;
        let record = GcRootPayload {
            schema_version: CAS_REF_SCHEMA_VERSION,
            name: name.to_owned(),
            target,
            updated_unix_secs: unix_now_secs(),
        };
        let bytes = encode_signed_record(&record)?;
        self.write_file(&path, &bytes, Durability::Durable)
    }

    /// Removes a previously registered GC root pin, returning whether it existed.
    ///
    /// # Errors
    /// Returns an error if `name` is invalid or removal fails.
    pub fn unregister_gc_root(&self, name: &str) -> Result<bool, StoreError> {
        let path = self.gc_root_path(name)?;
        self.with_shared_lock(|| remove_file_if_present(&path))
    }

    /// Lists all verified persistent GC root pins under `gcroots/`, sorted by name.
    ///
    /// # Errors
    /// Returns an error on locking, I/O, or corrupt GC root record verification failure.
    pub fn list_gc_roots(&self) -> Result<Vec<GcRootEntry>, StoreError> {
        self.with_shared_lock(|| {
            let mut out = Vec::new();
            let roots_dir = self.root.join(GC_ROOTS_DIR_NAME);
            for path in collect_files_with_extension(&roots_dir, "root")? {
                let record: GcRootPayload = read_signed_record(&path, "gc root")?;
                if record.schema_version != CAS_REF_SCHEMA_VERSION {
                    return Err(StoreError::Integrity(format!(
                        "unsupported gc root schema version {} in `{}`",
                        record.schema_version,
                        path.display()
                    )));
                }
                if path.file_stem().and_then(std::ffi::OsStr::to_str) != Some(record.name.as_str())
                {
                    return Err(StoreError::Integrity(format!(
                        "gc root filename mismatch in `{}`: payload names `{}`",
                        path.display(),
                        record.name
                    )));
                }
                out.push(GcRootEntry {
                    name: record.name,
                    target: record.target,
                    updated_unix_secs: record.updated_unix_secs,
                });
            }
            out.sort_by(|a, b| a.name.cmp(&b.name));
            Ok(out)
        })
    }

    /// Verifies, durably fsyncs, and pins the entire transitive blob graph reachable from `root`
    /// under GC root `root_name`, returning the number of unique blobs in the pinned closure.
    ///
    /// Acquires a GC lease, performs a bounded BFS over transitive `refs` (capped at
    /// [`MAX_PIN_GRAPH_BLOBS`]), fails closed if any reachable blob is missing or corrupt before
    /// touching `gcroots/`, explicitly fsyncs every blob file and every unique parent shard
    /// directory in the closure, and only then durably writes the GC root record.
    ///
    /// # Errors
    /// Returns [`StoreError::Integrity`] if `root_name` is invalid, any reachable blob is missing
    /// or corrupt, or the closure exceeds [`MAX_PIN_GRAPH_BLOBS`], or an I/O/serialization error
    /// on persistence failure.
    pub fn pin_blob_graph(
        &self,
        root_name: &str,
        root: ContentDigest,
    ) -> Result<usize, StoreError> {
        self.pin_blob_graph_with_cap(root_name, root, MAX_PIN_GRAPH_BLOBS)
    }

    fn pin_blob_graph_with_cap(
        &self,
        root_name: &str,
        root: ContentDigest,
        max_nodes: usize,
    ) -> Result<usize, StoreError> {
        validate_safe_name("gc root name", root_name)?;
        let lease = self.acquire_lease("pin-blob-graph")?;
        let pinned = self.with_shared_lock(|| {
            if max_nodes == 0 {
                return Err(StoreError::Integrity(format!(
                    "cannot pin GC root `{root_name}`: blob graph exceeds limit of {max_nodes} blobs"
                )));
            }
            let mut visited = BTreeSet::new();
            let mut queue = VecDeque::new();
            visited.insert(root);
            queue.push_back(root);

            while let Some(digest) = queue.pop_front() {
                let envelope = self.read_blob_strict_unlocked(&digest)?.ok_or_else(|| {
                    StoreError::Integrity(format!(
                        "cannot pin GC root `{root_name}`: missing referenced blob {digest}"
                    ))
                })?;
                for child in envelope.refs {
                    if visited.insert(child) {
                        if visited.len() > max_nodes {
                            return Err(StoreError::Integrity(format!(
                                "cannot pin GC root `{root_name}`: blob graph exceeds limit of {max_nodes} blobs"
                            )));
                        }
                        queue.push_back(child);
                    }
                }
            }

            let mut shard_dirs = BTreeSet::new();
            for digest in &visited {
                let path = self.blob_path(digest);
                sync_blob_file(&path)?;
                if let Some(parent) = path.parent() {
                    shard_dirs.insert(parent.to_path_buf());
                }
            }
            for dir in &shard_dirs {
                sync_dir(dir)?;
            }
            sync_dir(&self.root.join(BLOBS_DIR_NAME))?;

            self.register_gc_root_unlocked(root_name, root)?;
            Ok(visited.len())
        });
        drop(lease);
        pinned
    }

    /// Returns the total number of stored blobs currently present under `blobs/`.
    ///
    /// # Errors
    /// Returns an error if locking or directory traversal fails.
    pub fn entry_count(&self) -> Result<usize, StoreError> {
        self.with_shared_lock(|| Ok(self.scan_blobs_unlocked(true, &mut 0)?.len()))
    }

    /// Returns the directory holding quarantined corrupt entries (`corrupt/`).
    #[must_use]
    pub fn quarantine_dir(&self) -> PathBuf {
        self.root.join(CORRUPT_DIR_NAME)
    }

    /// Verifies every blob and ref under an exclusive lock, optionally moving corrupt entries to
    /// `corrupt/` so later reads treat them as cache misses.
    ///
    /// # Errors
    /// Returns an error on locking or I/O failure; corruption is reported, never raised.
    pub fn verify(&self, quarantine: bool) -> Result<VerifyReport, StoreError> {
        self.with_exclusive_lock(|| {
            let mut report = VerifyReport::default();
            let record_failure = |report: &mut VerifyReport, path: &Path, detail: &str| {
                if report.failures.len() < 64 {
                    report.failures.push(format!("{}: {detail}", path.display()));
                }
            };
            let mut misnamed = 0_u64;
            for blob in self.scan_blobs_unlocked(!quarantine, &mut misnamed)? {
                let path = self.blob_path(&blob.digest);
                match self.read_blob_strict_unlocked(&blob.digest) {
                    Ok(Some(_)) => report.blobs_ok += 1,
                    Ok(None) => {}
                    Err(StoreError::Integrity(detail)) => {
                        report.blobs_corrupt += 1;
                        record_failure(&mut report, &path, &detail);
                        if quarantine && self.quarantine_unlocked(&path, &detail)? {
                            report.quarantined += 1;
                        }
                    }
                    Err(err) => return Err(err),
                }
            }
            report.blobs_corrupt += misnamed;
            report.quarantined += misnamed;

            let mut tables: Vec<(String, PathBuf)> = self
                .ref_namespaces_unlocked()?
                .into_iter()
                .map(|ns| {
                    let dir = self.root.join(REFS_DIR_NAME).join(&ns);
                    (ns, dir)
                })
                .collect();
            tables.push((
                RUN_ARTIFACTS_NAMESPACE.to_owned(),
                self.root.join(RUN_ARTIFACTS_NAMESPACE),
            ));
            for (namespace, dir) in tables {
                for path in collect_files_with_extension(&dir, "ref")? {
                    let checked = read_signed_record::<RefPayload>(&path, "ref entry").and_then(
                        |record| validate_ref_payload(&record, &namespace, None).map(|()| record),
                    );
                    match checked {
                        Ok(record) => {
                            report.refs_ok += 1;
                            if !self.blob_path(&record.target).exists() {
                                report.refs_dangling += 1;
                            }
                        }
                        Err(StoreError::Integrity(detail)) => {
                            report.refs_corrupt += 1;
                            record_failure(&mut report, &path, &detail);
                            if quarantine && self.quarantine_unlocked(&path, &detail)? {
                                report.quarantined += 1;
                            }
                        }
                        Err(err) => return Err(err),
                    }
                }
            }
            Ok(report)
        })
    }

    /// Counts stored blobs, refs, pins, leases, and quarantined entries without verifying them.
    ///
    /// # Errors
    /// Returns an error on locking or directory traversal failure.
    pub fn stats(&self) -> Result<CasStats, StoreError> {
        self.with_shared_lock(|| {
            let mut stats = CasStats::default();
            for blob in self.scan_blobs_unlocked(true, &mut 0)? {
                stats.blobs += 1;
                stats.blob_bytes = stats.blob_bytes.saturating_add(blob.compressed_size);
            }
            let count = |dir: PathBuf, ext: &str| -> Result<u64, StoreError> {
                Ok(u64::try_from(collect_files_with_extension(&dir, ext)?.len()).unwrap_or(u64::MAX))
            };
            for ns in self.ref_namespaces_unlocked()? {
                let n = count(self.root.join(REFS_DIR_NAME).join(&ns), "ref")?;
                stats.refs_by_namespace.insert(ns, n);
            }
            stats.run_artifact_refs = count(self.root.join(RUN_ARTIFACTS_NAMESPACE), "ref")?;
            stats.gc_roots = count(self.root.join(GC_ROOTS_DIR_NAME), "root")?;
            stats.leases = count(self.root.join(LEASES_DIR_NAME), "lease")?;
            for path in collect_files_with_extension(&self.quarantine_dir(), QUARANTINE_EXTENSION)?
            {
                stats.quarantined += 1;
                stats.quarantined_bytes = stats
                    .quarantined_bytes
                    .saturating_add(fs::metadata(&path).map_or(0, |m| m.len()));
            }
            Ok(stats)
        })
    }

    /// Removes named refs selected by `policy` (age and/or stale entries under `refs/toolchains/`).
    /// Blobs they pointed at become unreachable for the next GC.
    ///
    /// Judge-index namespaces (`v2-judge`, `v2-cert`) are owned by [`crate::v2::JudgeIndex`] under
    /// `v2-judge.lock` and are never modified here. `non_current_toolchain` only prunes
    /// `refs/toolchains/*`, preserving `campaign-latest` and all other non-toolchain refs.
    ///
    /// # Errors
    /// Returns an error on locking or I/O failure.
    pub fn prune_refs(&self, policy: RefPrunePolicy) -> Result<RefPruneReport, StoreError> {
        let now = unix_now_secs();
        let age_cutoff = policy.max_age_secs.map(|age| now.saturating_sub(age));
        let exe_cutoff = policy
            .non_current_toolchain
            .then(|| std::env::current_exe().ok().map(|exe| file_mtime_secs(&exe)))
            .flatten()
            .filter(|&secs| secs > 0);
        self.with_exclusive_lock(|| {
            let mut report = RefPruneReport {
                dry_run: policy.dry_run,
                ..RefPruneReport::default()
            };
            for ns in self.ref_namespaces_unlocked()? {
                if ns == crate::v2::JUDGE_INDEX_NAMESPACE || ns == crate::v2::CERT_INDEX_NAMESPACE {
                    continue;
                }
                let toolchain_ns = ns == TOOLCHAINS_NAMESPACE;
                if age_cutoff.is_none() && !toolchain_ns {
                    continue;
                }
                let dir = self.root.join(REFS_DIR_NAME).join(&ns);
                for path in collect_files_with_extension(&dir, "ref")? {
                    report.inspected += 1;
                    let record = match read_signed_record::<RefPayload>(&path, "ref entry") {
                        Ok(record) => record,
                        Err(StoreError::Integrity(detail)) => {
                            if !policy.dry_run && self.quarantine_unlocked(&path, &detail)? {
                                report.quarantined += 1;
                            }
                            continue;
                        }
                        Err(err) => return Err(err),
                    };
                    let stale = age_cutoff.is_some_and(|cut| record.updated_unix_secs < cut)
                        || (toolchain_ns
                            && exe_cutoff.is_some_and(|cut| record.updated_unix_secs < cut));
                    if !stale {
                        continue;
                    }
                    report.pruned += 1;
                    if !policy.dry_run {
                        remove_file_if_present(&path)?;
                    }
                }
            }
            Ok(report)
        })
    }

    fn ref_namespaces_unlocked(&self) -> Result<Vec<String>, StoreError> {
        let entries = match fs::read_dir(self.root.join(REFS_DIR_NAME)) {
            Ok(rd) => rd,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
            Err(err) => return Err(StoreError::Io(err)),
        };
        let mut out = Vec::new();
        for entry in entries {
            let entry = entry?;
            let file_name = entry.file_name();
            if entry.file_type()?.is_dir()
                && let Some(name) = file_name.to_str()
                && !name.starts_with('.')
            {
                out.push(name.to_owned());
            }
        }
        out.sort();
        Ok(out)
    }

    /// Executes locked, fail-closed mark-and-sweep garbage collection over `active_sources`
    /// with default [`GcOptions`].
    ///
    /// Refuses to sweep when the combined root set is empty.
    ///
    /// # Errors
    /// Returns [`StoreError::GcAborted`] if any active-key source fails to load or parse or if
    /// the combined root set is empty, or [`StoreError::Io`] on I/O failure.
    pub fn gc(&self, active_sources: &[ActiveKeySource]) -> Result<GcReport, StoreError> {
        self.gc_with_options(active_sources, false)
    }

    /// Executes locked, fail-closed mark-and-sweep garbage collection with optional `dry_run`
    /// and default safety options (`allow_empty_roots: false`, `include_ref_tables: true`,
    /// `include_gc_roots: true`, `respect_leases: true`).
    ///
    /// # Errors
    /// Returns [`StoreError::GcAborted`] if any active-key source fails to load or parse or if
    /// the combined root set is empty, or [`StoreError::Io`] on I/O failure.
    pub fn gc_with_options(
        &self,
        active_sources: &[ActiveKeySource],
        dry_run: bool,
    ) -> Result<GcReport, StoreError> {
        self.gc_with_config(
            active_sources,
            GcOptions {
                dry_run,
                ..GcOptions::default()
            },
        )
    }

    /// Executes locked, fail-closed mark-and-sweep garbage collection with full [`GcOptions`].
    ///
    /// Traces blob envelope refs transitively from all discovered roots, retains blobs
    /// protected by active leases, and refuses to sweep an empty root set unless
    /// `options.allow_empty_roots` is explicitly enabled. Corrupt blobs and refs met while
    /// tracing are quarantined instead of aborting the sweep.
    ///
    /// # Errors
    /// Returns [`StoreError::GcAborted`] if any active-key source fails to load or parse or if
    /// the combined root set is empty without `allow_empty_roots`, or [`StoreError::Io`] on I/O
    /// failure.
    pub fn gc_with_config(
        &self,
        active_sources: &[ActiveKeySource],
        options: GcOptions,
    ) -> Result<GcReport, StoreError> {
        let started = Instant::now();
        self.with_exclusive_lock(|| {
            let mut quarantined = 0_u64;
            let mut roots = self.collect_active_digests_unlocked(active_sources)?;
            if options.include_gc_roots {
                roots.extend(self.collect_gc_root_targets_unlocked()?);
            }
            if options.include_ref_tables {
                roots.extend(
                    self.collect_all_ref_targets_unlocked(options.dry_run, &mut quarantined)?,
                );
            }

            if roots.is_empty() && !options.allow_empty_roots {
                return Err(StoreError::GcAborted(
                    "refusing to run CAS GC with an empty root set; supply active roots or pass --all / allow_empty_roots".to_owned(),
                ));
            }

            let oldest_live_lease_secs = if options.respect_leases {
                self.scan_live_leases_unlocked(options.dry_run)?
            } else {
                None
            };
            if !options.dry_run {
                self.sweep_orphan_temps_unlocked()?;
            }

            let blobs = self.scan_blobs_unlocked(options.dry_run, &mut quarantined)?;
            let total_before = u64::try_from(blobs.len()).unwrap_or(u64::MAX);

            let mut seeds = roots;
            seeds.extend(
                blobs
                    .iter()
                    .filter(|blob| is_lease_protected(blob, oldest_live_lease_secs))
                    .map(|blob| blob.digest),
            );
            let (reachable, corrupt) =
                self.expand_transitive_refs_unlocked(&seeds, options.dry_run)?;
            quarantined = quarantined
                .saturating_add(u64::try_from(corrupt.len()).unwrap_or(u64::MAX));

            let mut swept_digests = Vec::new();
            let mut swept_bytes = 0_u64;
            let mut kept_entries = 0_u64;
            let mut kept_bytes = 0_u64;

            for blob in &blobs {
                if corrupt.contains(&blob.digest) {
                    continue;
                }
                if reachable.contains(&blob.digest) {
                    kept_entries += 1;
                    kept_bytes = kept_bytes.saturating_add(blob.compressed_size);
                } else {
                    swept_digests.push(blob.digest);
                    swept_bytes = swept_bytes.saturating_add(blob.compressed_size);
                }
            }

            let swept_entries = u64::try_from(swept_digests.len()).unwrap_or(u64::MAX);

            if !options.dry_run && !swept_digests.is_empty() {
                let swept_set: BTreeSet<ContentDigest> = swept_digests.iter().copied().collect();
                for digest in &swept_digests {
                    remove_file_if_present(&self.blob_path(digest))?;
                }
                self.prune_dangling_run_artifact_refs_unlocked(&swept_set)?;
            }

            let elapsed_micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
            Ok(GcReport {
                schema: GC_REPORT_SCHEMA.to_owned(),
                schema_version: GC_REPORT_SCHEMA_VERSION,
                dry_run: options.dry_run,
                total_before,
                kept_entries,
                swept_entries,
                kept_bytes,
                swept_bytes,
                elapsed_micros,
                quarantined_entries: quarantined,
            })
        })
    }

    fn with_shared_lock<T>(
        &self,
        f: impl FnOnce() -> Result<T, StoreError>,
    ) -> Result<T, StoreError> {
        let lock = FileLockGuard::lock_shared(&self.lock_path())?;
        let result = f();
        drop(lock);
        result
    }

    fn with_exclusive_lock<T>(
        &self,
        f: impl FnOnce() -> Result<T, StoreError>,
    ) -> Result<T, StoreError> {
        let lock = FileLockGuard::lock_exclusive(&self.lock_path())?;
        let result = f();
        drop(lock);
        result
    }

    fn write_blob_unlocked(
        &self,
        kind: ArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
        durability: Durability,
    ) -> Result<ContentDigest, StoreError> {
        let digest = compute_blob_digest_with_refs(kind, schema, refs, payload);
        let blob_path = self.blob_path(&digest);
        let intact = blob_path.exists()
            && matches!(
                self.read_and_verify_blob_optional_unlocked(&digest),
                Ok(Some(_))
            );
        if intact {
            if let Ok(file) = OpenOptions::new().write(true).open(&blob_path) {
                let _ = file.set_modified(SystemTime::now());
                if durability == Durability::Durable {
                    file.sync_all()?;
                    sync_parent_dir(&blob_path)?;
                    sync_dir(&self.root.join(BLOBS_DIR_NAME))?;
                }
            } else if durability == Durability::Durable {
                sync_blob_file(&blob_path)?;
                sync_parent_dir(&blob_path)?;
                sync_dir(&self.root.join(BLOBS_DIR_NAME))?;
            }
            return Ok(digest);
        }

        let envelope = BlobEnvelope {
            kind,
            schema,
            refs: refs.to_vec(),
            payload: payload.to_vec(),
        };
        let encoded = postcard::to_allocvec(&envelope)
            .map_err(|err| StoreError::Serialization(format!("blob postcard encode: {err}")))?;
        let compressed = zstd::encode_all(encoded.as_slice(), ZSTD_COMPRESSION_LEVEL)?;
        self.write_file(&blob_path, &compressed, durability)?;
        if durability == Durability::Durable {
            sync_dir(&self.root.join(BLOBS_DIR_NAME))?;
        }
        Ok(digest)
    }

    /// Verify → quarantine → miss: a blob that fails verification is moved to `corrupt/` and
    /// reported as absent so callers recompute and rewrite it instead of wedging.
    fn read_and_verify_blob_optional_unlocked(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<BlobEnvelope>, StoreError> {
        match self.read_blob_strict_unlocked(digest) {
            Err(StoreError::Integrity(detail)) => {
                self.quarantine_unlocked(&self.blob_path(digest), &detail)?;
                Ok(None)
            }
            other => other,
        }
    }

    /// Reads a ref record, quarantining it and reporting a miss when it fails verification or
    /// does not belong to `namespace`/`key`.
    fn read_ref_unlocked(
        &self,
        path: &Path,
        namespace: &str,
        key: Option<&ContentDigest>,
    ) -> Result<Option<RefPayload>, StoreError> {
        let checked = read_signed_record_optional::<RefPayload>(path, "ref entry").and_then(
            |record| match record {
                Some(record) => validate_ref_payload(&record, namespace, key).map(|()| Some(record)),
                None => Ok(None),
            },
        );
        match checked {
            Err(StoreError::Integrity(detail)) => {
                self.quarantine_unlocked(path, &detail)?;
                Ok(None)
            }
            other => other,
        }
    }

    /// Moves `path` under `corrupt/`, returning whether this call moved it.
    fn quarantine_unlocked(&self, path: &Path, reason: &str) -> Result<bool, StoreError> {
        let rel = path.strip_prefix(&self.root).unwrap_or(path);
        let flat = rel.to_string_lossy().replace(['/', '\\'], "__");
        let seq = NEXT_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = self.root.join(CORRUPT_DIR_NAME);
        fs::create_dir_all(&dir)?;
        let dest = dir.join(format!(
            "{}-{}-{seq}-{flat}.{QUARANTINE_EXTENSION}",
            unix_now_secs(),
            std::process::id()
        ));
        match fs::rename(path, &dest) {
            Ok(()) => {
                eprintln!(
                    "kayo cas: quarantined corrupt entry `{}` -> `{}`: {reason}",
                    path.display(),
                    dest.display()
                );
                Ok(true)
            }
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
            Err(err) => Err(StoreError::Io(err)),
        }
    }

    fn read_blob_strict_unlocked(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<BlobEnvelope>, StoreError> {
        let blob_path = self.blob_path(digest);
        let compressed = match fs::read(&blob_path) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(StoreError::Io(err)),
        };

        let decoded_bytes =
            decode_bounded(&compressed, MAX_DECODED_BLOB_BYTES).map_err(|err| {
                StoreError::Integrity(format!(
                    "zstd decompression failed for blob {digest}: {err}"
                ))
            })?;
        let envelope: BlobEnvelope = postcard::from_bytes(&decoded_bytes).map_err(|err| {
            StoreError::Integrity(format!("postcard decode failed for blob {digest}: {err}"))
        })?;
        let actual_digest = compute_blob_digest_with_refs(
            envelope.kind,
            envelope.schema,
            &envelope.refs,
            &envelope.payload,
        );
        if actual_digest != *digest {
            return Err(StoreError::Integrity(format!(
                "blob checksum mismatch: expected {digest}, computed {actual_digest}"
            )));
        }
        Ok(Some(envelope))
    }

    /// Returns the digests reachable from `roots` plus the reachable blobs that failed
    /// verification (quarantined unless `dry_run`); a corrupt blob contributes no children.
    fn expand_transitive_refs_unlocked(
        &self,
        roots: &BTreeSet<ContentDigest>,
        dry_run: bool,
    ) -> Result<(BTreeSet<ContentDigest>, BTreeSet<ContentDigest>), StoreError> {
        let mut reachable = roots.clone();
        let mut corrupt = BTreeSet::new();
        let mut worklist: Vec<ContentDigest> = roots.iter().copied().collect();
        while let Some(digest) = worklist.pop() {
            let envelope = match self.read_blob_strict_unlocked(&digest) {
                Ok(Some(envelope)) => envelope,
                Ok(None) => continue,
                Err(StoreError::Integrity(detail)) => {
                    if dry_run || self.quarantine_unlocked(&self.blob_path(&digest), &detail)? {
                        corrupt.insert(digest);
                    }
                    continue;
                }
                Err(err) => return Err(err),
            };
            for child in envelope.refs {
                if reachable.insert(child) {
                    worklist.push(child);
                }
            }
        }
        Ok((reachable, corrupt))
    }

    /// Lists blob files; a file whose name is not a digest is quarantined (skipped when
    /// `dry_run`).
    fn scan_blobs_unlocked(
        &self,
        dry_run: bool,
        quarantined: &mut u64,
    ) -> Result<Vec<DiskBlobEntry>, StoreError> {
        let blobs_dir = self.root.join(BLOBS_DIR_NAME);
        let paths = collect_files_with_extension(&blobs_dir, "zst")?;
        let mut out = Vec::with_capacity(paths.len());
        for path in paths {
            let Some(stem) = path.file_stem().and_then(std::ffi::OsStr::to_str) else {
                continue;
            };
            let digest = match parse_digest_hex(stem) {
                Ok(digest) => digest,
                Err(StoreError::Integrity(detail)) => {
                    if !dry_run && self.quarantine_unlocked(&path, &detail)? {
                        *quarantined += 1;
                    }
                    continue;
                }
                Err(err) => return Err(err),
            };
            let meta = fs::metadata(&path)?;
            let mtime_unix_secs = meta
                .modified()
                .ok()
                .and_then(|ts| ts.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |dur| dur.as_secs());
            out.push(DiskBlobEntry {
                digest,
                compressed_size: meta.len(),
                mtime_unix_secs,
            });
        }
        Ok(out)
    }

    fn collect_gc_root_targets_unlocked(&self) -> Result<BTreeSet<ContentDigest>, StoreError> {
        let mut out = BTreeSet::new();
        let roots_dir = self.root.join(GC_ROOTS_DIR_NAME);
        for path in collect_files_with_extension(&roots_dir, "root")? {
            let record: GcRootPayload = read_signed_record(&path, "gc root")?;
            if record.schema_version != CAS_REF_SCHEMA_VERSION {
                return Err(StoreError::Integrity(format!(
                    "unsupported gc root schema version {} in `{}`",
                    record.schema_version,
                    path.display()
                )));
            }
            out.insert(record.target);
        }
        Ok(out)
    }

    /// Targets of every named ref. A corrupt ref is quarantined (dry runs only skip it), so its
    /// former target is no longer a root; the entry it described is a cache miss either way.
    fn collect_all_ref_targets_unlocked(
        &self,
        dry_run: bool,
        quarantined: &mut u64,
    ) -> Result<BTreeSet<ContentDigest>, StoreError> {
        let mut out = BTreeSet::new();
        let refs_dir = self.root.join(REFS_DIR_NAME);
        for path in collect_files_with_extension(&refs_dir, "ref")? {
            match read_signed_record::<RefPayload>(&path, "ref entry") {
                Ok(record) if record.schema_version == CAS_REF_SCHEMA_VERSION => {
                    out.insert(record.target);
                }
                Ok(record) => {
                    let detail = format!("unsupported ref schema version {}", record.schema_version);
                    if !dry_run && self.quarantine_unlocked(&path, &detail)? {
                        *quarantined += 1;
                    }
                }
                Err(StoreError::Integrity(detail)) => {
                    if !dry_run && self.quarantine_unlocked(&path, &detail)? {
                        *quarantined += 1;
                    }
                }
                Err(err) => return Err(err),
            }
        }
        Ok(out)
    }

    /// Oldest live lease timestamp. A corrupt lease marker is treated as live from its file
    /// modification time until it is a day old, then quarantined.
    fn scan_live_leases_unlocked(&self, dry_run: bool) -> Result<Option<u64>, StoreError> {
        let leases_dir = self.root.join(LEASES_DIR_NAME);
        let mut oldest: Option<u64> = None;
        let mut protect = |since: u64| {
            oldest = Some(oldest.map_or(since, |prev| prev.min(since)));
        };
        for path in collect_files_with_extension(&leases_dir, "lease")? {
            match read_signed_record::<LeaseRecord>(&path, "lease record") {
                Ok(record) if is_process_alive(record.pid) => protect(record.created_unix_secs),
                Ok(_) => {
                    if !dry_run {
                        let _ = fs::remove_file(&path);
                    }
                }
                Err(StoreError::Integrity(detail)) => {
                    let mtime = file_mtime_secs(&path);
                    if unix_now_secs().saturating_sub(mtime) < STALE_CORRUPT_LEASE_SECS {
                        protect(mtime);
                    } else if !dry_run {
                        self.quarantine_unlocked(&path, &detail)?;
                    }
                }
                Err(err) => return Err(err),
            }
        }
        Ok(oldest)
    }

    fn prune_dangling_run_artifact_refs_unlocked(
        &self,
        swept: &BTreeSet<ContentDigest>,
    ) -> Result<(), StoreError> {
        let dir = self.root.join(RUN_ARTIFACTS_NAMESPACE);
        for path in collect_files_with_extension(&dir, "ref")? {
            let Some(record) = self.read_ref_unlocked(&path, RUN_ARTIFACTS_NAMESPACE, None)? else {
                continue;
            };
            if swept.contains(&record.target) {
                remove_file_if_present(&path)?;
            }
        }
        Ok(())
    }

    fn collect_active_digests_unlocked(
        &self,
        active_sources: &[ActiveKeySource],
    ) -> Result<BTreeSet<ContentDigest>, StoreError> {
        let mut active = BTreeSet::new();
        for source in active_sources {
            match source {
                ActiveKeySource::Digests(digests) => {
                    active.extend(digests.iter().copied());
                }
                ActiveKeySource::RunArtifactKeys(keys) => {
                    for ref_key in keys {
                        let path = self.run_artifact_ref_path(ref_key);
                        if let Some(record) =
                            self.read_ref_unlocked(&path, RUN_ARTIFACTS_NAMESPACE, Some(ref_key))?
                        {
                            active.insert(record.target);
                        }
                    }
                }
                ActiveKeySource::DigestListFile(path) => {
                    let raw = fs::read_to_string(path).map_err(|err| {
                        StoreError::GcAborted(format!(
                            "unreadable active digest list `{}`: {err}",
                            path.display()
                        ))
                    })?;
                    let list: Vec<String> = serde_json::from_str(&raw).map_err(|err| {
                        StoreError::GcAborted(format!(
                            "malformed active digest list `{}`: {err}",
                            path.display()
                        ))
                    })?;
                    for hex in &list {
                        let digest = parse_digest_hex(hex).map_err(|err| {
                            StoreError::GcAborted(format!(
                                "invalid digest in `{}`: {err}",
                                path.display()
                            ))
                        })?;
                        active.insert(digest);
                    }
                }
            }
        }
        Ok(active)
    }
}

impl ArtifactCache for CasStore {
    fn put_blob(
        &self,
        kind: ArtifactKind,
        schema: u16,
        refs: &[ContentDigest],
        payload: &[u8],
    ) -> Result<ContentDigest, CacheError> {
        Ok(self.put_blob_with_refs(kind, schema, refs, payload)?)
    }

    fn get_blob(&self, digest: &ContentDigest) -> Result<Option<CacheBlob>, CacheError> {
        Ok(self.get_blob_envelope(digest)?)
    }

    fn put_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
        target: ContentDigest,
    ) -> Result<(), CacheError> {
        Ok(self.put_cache_ref(namespace, key, target)?)
    }

    fn get_ref(
        &self,
        namespace: &str,
        key: &CacheKey,
    ) -> Result<Option<ContentDigest>, CacheError> {
        Ok(self.get_cache_ref(namespace, key)?)
    }

    fn acquire_lease(&self, owner: &str) -> Result<CacheLeaseGuard, CacheError> {
        Ok(CacheLeaseGuard::wrap(Self::acquire_lease(self, owner)?))
    }

    fn is_persistent(&self) -> bool {
        true
    }
}

#[derive(Clone, Copy, Debug)]
struct DiskBlobEntry {
    digest: ContentDigest,
    compressed_size: u64,
    mtime_unix_secs: u64,
}

fn is_lease_protected(blob: &DiskBlobEntry, oldest_live_lease_secs: Option<u64>) -> bool {
    oldest_live_lease_secs
        .is_some_and(|lease_ts| blob.mtime_unix_secs >= lease_ts.saturating_sub(1))
}

fn decode_typed_envelope<T: DeserializeOwned>(
    expected_kind: ArtifactKind,
    digest: &ContentDigest,
    envelope: &BlobEnvelope,
) -> Result<T, StoreError> {
    if envelope.kind != expected_kind {
        return Err(StoreError::Integrity(format!(
            "artifact kind mismatch for {digest}: expected {expected_kind:?}, found {:?}",
            envelope.kind
        )));
    }
    postcard::from_bytes(&envelope.payload).map_err(|err| {
        StoreError::Integrity(format!("corrupt typed payload for {digest}: {err}"))
    })
}

fn sync_blob_file(path: &Path) -> Result<(), StoreError> {
    let file = match OpenOptions::new().write(true).open(path) {
        Ok(file) => file,
        Err(_) => File::open(path)?,
    };
    file.sync_all()?;
    Ok(())
}

fn sync_dir(dir: &Path) -> Result<(), StoreError> {
    #[cfg(unix)]
    {
        File::open(dir)?.sync_all()?;
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
    }
    Ok(())
}

fn sync_parent_dir(path: &Path) -> Result<(), StoreError> {
    if let Some(parent) = path.parent() {
        sync_dir(parent)?;
    }
    Ok(())
}

fn remove_file_if_present(path: &Path) -> Result<bool, StoreError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(true),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
        Err(err) => Err(StoreError::Io(err)),
    }
}

fn validate_safe_name(label: &str, name: &str) -> Result<(), StoreError> {
    if name.is_empty()
        || name.len() > 64
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(StoreError::Integrity(format!(
            "invalid {label} `{name}`: expected 1..=64 ASCII [A-Za-z0-9_-] characters"
        )));
    }
    Ok(())
}

fn validate_ref_payload(
    record: &RefPayload,
    expected_namespace: &str,
    expected_key: Option<&ContentDigest>,
) -> Result<(), StoreError> {
    if record.schema_version != CAS_REF_SCHEMA_VERSION {
        return Err(StoreError::Integrity(format!(
            "unsupported ref schema version {} (expected {CAS_REF_SCHEMA_VERSION})",
            record.schema_version
        )));
    }
    if record.namespace != expected_namespace {
        return Err(StoreError::Integrity(format!(
            "ref namespace mismatch: expected `{expected_namespace}`, found `{}`",
            record.namespace
        )));
    }
    if let Some(expected) = expected_key
        && record.key != *expected
    {
        return Err(StoreError::Integrity(format!(
            "ref key mismatch: expected {expected}, found {}",
            record.key
        )));
    }
    Ok(())
}

fn encode_signed_record<T: Serialize>(value: &T) -> Result<Vec<u8>, StoreError> {
    let payload_bytes = postcard::to_allocvec(value)
        .map_err(|err| StoreError::Serialization(format!("signed record payload encode: {err}")))?;
    let checksum = ContentDigest::from_bytes(*blake3::hash(&payload_bytes).as_bytes());
    let envelope = SignedRecordEnvelope {
        checksum,
        payload_bytes,
    };
    postcard::to_allocvec(&envelope)
        .map_err(|err| StoreError::Serialization(format!("signed record envelope encode: {err}")))
}

fn read_signed_record_optional<T: DeserializeOwned>(
    path: &Path,
    label: &str,
) -> Result<Option<T>, StoreError> {
    let raw = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(StoreError::Io(err)),
    };
    decode_signed_record(&raw, path, label).map(Some)
}

fn read_signed_record<T: DeserializeOwned>(path: &Path, label: &str) -> Result<T, StoreError> {
    let raw = fs::read(path)?;
    decode_signed_record(&raw, path, label)
}

fn decode_signed_record<T: DeserializeOwned>(
    raw: &[u8],
    path: &Path,
    label: &str,
) -> Result<T, StoreError> {
    let envelope: SignedRecordEnvelope = postcard::from_bytes(raw).map_err(|err| {
        StoreError::Integrity(format!("corrupt {label} envelope `{}`: {err}", path.display()))
    })?;
    let computed = ContentDigest::from_bytes(*blake3::hash(&envelope.payload_bytes).as_bytes());
    if computed != envelope.checksum {
        return Err(StoreError::Integrity(format!(
            "{label} checksum mismatch in `{}`: expected {}, computed {computed}",
            path.display(),
            envelope.checksum
        )));
    }
    postcard::from_bytes(&envelope.payload_bytes).map_err(|err| {
        StoreError::Integrity(format!("corrupt {label} payload `{}`: {err}", path.display()))
    })
}

fn collect_files_with_extension(root: &Path, extension: &str) -> Result<Vec<PathBuf>, StoreError> {
    let mut stack = vec![root.to_path_buf()];
    let mut out = Vec::new();
    while let Some(dir) = stack.pop() {
        let entries = match fs::read_dir(&dir) {
            Ok(rd) => rd,
            Err(err) if err.kind() == ErrorKind::NotFound => continue,
            Err(err) => return Err(StoreError::Io(err)),
        };
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let file_name = entry.file_name();
            if file_name
                .to_str()
                .is_some_and(|name| name.starts_with('.'))
            {
                continue;
            }
            let file_type = entry.file_type()?;
            if file_type.is_dir() {
                stack.push(path);
            } else if file_type.is_file()
                && path
                    .extension()
                    .and_then(std::ffi::OsStr::to_str)
                    .is_some_and(|ext| ext == extension)
            {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

#[cfg(target_os = "linux")]
fn is_process_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    let Ok(stat) = fs::read_to_string(format!("/proc/{pid}/stat")) else {
        return false;
    };
    let Some(after_comm) = stat.rsplit_once(')').map(|(_, rest)| rest.trim_start()) else {
        return false;
    };
    !matches!(after_comm.as_bytes().first(), Some(b'Z' | b'X' | b'x'))
}

#[cfg(not(target_os = "linux"))]
fn is_process_alive(pid: u32) -> bool {
    pid != 0
}

fn unix_now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |dur| dur.as_secs())
}

fn file_mtime_secs(path: &Path) -> u64 {
    fs::metadata(path)
        .ok()
        .and_then(|meta| meta.modified().ok())
        .and_then(|ts| ts.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |dur| dur.as_secs())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::fs;

    use tempfile::tempdir;

    use super::{ActiveKeySource, CasStore, GcOptions, RefPrunePolicy, StoreError};
    use crate::{
        ArtifactCache, ArtifactKind, CacheError, CacheKey, ToolchainId, compute_blob_digest,
    };

    fn quarantined(store: &CasStore) -> usize {
        fs::read_dir(store.quarantine_dir()).map_or(0, Iterator::count)
    }

    #[test]
    fn byte_flip_corruption_in_blob_or_ref_is_quarantined_as_a_miss() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        let digest = store
            .put_blob(ArtifactKind::CompiledBundleRef, b"bundle-manifest-payload")
            .expect("put blob");
        let blob_path = store.blob_path(&digest);

        let mut blob_bytes = fs::read(&blob_path).expect("read blob");
        assert!(!blob_bytes.is_empty());
        let mid = blob_bytes.len() / 2;
        blob_bytes[mid] ^= 0xff;
        fs::write(&blob_path, &blob_bytes).expect("corrupt blob");

        let verify = store.verify(false).expect("verify without quarantine");
        assert_eq!((verify.blobs_corrupt, verify.quarantined), (1, 0));
        assert!(blob_path.exists(), "read-only verify must not move entries");

        assert_eq!(store.get_blob(&digest).expect("corrupt blob is a miss"), None);
        assert!(!blob_path.exists());
        assert_eq!(quarantined(&store), 1);

        let key = compute_blob_digest(ArtifactKind::OutcomeRecord, b"ref-key");
        store
            .put_ref("flow-gate", &key, digest)
            .expect("put ref entry");
        let ref_path = store.ref_path("flow-gate", &key).expect("ref path");
        let mut ref_bytes = fs::read(&ref_path).expect("read ref");
        let last = ref_bytes.len() - 1;
        ref_bytes[last] ^= 0x01;
        fs::write(&ref_path, &ref_bytes).expect("corrupt ref");

        assert_eq!(store.get_ref("flow-gate", &key).expect("corrupt ref is a miss"), None);
        assert!(!ref_path.exists());
        assert_eq!(quarantined(&store), 2);

        let stats = store.stats().expect("stats");
        assert_eq!((stats.blobs, stats.quarantined), (0, 2));
    }

    #[test]
    fn gc_and_verify_quarantine_corruption_instead_of_aborting() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let live = store
            .put_blob(ArtifactKind::OutcomeRecord, b"live")
            .expect("put live");
        let bad = store
            .put_blob(ArtifactKind::OutcomeRecord, b"bad")
            .expect("put bad");
        let k_live = compute_blob_digest(ArtifactKind::OutcomeRecord, b"k-live");
        let k_bad = compute_blob_digest(ArtifactKind::OutcomeRecord, b"k-bad");
        store.put_ref("ns", &k_live, live).expect("ref live");
        store.put_ref("ns", &k_bad, bad).expect("ref bad");

        let ref_path = store.ref_path("ns", &k_bad).expect("ref path");
        fs::write(&ref_path, b"not a record").expect("corrupt ref");
        let blob_path = store.blob_path(&live);
        let mut bytes = fs::read(&blob_path).expect("read blob");
        let mid = bytes.len() / 2;
        bytes[mid] ^= 0xff;
        fs::write(&blob_path, &bytes).expect("corrupt live blob");

        let report = store.gc(&[]).expect("gc survives corrupt ref and blob");
        assert_eq!(report.quarantined_entries, 2, "{report:?}");
        assert_eq!(report.swept_entries, 1, "{report:?}");
        assert_eq!(report.kept_entries, 0, "{report:?}");

        let verify = store.verify(true).expect("verify");
        assert_eq!(verify.blobs_corrupt + verify.refs_corrupt, 0, "{verify:?}");
        assert_eq!(verify.refs_dangling, 1, "{verify:?}");

        let pruned = store
            .prune_refs(RefPrunePolicy {
                max_age_secs: Some(0),
                ..RefPrunePolicy::default()
            })
            .expect("prune");
        assert_eq!(pruned.inspected, 1);
        assert!(pruned.pruned <= 1);
    }

    #[test]
    fn prune_stale_toolchains_preserves_non_toolchain_refs() {
        use super::{RefPayload, TOOLCHAINS_NAMESPACE, encode_signed_record};
        use crate::CAS_REF_SCHEMA_VERSION;
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let blob = store
            .put_blob(ArtifactKind::OutcomeRecord, b"payload")
            .expect("put blob");

        let write_stale_ref = |namespace: &str, label: &[u8]| {
            let key = compute_blob_digest(ArtifactKind::OutcomeRecord, label);
            let path = store.ref_path(namespace, &key).expect("ref path");
            let payload = RefPayload {
                schema_version: CAS_REF_SCHEMA_VERSION,
                namespace: namespace.to_owned(),
                key,
                target: blob,
                updated_unix_secs: 1,
            };
            let bytes = encode_signed_record(&payload).expect("encode ref");
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).expect("mkdir ref shard");
            }
            fs::write(&path, bytes).expect("write stale ref");
            key
        };

        let tc_key = write_stale_ref(TOOLCHAINS_NAMESPACE, b"stale-tc");
        let judge_key = write_stale_ref(crate::v2::JUDGE_INDEX_NAMESPACE, b"v2-judge");
        let cert_key = write_stale_ref(crate::v2::CERT_INDEX_NAMESPACE, b"v2-cert");
        let campaign_key = write_stale_ref("campaign-latest", b"campaign-latest");
        let other_key = write_stale_ref("flow-gate", b"flow-gate");

        let report = store
            .prune_refs(RefPrunePolicy {
                max_age_secs: None,
                non_current_toolchain: true,
                dry_run: false,
            })
            .expect("prune stale toolchains");
        assert_eq!(report.inspected, 1, "{report:?}");
        assert_eq!(report.pruned, 1, "{report:?}");

        assert_eq!(
            store.get_ref(TOOLCHAINS_NAMESPACE, &tc_key).expect("tc"),
            None
        );
        assert_eq!(
            store
                .get_ref(crate::v2::JUDGE_INDEX_NAMESPACE, &judge_key)
                .expect("v2-judge"),
            Some(blob)
        );
        assert_eq!(
            store
                .get_ref(crate::v2::CERT_INDEX_NAMESPACE, &cert_key)
                .expect("v2-cert"),
            Some(blob)
        );
        assert_eq!(
            store
                .get_ref("campaign-latest", &campaign_key)
                .expect("campaign-latest"),
            Some(blob)
        );
        assert_eq!(
            store.get_ref("flow-gate", &other_key).expect("flow-gate"),
            Some(blob)
        );

        let age_report = store
            .prune_refs(RefPrunePolicy {
                max_age_secs: Some(0),
                non_current_toolchain: false,
                dry_run: false,
            })
            .expect("age prune");
        assert_eq!(age_report.pruned, 2, "{age_report:?}");
        assert_eq!(
            store
                .get_ref(crate::v2::JUDGE_INDEX_NAMESPACE, &judge_key)
                .expect("v2-judge survives age prune"),
            Some(blob)
        );
        assert_eq!(
            store
                .get_ref(crate::v2::CERT_INDEX_NAMESPACE, &cert_key)
                .expect("v2-cert survives age prune"),
            Some(blob)
        );
    }

    #[test]
    fn fail_closed_gc_aborts_on_unreadable_or_malformed_digest_list() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        let d1 = store
            .put_blob(ArtifactKind::ProjectionValue, b"keep-me-1")
            .expect("put d1");
        let d2 = store
            .put_blob(ArtifactKind::ProjectionValue, b"keep-me-2")
            .expect("put d2");

        let missing_path = dir.path().join("does-not-exist.json");
        let err = store
            .gc(&[
                ActiveKeySource::Digests(BTreeSet::from([d1])),
                ActiveKeySource::DigestListFile(missing_path),
            ])
            .expect_err("GC must fail closed when any source is missing");
        assert!(matches!(err, StoreError::GcAborted(_)));

        let malformed = dir.path().join("malformed.json");
        fs::write(&malformed, "[\"not-a-digest\"]").expect("write malformed list");
        let err = store
            .gc(&[ActiveKeySource::DigestListFile(malformed)])
            .expect_err("GC must fail closed on a malformed digest list");
        assert!(matches!(err, StoreError::GcAborted(_)));

        assert_eq!(store.entry_count().expect("entry count"), 2);
        assert!(store.get_blob(&d1).expect("read d1").is_some());
        assert!(store.get_blob(&d2).expect("read d2").is_some());
    }

    #[test]
    fn gc_refuses_empty_root_set_unless_explicitly_allowed() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        let d1 = store
            .put_blob(ArtifactKind::ProjectionValue, b"unpinned-blob")
            .expect("put blob");

        let err = store
            .gc(&[])
            .expect_err("GC must refuse empty root set by default");
        assert!(matches!(err, StoreError::GcAborted(_)));
        assert!(store.get_blob(&d1).expect("blob survives").is_some());

        let report = store
            .gc_with_config(
                &[],
                GcOptions {
                    allow_empty_roots: true,
                    ..GcOptions::default()
                },
            )
            .expect("GC with allow_empty_roots sweeps unpinned blobs");
        assert_eq!(report.swept_entries, 1);
        assert!(store.get_blob(&d1).expect("blob swept").is_none());
    }

    #[test]
    fn gc_traces_transitive_refs_named_ref_tables_and_leases() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        let leaf = store
            .put_blob(ArtifactKind::CaseCoverage, b"leaf-coverage")
            .expect("put leaf");
        let parent = store
            .put_blob_with_refs(ArtifactKind::OutcomeRecord, 1, &[leaf], b"parent-outcome")
            .expect("put parent");
        let orphan = store
            .put_blob(ArtifactKind::ProjectionValue, b"orphan-blob")
            .expect("put orphan");

        let ref_key = compute_blob_digest(ArtifactKind::OutcomeRecord, b"live-cache-key");
        store
            .put_ref("flow-gate", &ref_key, parent)
            .expect("put ref");

        let report = store
            .gc(&[])
            .expect("GC succeeds with non-empty named ref table");
        assert_eq!(report.kept_entries, 2);
        assert_eq!(report.swept_entries, 1);
        assert!(store.get_blob(&parent).expect("parent kept").is_some());
        assert!(
            store
                .get_blob(&leaf)
                .expect("transitive leaf kept")
                .is_some()
        );
        assert!(store.get_blob(&orphan).expect("orphan swept").is_none());

        let lease = store.acquire_lease("active-writer").expect("acquire lease");
        let leased_blob = store
            .put_blob(ArtifactKind::TransformResult, b"in-flight-write")
            .expect("put in-flight blob");
        let report_with_lease = store
            .gc(&[])
            .expect("GC preserves blobs newer than active lease");
        assert_eq!(report_with_lease.kept_entries, 3);
        assert_eq!(report_with_lease.swept_entries, 0);
        assert!(
            store
                .get_blob(&leased_blob)
                .expect("leased blob survives GC")
                .is_some()
        );
        drop(lease);

        let report_after_drop = store
            .gc(&[])
            .expect("GC sweeps unreferenced blob after lease drop");
        assert_eq!(report_after_drop.kept_entries, 2);
        assert_eq!(report_after_drop.swept_entries, 1);
        assert!(
            store
                .get_blob(&leased_blob)
                .expect("unpinned blob swept after lease drop")
                .is_none()
        );
    }

    #[test]
    fn gc_sweeps_500_unreachable_entries_and_preserves_active_entries() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        let mut active = BTreeSet::new();
        let mut batch = Vec::with_capacity(510);
        for i in 0_u32..510 {
            batch.push((
                ArtifactKind::ProjectionValue,
                format!("payload-{i:04}").into_bytes(),
            ));
        }
        let digests = store.put_blobs_batch(&batch).expect("batch put 510 blobs");
        for &digest in &digests[..10] {
            active.insert(digest);
        }

        let dry = store
            .gc_with_options(&[ActiveKeySource::Digests(active.clone())], true)
            .expect("dry-run gc");
        assert!(dry.dry_run);
        assert_eq!(dry.total_before, 510);
        assert_eq!(dry.kept_entries, 10);
        assert_eq!(dry.swept_entries, 500);
        assert_eq!(store.entry_count().expect("unchanged after dry run"), 510);

        let report = store
            .gc(&[ActiveKeySource::Digests(active.clone())])
            .expect("sweep gc");
        assert!(!report.dry_run);
        assert_eq!(report.total_before, 510);
        assert_eq!(report.kept_entries, 10);
        assert_eq!(report.swept_entries, 500);
        assert_eq!(store.entry_count().expect("10 entries remain"), 10);

        for digest in &active {
            assert!(
                store
                    .get_blob(digest)
                    .expect("active blob readable")
                    .is_some(),
                "active digest {digest} should survive GC"
            );
        }
        for digest in &digests[10..] {
            assert!(
                store.get_blob(digest).expect("swept lookup ok").is_none(),
                "unreachable digest {digest} should be swept"
            );
            assert!(!store.blob_path(digest).exists());
        }
    }

    #[test]
    fn gc_traces_children_of_lease_protected_blobs() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        let child = store
            .put_blob(ArtifactKind::CaseCoverage, b"old-child")
            .expect("put child");
        let old = std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000);
        fs::OpenOptions::new()
            .write(true)
            .open(store.blob_path(&child))
            .expect("open child")
            .set_modified(old)
            .expect("age child blob");

        let lease = store.acquire_lease("writer").expect("acquire lease");
        let parent = store
            .put_blob_with_refs(ArtifactKind::OutcomeRecord, 1, &[child], b"fresh-parent")
            .expect("put parent under lease");
        let orphan = store
            .put_blob(ArtifactKind::ProjectionValue, b"old-orphan")
            .expect("put orphan");
        fs::OpenOptions::new()
            .write(true)
            .open(store.blob_path(&orphan))
            .expect("open orphan")
            .set_modified(old)
            .expect("age orphan blob");

        let report = store
            .gc_with_config(
                &[],
                GcOptions {
                    allow_empty_roots: true,
                    ..GcOptions::default()
                },
            )
            .expect("gc under live lease");
        assert_eq!(report.swept_entries, 1);
        assert!(store.get_blob(&parent).expect("parent").is_some());
        assert!(
            store.get_blob(&child).expect("child").is_some(),
            "children of lease-protected blobs must be retained"
        );
        assert!(store.get_blob(&orphan).expect("orphan").is_none());
        drop(lease);
    }

    #[test]
    fn rewriting_a_corrupt_blob_heals_it() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let digest = store
            .put_blob(ArtifactKind::ProjectionValue, b"heal-me")
            .expect("put blob");
        let path = store.blob_path(&digest);
        let mut bytes = fs::read(&path).expect("read blob");
        let mid = bytes.len() / 2;
        bytes[mid] ^= 0xff;
        fs::write(&path, &bytes).expect("corrupt blob");
        assert_eq!(store.get_blob(&digest).expect("corrupt blob is a miss"), None);

        let rewritten = store
            .put_blob(ArtifactKind::ProjectionValue, b"heal-me")
            .expect("rewrite blob");
        assert_eq!(rewritten, digest);
        let (_, payload) = store
            .get_blob(&digest)
            .expect("healed blob verifies")
            .expect("healed blob present");
        assert_eq!(payload, b"heal-me");
    }

    #[test]
    fn run_artifact_table_roundtrips_and_roots_gc() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let key = compute_blob_digest(ArtifactKind::OutcomeRecord, b"run-key");
        let other = compute_blob_digest(ArtifactKind::OutcomeRecord, b"other-run-key");
        let target = store
            .put_run_artifact(&key, b"run-payload")
            .expect("put run artifact");
        let orphan = store
            .put_blob(ArtifactKind::ProjectionValue, b"orphan")
            .expect("put orphan");
        assert_eq!(
            store.get_run_artifact(&key).expect("get run artifact"),
            Some(b"run-payload".to_vec())
        );
        assert_eq!(store.get_run_artifact(&other).expect("miss"), None);
        assert_eq!(store.stats().expect("stats").run_artifact_refs, 1);

        let report = store
            .gc(&[ActiveKeySource::RunArtifactKeys(BTreeSet::from([key]))])
            .expect("gc rooted by run-artifact key");
        assert_eq!((report.kept_entries, report.swept_entries), (1, 1));
        assert!(store.get_blob(&target).expect("target kept").is_some());
        assert!(store.get_blob(&orphan).expect("orphan swept").is_none());

        fs::remove_file(store.blob_path(&target)).expect("drop target blob");
        assert_eq!(
            store.get_run_artifact(&key).expect("dangling pointer is a miss"),
            None
        );
        assert_eq!(quarantined(&store), 1);
    }

    #[test]
    fn writes_stage_in_tmp_and_gc_sweeps_only_old_orphans() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let digest = store
            .put_blob(ArtifactKind::OutcomeRecord, b"staged")
            .expect("put blob");
        let tmp = store.tmp_dir();
        assert!(tmp.is_dir(), "blob writes stage temporaries in tmp/");
        assert_eq!(fs::read_dir(&tmp).expect("read tmp").count(), 0);

        let old = tmp.join(".orphan.kayo-tmp.old");
        let fresh = tmp.join(".orphan.kayo-tmp.fresh");
        fs::write(&old, b"o").expect("plant old orphan");
        fs::write(&fresh, b"f").expect("plant fresh orphan");
        fs::OpenOptions::new()
            .write(true)
            .open(&old)
            .expect("open old orphan")
            .set_modified(std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000))
            .expect("age old orphan");

        let roots = [ActiveKeySource::Digests(BTreeSet::from([digest]))];
        store.gc_with_options(&roots, true).expect("dry-run gc");
        assert!(old.exists(), "dry run never deletes");
        store.gc(&roots).expect("gc");
        assert!(!old.exists(), "orphan older than an hour is swept");
        assert!(fresh.exists(), "recent temporaries are kept");
        assert!(store.get_blob(&digest).expect("read").is_some());
    }

    fn hex_toolchain() -> ToolchainId {
        ToolchainId {
            exe_digest: "a".repeat(64),
            ..ToolchainId::ephemeral()
        }
    }

    #[test]
    fn put_cache_ref_rejects_ephemeral_toolchain() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let target = store
            .put_blob(ArtifactKind::OutcomeRecord, b"outcome")
            .expect("put blob");
        let key = CacheKey::from_parts("ns", 1, ToolchainId::ephemeral(), &[b"in"]);
        let err = store
            .put_cache_ref("ns", &key, target)
            .expect_err("ephemeral identity must be refused");
        assert!(matches!(err, StoreError::EphemeralToolchain { .. }));
        assert!(store.list_refs("ns").expect("list refs").is_empty());

        let cache: &dyn ArtifactCache = &store;
        assert!(cache.is_persistent());
        let err = cache
            .put_ref("ns", &key, target)
            .expect_err("ArtifactCache impl must refuse ephemeral identity");
        assert!(matches!(err, CacheError::EphemeralToolchain { .. }));
    }

    #[test]
    fn get_cache_ref_never_serves_legacy_dev_refs() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let target = store
            .put_blob(ArtifactKind::OutcomeRecord, b"legacy")
            .expect("put blob");
        let dev_key = CacheKey::from_parts("ns", 1, ToolchainId::ephemeral(), &[b"in"]);
        store
            .put_ref("ns", &dev_key.digest(), target)
            .expect("plant raw legacy ref");
        assert_eq!(store.get_cache_ref("ns", &dev_key).expect("lookup"), None);
    }

    #[test]
    fn put_cache_ref_accepts_hex_identity() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let target = store
            .put_blob(ArtifactKind::OutcomeRecord, b"outcome")
            .expect("put blob");
        let key = CacheKey::from_parts("ns", 1, hex_toolchain(), &[b"in"]);
        store
            .put_cache_ref("ns", &key, target)
            .expect("hex identity accepted");
        assert_eq!(
            store.get_cache_ref("ns", &key).expect("lookup"),
            Some(target)
        );
    }

    #[test]
    fn batch_reads_preserve_order_and_misses() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let d1 = store
            .put_typed(ArtifactKind::ProjectionValue, &1_u32)
            .expect("put 1");
        let d2 = store
            .put_typed(ArtifactKind::ProjectionValue, &2_u32)
            .expect("put 2");
        let missing = compute_blob_digest(ArtifactKind::ProjectionValue, b"missing");
        let k1 = compute_blob_digest(ArtifactKind::OutcomeRecord, b"k1");
        let k2 = compute_blob_digest(ArtifactKind::OutcomeRecord, b"k2");
        store.put_ref("ns", &k2, d2).expect("put ref k2");

        let refs = store
            .get_refs_batch("ns", &[k1, k2])
            .expect("batch refs");
        assert_eq!(refs, vec![None, Some(d2)]);

        let values: Vec<Option<u32>> = store
            .get_typed_batch(ArtifactKind::ProjectionValue, &[d2, missing, d1])
            .expect("batch typed");
        assert_eq!(values, vec![Some(2), None, Some(1)]);
        assert!(
            store
                .get_typed_batch::<u32>(ArtifactKind::OutcomeRecord, &[d1])
                .is_err(),
            "kind mismatch must fail loudly"
        );
    }

    #[test]
    fn put_blob_durable_with_refs_persists_fresh_and_intact_blobs() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        // Fresh durable write.
        let leaf = store
            .put_blob_durable_with_refs(ArtifactKind::KayoTrace, 1, &[], b"trace-leaf")
            .expect("durable leaf");
        let loaded = store
            .get_blob_envelope(&leaf)
            .expect("read leaf")
            .expect("leaf present");
        assert_eq!(loaded.kind, ArtifactKind::KayoTrace);
        assert_eq!(loaded.payload, b"trace-leaf");

        // Pre-existing cached blob followed by durable rewrite (exercises the `intact == true` path).
        let cached = store
            .put_blob_with_refs(ArtifactKind::KayoTrace, 1, &[leaf], b"trace-root")
            .expect("cached root");
        let durable_again = store
            .put_blob_durable_with_refs(ArtifactKind::KayoTrace, 1, &[leaf], b"trace-root")
            .expect("durable fsync on already-intact blob");
        assert_eq!(durable_again, cached);

        let root_env = store
            .get_blob_envelope(&durable_again)
            .expect("read root")
            .expect("root present");
        assert_eq!(root_env.kind, ArtifactKind::KayoTrace);
        assert_eq!(root_env.refs, vec![leaf]);
        assert_eq!(root_env.payload, b"trace-root");
    }

    #[test]
    fn list_gc_roots_returns_sorted_verified_entries() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        assert!(store.list_gc_roots().expect("empty roots").is_empty());

        let d_b = store
            .put_blob(ArtifactKind::KayoTrace, b"b")
            .expect("put b");
        let d_a = store
            .put_blob(ArtifactKind::KayoTrace, b"a")
            .expect("put a");
        store.register_gc_root("trace-b", d_b).expect("reg b");
        store.register_gc_root("trace-a", d_a).expect("reg a");

        let roots = store.list_gc_roots().expect("list roots");
        assert_eq!(roots.len(), 2);
        assert_eq!(roots[0].name, "trace-a");
        assert_eq!(roots[0].target, d_a);
        assert!(roots[0].updated_unix_secs > 0);
        assert_eq!(roots[1].name, "trace-b");
        assert_eq!(roots[1].target, d_b);

        assert!(store.unregister_gc_root("trace-a").expect("unreg a"));
        let remaining = store.list_gc_roots().expect("list remaining");
        assert_eq!(remaining.len(), 1);
        assert_eq!(remaining[0].name, "trace-b");
    }

    #[test]
    fn pin_blob_graph_pins_transitive_closure_and_protects_from_gc() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        // Build a 3-hop DAG with diamond sharing: root -> (mid_a, mid_b) -> shared_leaf.
        let shared_leaf = store
            .put_blob(ArtifactKind::HookTape, b"shared-leaf")
            .expect("leaf");
        let mid_a = store
            .put_blob_with_refs(ArtifactKind::OutcomeRecord, 1, &[shared_leaf], b"mid-a")
            .expect("mid_a");
        let mid_b = store
            .put_blob_with_refs(ArtifactKind::OutcomeRecord, 1, &[shared_leaf], b"mid-b")
            .expect("mid_b");
        let root = store
            .put_blob_with_refs(ArtifactKind::KayoTrace, 1, &[mid_a, mid_b], b"trace-root")
            .expect("root");
        let unpinned = store
            .put_blob(ArtifactKind::ProjectionValue, b"unpinned-orphan")
            .expect("orphan");

        let pinned_count = store
            .pin_blob_graph("trace_run_1", root)
            .expect("pin graph");
        assert_eq!(pinned_count, 4);

        let roots = store.list_gc_roots().expect("list gc roots");
        assert_eq!(roots.len(), 1);
        assert_eq!(roots[0].name, "trace_run_1");
        assert_eq!(roots[0].target, root);

        // GC preserves the entire transitive pinned graph and sweeps the unpinned orphan.
        let report = store.gc(&[]).expect("gc with pinned root");
        assert_eq!(report.kept_entries, 4);
        assert_eq!(report.swept_entries, 1);
        for d in [root, mid_a, mid_b, shared_leaf] {
            assert!(store.get_blob(&d).expect("read").is_some(), "pinned blob {d}");
        }
        assert!(store.get_blob(&unpinned).expect("read").is_none());

        // Unregistering the GC root allows GC to collect the entire graph.
        assert!(store.unregister_gc_root("trace_run_1").expect("unreg"));
        assert!(store.list_gc_roots().expect("empty").is_empty());
        let after = store
            .gc_with_config(
                &[],
                GcOptions {
                    allow_empty_roots: true,
                    ..GcOptions::default()
                },
            )
            .expect("gc after unregister");
        assert_eq!(after.kept_entries, 0);
        assert_eq!(after.swept_entries, 4);
        for d in [root, mid_a, mid_b, shared_leaf] {
            assert!(store.get_blob(&d).expect("read").is_none());
        }
    }

    #[test]
    fn pin_blob_graph_fails_closed_on_missing_corrupt_or_oversized_refs() {
        let dir = tempdir().expect("create tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");

        // Missing transitive ref.
        let missing_leaf = compute_blob_digest(ArtifactKind::HookTape, b"never-stored");
        let mid = store
            .put_blob_with_refs(ArtifactKind::OutcomeRecord, 1, &[missing_leaf], b"mid")
            .expect("mid");
        let root_missing = store
            .put_blob_with_refs(ArtifactKind::KayoTrace, 1, &[mid], b"root-missing")
            .expect("root_missing");

        let err = store
            .pin_blob_graph("bad_missing", root_missing)
            .expect_err("missing ref must fail closed");
        assert!(matches!(err, StoreError::Integrity(_)), "{err:?}");
        assert!(
            store.list_gc_roots().expect("roots").is_empty(),
            "GC root must not be registered on failure"
        );

        // Corrupt transitive ref.
        let leaf = store
            .put_blob(ArtifactKind::HookTape, b"corrupt-me")
            .expect("leaf");
        let root_corrupt = store
            .put_blob_with_refs(ArtifactKind::KayoTrace, 1, &[leaf], b"root-corrupt")
            .expect("root_corrupt");
        let leaf_path = store.blob_path(&leaf);
        let mut raw = fs::read(&leaf_path).expect("read leaf");
        let mid_idx = raw.len() / 2;
        raw[mid_idx] ^= 0xff;
        fs::write(&leaf_path, &raw).expect("corrupt leaf");

        let err = store
            .pin_blob_graph("bad_corrupt", root_corrupt)
            .expect_err("corrupt ref must fail closed");
        assert!(matches!(err, StoreError::Integrity(_)), "{err:?}");
        assert!(store.list_gc_roots().expect("roots").is_empty());

        // Oversized graph cap enforcement.
        let n0 = store.put_blob(ArtifactKind::HookTape, b"n0").expect("n0");
        let n1 = store
            .put_blob_with_refs(ArtifactKind::HookTape, 1, &[n0], b"n1")
            .expect("n1");
        let n2 = store
            .put_blob_with_refs(ArtifactKind::KayoTrace, 1, &[n1], b"n2")
            .expect("n2");
        let err = store
            .pin_blob_graph_with_cap("too_big", n2, 2)
            .expect_err("graph exceeding cap must fail closed");
        assert!(matches!(err, StoreError::Integrity(_)), "{err:?}");
        assert!(store.list_gc_roots().expect("roots").is_empty());
        assert_eq!(
            store.pin_blob_graph_with_cap("fits_cap", n2, 3).expect("fits cap"),
            3
        );
    }
}

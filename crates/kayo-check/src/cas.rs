//! Unified pure-Rust binary content-addressed store (CAS) with cross-process file locking,
//! `BLAKE3` integrity verification, named ref tables, concurrent leases, and locked fail-closed
//! mark-and-sweep garbage collection.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

static NEXT_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub use kayo_cas_core::{
    ArtifactKind, BLOB_DIGEST_DOMAIN, CAS_BLOB_SCHEMA_VERSION, CAS_REF_SCHEMA_VERSION, CasCacheKey,
    compute_blob_digest, compute_blob_digest_with_refs,
};
use kayo_kore::ContentDigest;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::lockfile::Lockfile;
use crate::model::{ArtifactStore, CaseId, CheckError, EvaluatorId, RunArtifact};

/// Machine-readable schema identifier for [`GcReport`].
pub const GC_REPORT_SCHEMA: &str = "kayo-cas-gc";

/// Machine-readable schema version for [`GcReport`].
pub const GC_REPORT_SCHEMA_VERSION: u32 = 1;

const RUN_ARTIFACT_KEY_DOMAIN: &[u8] = b"kayo-cas-run-artifact-key-v2\0";
const LOCK_FILE_NAME: &str = "cas.lock";
const BLOBS_DIR_NAME: &str = "blobs";
const REFS_DIR_NAME: &str = "refs";
const RUN_ARTIFACTS_DIR_NAME: &str = "run-artifacts";
const GC_ROOTS_DIR_NAME: &str = "gcroots";
const LEASES_DIR_NAME: &str = "leases";
const ZSTD_COMPRESSION_LEVEL: i32 = 1;

/// Returns the lower-hex `BLAKE3` digest of the pinned running executable.
///
/// `None` means no persistable identity is available, so callers must bypass persistent caches.
#[must_use]
pub fn current_exe_digest() -> Option<&'static str> {
    kayo_cas_core::exe_fingerprint()
}

/// Parses a 64-character hexadecimal string into a [`ContentDigest`].
///
/// # Errors
/// Returns [`CheckError::StoreIntegrity`] if `hex` is not exactly 64 hexadecimal characters.
pub fn parse_digest_hex(hex: &str) -> Result<ContentDigest, CheckError> {
    let raw = hex.as_bytes();
    if raw.len() != 64 {
        return Err(CheckError::StoreIntegrity(format!(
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

fn decode_hex_nibble(byte: u8) -> Result<u8, CheckError> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        b'A'..=b'F' => Ok(byte - b'A' + 10),
        _ => Err(CheckError::StoreIntegrity(format!(
            "invalid hex character byte 0x{byte:02x} in digest"
        ))),
    }
}

/// Atomically writes `bytes` to `dest` via [`kayo_cas_core::atomic_replace`].
///
/// # Errors
/// Returns [`CheckError`] on parent directory creation, file write, or rename failure.
pub fn atomic_write(dest: &Path, bytes: &[u8]) -> Result<(), CheckError> {
    kayo_cas_core::atomic_replace(dest, bytes).map_err(CheckError::Io)
}

fn atomic_write_cached(dest: &Path, bytes: &[u8]) -> Result<(), CheckError> {
    kayo_cas_core::atomic_replace_cached(dest, bytes).map_err(CheckError::Io)
}

#[derive(Debug)]
struct FileLockGuard {
    file: File,
}

impl FileLockGuard {
    fn open_lock_file(path: &Path) -> Result<File, CheckError> {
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

    fn lock_shared(path: &Path) -> Result<Self, CheckError> {
        let file = Self::open_lock_file(path)?;
        file.lock_shared()?;
        Ok(Self { file })
    }

    fn lock_exclusive(path: &Path) -> Result<Self, CheckError> {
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

/// Verified blob envelope decoded from [`CasStore::get_blob_envelope`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredBlob {
    /// Artifact kind domain tag.
    pub kind: ArtifactKind,
    /// Payload schema version.
    pub schema: u16,
    /// Outgoing content digests traced transitively during GC.
    pub refs: Vec<ContentDigest>,
    /// Raw uncompressed payload bytes.
    pub payload: Vec<u8>,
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

/// Source of active artifact keys that must be retained during garbage collection.
///
/// Garbage collection is strictly fail-closed: if any source cannot be read or parsed,
/// GC aborts immediately without deleting a single entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActiveKeySource {
    /// Explicit set of active content digests.
    Digests(BTreeSet<ContentDigest>),
    /// Explicit set of active `(evaluator, case)` run-artifact keys.
    RunKeys(BTreeSet<(EvaluatorId, CaseId)>),
    /// Path to a JSON file containing an array of hex-encoded 64-character `BLAKE3` digests.
    DigestListFile(PathBuf),
    /// Path to a `kayo.lock` file whose referenced artifact digests must be kept.
    Lockfile(PathBuf),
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
}

impl GcReport {
    /// Serializes this GC report to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns an error if JSON serialization fails.
    pub fn summary_json(&self) -> Result<String, CheckError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("gc report JSON: {err}")))
    }
}

/// Unified binary content-addressed store backed by self-verifying sharded
/// `blobs/<2-hex>/<64-hex>.zst` payloads, locked named ref tables (`refs/`),
/// GC root pins (`gcroots/`), and concurrent writer leases (`leases/`).
#[derive(Clone, Debug)]
pub struct CasStore {
    root: PathBuf,
}

impl CasStore {
    /// Opens or initializes a [`CasStore`] rooted at `root`.
    ///
    /// # Errors
    /// Returns an error if the store directory hierarchy cannot be created.
    pub fn open(root: impl Into<PathBuf>) -> Result<Self, CheckError> {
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
    /// Returns [`CheckError::StoreIntegrity`] if `namespace` is not a valid safe identifier.
    pub fn ref_path(&self, namespace: &str, key: &ContentDigest) -> Result<PathBuf, CheckError> {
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
            .join(RUN_ARTIFACTS_DIR_NAME)
            .join(shard)
            .join(format!("{hex}.ref"))
    }

    fn gc_root_path(&self, name: &str) -> Result<PathBuf, CheckError> {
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
    pub fn acquire_lease(&self, owner: &str) -> Result<CasLease, CheckError> {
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
        self.with_shared_lock(|| atomic_write(&path, &bytes))?;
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
    ) -> Result<ContentDigest, CheckError> {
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
    ) -> Result<ContentDigest, CheckError> {
        self.with_shared_lock(|| self.write_blob_unlocked(kind, schema, refs, payload))
    }

    /// Atomically stores a batch of `(kind, payload)` blobs under a single shared lock,
    /// returning their digests in input order.
    ///
    /// # Errors
    /// Returns an error if locking, compression, or disk persistence fails.
    pub fn put_blobs_batch(
        &self,
        items: &[(ArtifactKind, Vec<u8>)],
    ) -> Result<Vec<ContentDigest>, CheckError> {
        self.with_shared_lock(|| {
            let chunks = kayo_par::map_chunks(items, 32, 4, |chunk| {
                chunk
                    .iter()
                    .map(|(kind, payload)| {
                        self.write_blob_unlocked(*kind, CAS_BLOB_SCHEMA_VERSION, &[], payload)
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
    /// Returns [`CheckError::StoreIntegrity`] if the blob fails decompression, decoding,
    /// or `BLAKE3` checksum verification.
    pub fn get_blob_envelope(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<StoredBlob>, CheckError> {
        self.with_shared_lock(|| {
            let Some(envelope) = self.read_and_verify_blob_optional_unlocked(digest)? else {
                return Ok(None);
            };
            Ok(Some(StoredBlob {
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
    /// Returns [`CheckError::StoreIntegrity`] if the blob fails decompression, decoding,
    /// or `BLAKE3` checksum verification.
    pub fn get_blob(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<(ArtifactKind, Vec<u8>)>, CheckError> {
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
    ) -> Result<ContentDigest, CheckError> {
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
    ) -> Result<ContentDigest, CheckError> {
        let bytes = postcard::to_allocvec(value)
            .map_err(|err| CheckError::Serialization(format!("postcard encode: {err}")))?;
        self.put_blob_with_refs(kind, schema, refs, &bytes)
    }

    /// Fetches, verifies, and deserializes a typed artifact stored under `expected_kind`.
    ///
    /// # Errors
    /// Returns [`CheckError::StoreIntegrity`] on checksum mismatch, kind mismatch, or decode failure.
    pub fn get_typed<T: DeserializeOwned>(
        &self,
        expected_kind: ArtifactKind,
        digest: &ContentDigest,
    ) -> Result<Option<T>, CheckError> {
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
    ) -> Result<(), CheckError> {
        let path = self.ref_path(namespace, key)?;
        let record = RefPayload {
            schema_version: CAS_REF_SCHEMA_VERSION,
            namespace: namespace.to_owned(),
            key: *key,
            target,
            updated_unix_secs: unix_now_secs(),
        };
        let bytes = encode_signed_record(&record)?;
        self.with_shared_lock(|| atomic_write_cached(&path, &bytes))
    }

    /// Stores a batch of `(key, target)` entries in named ref table `namespace` under one lock.
    ///
    /// # Errors
    /// Returns an error if `namespace` is invalid, serialization fails, or disk I/O fails.
    pub fn put_refs_batch(
        &self,
        namespace: &str,
        entries: &[(ContentDigest, ContentDigest)],
    ) -> Result<(), CheckError> {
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
                    atomic_write_cached(&path, &bytes)?;
                }
                Ok::<(), CheckError>(())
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
    /// Returns [`CheckError::StoreIntegrity`] if the ref file is corrupted or mismatched.
    pub fn get_ref(
        &self,
        namespace: &str,
        key: &ContentDigest,
    ) -> Result<Option<ContentDigest>, CheckError> {
        let path = self.ref_path(namespace, key)?;
        self.with_shared_lock(|| {
            let Some(record) = read_signed_record_optional::<RefPayload>(&path, "ref entry")?
            else {
                return Ok(None);
            };
            validate_ref_payload(&record, namespace, Some(key))?;
            Ok(Some(record.target))
        })
    }

    /// Stores a ref keyed by a typed [`kayo_cas_core::CacheKey`], refusing non-persistable
    /// toolchain identities.
    ///
    /// # Errors
    /// Returns [`CheckError::EphemeralToolchain`] when `key.toolchain` is not persistable, or any
    /// error of [`Self::put_ref`].
    pub fn put_cache_ref(
        &self,
        namespace: &str,
        key: &kayo_cas_core::CacheKey,
        target: ContentDigest,
    ) -> Result<(), CheckError> {
        if !key.toolchain.is_persistable() {
            return Err(CheckError::EphemeralToolchain {
                namespace: namespace.to_owned(),
                exe_digest: key.toolchain.exe_digest.clone(),
            });
        }
        self.put_ref(namespace, &key.digest(), target)
    }

    /// Looks up a ref keyed by a typed [`kayo_cas_core::CacheKey`]; a non-persistable identity
    /// always misses, so refs written under legacy ephemeral identities are never served.
    ///
    /// # Errors
    /// Returns any error of [`Self::get_ref`].
    pub fn get_cache_ref(
        &self,
        namespace: &str,
        key: &kayo_cas_core::CacheKey,
    ) -> Result<Option<ContentDigest>, CheckError> {
        if !key.toolchain.is_persistable() {
            return Ok(None);
        }
        self.get_ref(namespace, &key.digest())
    }

    /// Reads and verifies a batch of refs from `namespace` under one shared lock, preserving
    /// input order.
    ///
    /// # Errors
    /// Returns [`CheckError::StoreIntegrity`] if any ref file is corrupted or mismatched.
    pub fn get_refs_batch(
        &self,
        namespace: &str,
        keys: &[ContentDigest],
    ) -> Result<Vec<Option<ContentDigest>>, CheckError> {
        validate_safe_name("ref namespace", namespace)?;
        self.with_shared_lock(|| {
            let chunks = kayo_par::map_chunks(keys, 32, 4, |chunk| {
                chunk
                    .iter()
                    .map(|key| {
                        let path = self.ref_path(namespace, key)?;
                        let Some(record) =
                            read_signed_record_optional::<RefPayload>(&path, "ref entry")?
                        else {
                            return Ok(None);
                        };
                        validate_ref_payload(&record, namespace, Some(key))?;
                        Ok(Some(record.target))
                    })
                    .collect::<Result<Vec<_>, CheckError>>()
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
    /// Returns [`CheckError::StoreIntegrity`] on checksum mismatch, kind mismatch, or decode failure.
    pub fn get_typed_batch<T: DeserializeOwned + Send>(
        &self,
        expected_kind: ArtifactKind,
        digests: &[ContentDigest],
    ) -> Result<Vec<Option<T>>, CheckError> {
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
                    .collect::<Result<Vec<_>, CheckError>>()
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
    pub fn delete_ref(&self, namespace: &str, key: &ContentDigest) -> Result<bool, CheckError> {
        let path = self.ref_path(namespace, key)?;
        self.with_shared_lock(|| match fs::remove_file(&path) {
            Ok(()) => Ok(true),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
            Err(err) => Err(CheckError::Io(err)),
        })
    }

    /// Lists all verified `(key -> target)` pointers in named ref table `namespace`.
    ///
    /// # Errors
    /// Returns [`CheckError::StoreIntegrity`] if any ref file in `namespace` is corrupted.
    pub fn list_refs(
        &self,
        namespace: &str,
    ) -> Result<BTreeMap<ContentDigest, ContentDigest>, CheckError> {
        validate_safe_name("ref namespace", namespace)?;
        self.with_shared_lock(|| {
            let mut out = BTreeMap::new();
            let ns_dir = self.root.join(REFS_DIR_NAME).join(namespace);
            for path in collect_files_with_extension(&ns_dir, "ref")? {
                let record: RefPayload = read_signed_record(&path, "ref entry")?;
                validate_ref_payload(&record, namespace, None)?;
                out.insert(record.key, record.target);
            }
            Ok(out)
        })
    }

    /// Registers a named persistent GC root pin under `gcroots/<name>.root`.
    ///
    /// # Errors
    /// Returns an error if `name` is invalid or persistence fails.
    pub fn register_gc_root(&self, name: &str, target: ContentDigest) -> Result<(), CheckError> {
        let path = self.gc_root_path(name)?;
        let record = GcRootPayload {
            schema_version: CAS_REF_SCHEMA_VERSION,
            name: name.to_owned(),
            target,
            updated_unix_secs: unix_now_secs(),
        };
        let bytes = encode_signed_record(&record)?;
        self.with_shared_lock(|| atomic_write(&path, &bytes))
    }

    /// Removes a previously registered GC root pin, returning whether it existed.
    ///
    /// # Errors
    /// Returns an error if `name` is invalid or removal fails.
    pub fn unregister_gc_root(&self, name: &str) -> Result<bool, CheckError> {
        let path = self.gc_root_path(name)?;
        self.with_shared_lock(|| match fs::remove_file(&path) {
            Ok(()) => Ok(true),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
            Err(err) => Err(CheckError::Io(err)),
        })
    }

    /// Returns the total number of stored blobs currently present under `blobs/`.
    ///
    /// # Errors
    /// Returns an error if locking or directory traversal fails.
    pub fn entry_count(&self) -> Result<usize, CheckError> {
        self.with_shared_lock(|| Ok(self.scan_blobs_unlocked()?.len()))
    }

    /// Executes locked, fail-closed mark-and-sweep garbage collection over `active_sources`
    /// with default [`GcOptions`].
    ///
    /// Refuses to sweep when the combined root set is empty.
    ///
    /// # Errors
    /// Returns [`CheckError::GcAborted`] if any active-key source fails to load or parse or if
    /// the combined root set is empty, [`CheckError::StoreIntegrity`] if any visited blob or
    /// ref is corrupted, or [`CheckError::Io`] on I/O failure.
    pub fn gc(&self, active_sources: &[ActiveKeySource]) -> Result<GcReport, CheckError> {
        self.gc_with_options(active_sources, false)
    }

    /// Executes locked, fail-closed mark-and-sweep garbage collection with optional `dry_run`
    /// and default safety options (`allow_empty_roots: false`, `include_ref_tables: true`,
    /// `include_gc_roots: true`, `respect_leases: true`).
    ///
    /// # Errors
    /// Returns [`CheckError::GcAborted`] if any active-key source fails to load or parse or if
    /// the combined root set is empty, [`CheckError::StoreIntegrity`] on store corruption, or
    /// [`CheckError::Io`] on I/O failure.
    pub fn gc_with_options(
        &self,
        active_sources: &[ActiveKeySource],
        dry_run: bool,
    ) -> Result<GcReport, CheckError> {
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
    /// Traces [`BlobEnvelope::refs`] transitively from all discovered roots, retains blobs
    /// protected by active leases, and refuses to sweep an empty root set unless
    /// `options.allow_empty_roots` is explicitly enabled.
    ///
    /// # Errors
    /// Returns [`CheckError::GcAborted`] if any active-key source fails to load or parse or if
    /// the combined root set is empty without `allow_empty_roots`, [`CheckError::StoreIntegrity`]
    /// on corruption, or [`CheckError::Io`] on I/O failure.
    pub fn gc_with_config(
        &self,
        active_sources: &[ActiveKeySource],
        options: GcOptions,
    ) -> Result<GcReport, CheckError> {
        let started = Instant::now();
        self.with_exclusive_lock(|| {
            let mut roots = self.collect_active_digests_unlocked(active_sources)?;
            if options.include_gc_roots {
                roots.extend(self.collect_gc_root_targets_unlocked()?);
            }
            if options.include_ref_tables {
                roots.extend(self.collect_all_ref_targets_unlocked()?);
            }

            if roots.is_empty() && !options.allow_empty_roots {
                return Err(CheckError::GcAborted(
                    "refusing to run CAS GC with an empty root set; supply active roots or pass --all / allow_empty_roots".to_owned(),
                ));
            }

            let oldest_live_lease_secs = if options.respect_leases {
                self.scan_live_leases_unlocked(options.dry_run)?
            } else {
                None
            };

            let blobs = self.scan_blobs_unlocked()?;
            let total_before = u64::try_from(blobs.len()).unwrap_or(u64::MAX);

            let mut seeds = roots;
            seeds.extend(
                blobs
                    .iter()
                    .filter(|blob| is_lease_protected(blob, oldest_live_lease_secs))
                    .map(|blob| blob.digest),
            );
            let reachable = self.expand_transitive_refs_unlocked(&seeds)?;

            let mut swept_digests = Vec::new();
            let mut swept_bytes = 0_u64;
            let mut kept_entries = 0_u64;
            let mut kept_bytes = 0_u64;

            for blob in &blobs {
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
                    let path = self.blob_path(digest);
                    match fs::remove_file(&path) {
                        Ok(()) => {}
                        Err(err) if err.kind() == ErrorKind::NotFound => {}
                        Err(err) => return Err(CheckError::Io(err)),
                    }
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
            })
        })
    }

    fn with_shared_lock<T>(
        &self,
        f: impl FnOnce() -> Result<T, CheckError>,
    ) -> Result<T, CheckError> {
        let lock = FileLockGuard::lock_shared(&self.lock_path())?;
        let result = f();
        drop(lock);
        result
    }

    fn with_exclusive_lock<T>(
        &self,
        f: impl FnOnce() -> Result<T, CheckError>,
    ) -> Result<T, CheckError> {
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
    ) -> Result<ContentDigest, CheckError> {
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
            .map_err(|err| CheckError::Serialization(format!("blob postcard encode: {err}")))?;
        let compressed = zstd::encode_all(encoded.as_slice(), ZSTD_COMPRESSION_LEVEL)?;
        atomic_write_cached(&blob_path, &compressed)?;
        Ok(digest)
    }

    fn read_and_verify_blob_optional_unlocked(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<BlobEnvelope>, CheckError> {
        let blob_path = self.blob_path(digest);
        let compressed = match fs::read(&blob_path) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(CheckError::Io(err)),
        };

        let decoded_bytes = zstd::decode_all(compressed.as_slice()).map_err(|err| {
            CheckError::StoreIntegrity(format!(
                "zstd decompression failed for blob {digest}: {err}"
            ))
        })?;
        let envelope: BlobEnvelope = postcard::from_bytes(&decoded_bytes).map_err(|err| {
            CheckError::StoreIntegrity(format!("postcard decode failed for blob {digest}: {err}"))
        })?;
        let actual_digest = compute_blob_digest_with_refs(
            envelope.kind,
            envelope.schema,
            &envelope.refs,
            &envelope.payload,
        );
        if actual_digest != *digest {
            return Err(CheckError::StoreIntegrity(format!(
                "blob checksum mismatch: expected {digest}, computed {actual_digest}"
            )));
        }
        Ok(Some(envelope))
    }

    fn expand_transitive_refs_unlocked(
        &self,
        roots: &BTreeSet<ContentDigest>,
    ) -> Result<BTreeSet<ContentDigest>, CheckError> {
        let mut reachable = roots.clone();
        let mut worklist: Vec<ContentDigest> = roots.iter().copied().collect();
        while let Some(digest) = worklist.pop() {
            let Some(envelope) = self.read_and_verify_blob_optional_unlocked(&digest)? else {
                continue;
            };
            for child in envelope.refs {
                if reachable.insert(child) {
                    worklist.push(child);
                }
            }
        }
        Ok(reachable)
    }

    fn scan_blobs_unlocked(&self) -> Result<Vec<DiskBlobEntry>, CheckError> {
        let blobs_dir = self.root.join(BLOBS_DIR_NAME);
        let paths = collect_files_with_extension(&blobs_dir, "zst")?;
        let mut out = Vec::with_capacity(paths.len());
        for path in paths {
            let Some(stem) = path.file_stem().and_then(std::ffi::OsStr::to_str) else {
                continue;
            };
            let digest = parse_digest_hex(stem)?;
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

    fn collect_gc_root_targets_unlocked(&self) -> Result<BTreeSet<ContentDigest>, CheckError> {
        let mut out = BTreeSet::new();
        let roots_dir = self.root.join(GC_ROOTS_DIR_NAME);
        for path in collect_files_with_extension(&roots_dir, "root")? {
            let record: GcRootPayload = read_signed_record(&path, "gc root")?;
            if record.schema_version != CAS_REF_SCHEMA_VERSION {
                return Err(CheckError::StoreIntegrity(format!(
                    "unsupported gc root schema version {} in `{}`",
                    record.schema_version,
                    path.display()
                )));
            }
            out.insert(record.target);
        }
        Ok(out)
    }

    fn collect_all_ref_targets_unlocked(&self) -> Result<BTreeSet<ContentDigest>, CheckError> {
        let mut out = BTreeSet::new();
        let refs_dir = self.root.join(REFS_DIR_NAME);
        for path in collect_files_with_extension(&refs_dir, "ref")? {
            let record: RefPayload = read_signed_record(&path, "ref entry")?;
            if record.schema_version != CAS_REF_SCHEMA_VERSION {
                return Err(CheckError::StoreIntegrity(format!(
                    "unsupported ref schema version {} in `{}`",
                    record.schema_version,
                    path.display()
                )));
            }
            out.insert(record.target);
        }
        Ok(out)
    }

    fn scan_live_leases_unlocked(&self, dry_run: bool) -> Result<Option<u64>, CheckError> {
        let leases_dir = self.root.join(LEASES_DIR_NAME);
        let mut oldest: Option<u64> = None;
        for path in collect_files_with_extension(&leases_dir, "lease")? {
            let record: LeaseRecord = read_signed_record(&path, "lease record")?;
            if is_process_alive(record.pid) {
                oldest = Some(match oldest {
                    Some(prev) => prev.min(record.created_unix_secs),
                    None => record.created_unix_secs,
                });
            } else if !dry_run {
                let _ = fs::remove_file(&path);
            }
        }
        Ok(oldest)
    }

    fn prune_dangling_run_artifact_refs_unlocked(
        &self,
        swept: &BTreeSet<ContentDigest>,
    ) -> Result<(), CheckError> {
        let dir = self.root.join(RUN_ARTIFACTS_DIR_NAME);
        for path in collect_files_with_extension(&dir, "ref")? {
            let record: RefPayload = read_signed_record(&path, "run-artifact ref")?;
            if swept.contains(&record.target) {
                match fs::remove_file(&path) {
                    Ok(()) => {}
                    Err(err) if err.kind() == ErrorKind::NotFound => {}
                    Err(err) => return Err(CheckError::Io(err)),
                }
            }
        }
        Ok(())
    }

    fn collect_active_digests_unlocked(
        &self,
        active_sources: &[ActiveKeySource],
    ) -> Result<BTreeSet<ContentDigest>, CheckError> {
        let mut active = BTreeSet::new();
        for source in active_sources {
            match source {
                ActiveKeySource::Digests(digests) => {
                    active.extend(digests.iter().copied());
                }
                ActiveKeySource::RunKeys(keys) => {
                    for (evaluator, case) in keys {
                        let ref_key = run_artifact_ref_key(evaluator, case);
                        let path = self.run_artifact_ref_path(&ref_key);
                        if let Some(record) =
                            read_signed_record_optional::<RefPayload>(&path, "run-artifact ref")?
                        {
                            validate_ref_payload(&record, RUN_ARTIFACTS_DIR_NAME, Some(&ref_key))?;
                            active.insert(record.target);
                        }
                    }
                }
                ActiveKeySource::DigestListFile(path) => {
                    let raw = fs::read_to_string(path).map_err(|err| {
                        CheckError::GcAborted(format!(
                            "unreadable active digest list `{}`: {err}",
                            path.display()
                        ))
                    })?;
                    let list: Vec<String> = serde_json::from_str(&raw).map_err(|err| {
                        CheckError::GcAborted(format!(
                            "malformed active digest list `{}`: {err}",
                            path.display()
                        ))
                    })?;
                    for hex in &list {
                        let digest = parse_digest_hex(hex).map_err(|err| {
                            CheckError::GcAborted(format!(
                                "invalid digest in `{}`: {err}",
                                path.display()
                            ))
                        })?;
                        active.insert(digest);
                    }
                }
                ActiveKeySource::Lockfile(path) => {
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
                    active.extend(digests);
                }
            }
        }
        Ok(active)
    }
}

impl ArtifactStore for CasStore {
    fn get(
        &self,
        evaluator: &EvaluatorId,
        case: &CaseId,
    ) -> Result<Option<RunArtifact>, CheckError> {
        let ref_key = run_artifact_ref_key(evaluator, case);
        let path = self.run_artifact_ref_path(&ref_key);
        self.with_shared_lock(|| {
            let Some(record) =
                read_signed_record_optional::<RefPayload>(&path, "run-artifact ref")?
            else {
                return Ok(None);
            };
            validate_ref_payload(&record, RUN_ARTIFACTS_DIR_NAME, Some(&ref_key))?;
            let Some(envelope) = self.read_and_verify_blob_optional_unlocked(&record.target)?
            else {
                return Err(CheckError::StoreIntegrity(format!(
                    "dangling run artifact pointer for ({evaluator}, {case}) -> {}",
                    record.target
                )));
            };
            if envelope.kind != ArtifactKind::RunArtifact {
                return Err(CheckError::StoreIntegrity(format!(
                    "expected RunArtifact blob for {}, found {:?}",
                    record.target, envelope.kind
                )));
            }
            let artifact: RunArtifact =
                postcard::from_bytes(&envelope.payload).map_err(|err| {
                    CheckError::StoreIntegrity(format!(
                        "corrupt RunArtifact payload for {}: {err}",
                        record.target
                    ))
                })?;
            Ok(Some(artifact))
        })
    }

    fn put(&self, artifact: &RunArtifact) -> Result<(), CheckError> {
        let payload = postcard::to_allocvec(artifact)
            .map_err(|err| CheckError::Serialization(format!("RunArtifact encode: {err}")))?;
        let ref_key = run_artifact_ref_key(&artifact.evaluator, &artifact.case);
        let path = self.run_artifact_ref_path(&ref_key);
        self.with_shared_lock(|| {
            let digest = self.write_blob_unlocked(
                ArtifactKind::RunArtifact,
                CAS_BLOB_SCHEMA_VERSION,
                &[],
                &payload,
            )?;
            let record = RefPayload {
                schema_version: CAS_REF_SCHEMA_VERSION,
                namespace: RUN_ARTIFACTS_DIR_NAME.to_owned(),
                key: ref_key,
                target: digest,
                updated_unix_secs: unix_now_secs(),
            };
            let bytes = encode_signed_record(&record)?;
            atomic_write_cached(&path, &bytes)
        })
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
) -> Result<T, CheckError> {
    if envelope.kind != expected_kind {
        return Err(CheckError::StoreIntegrity(format!(
            "artifact kind mismatch for {digest}: expected {expected_kind:?}, found {:?}",
            envelope.kind
        )));
    }
    postcard::from_bytes(&envelope.payload).map_err(|err| {
        CheckError::StoreIntegrity(format!("corrupt typed payload for {digest}: {err}"))
    })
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

fn validate_safe_name(label: &str, name: &str) -> Result<(), CheckError> {
    if name.is_empty()
        || name.len() > 64
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(CheckError::StoreIntegrity(format!(
            "invalid {label} `{name}`: expected 1..=64 ASCII [A-Za-z0-9_-] characters"
        )));
    }
    Ok(())
}

fn validate_ref_payload(
    record: &RefPayload,
    expected_namespace: &str,
    expected_key: Option<&ContentDigest>,
) -> Result<(), CheckError> {
    if record.schema_version != CAS_REF_SCHEMA_VERSION {
        return Err(CheckError::StoreIntegrity(format!(
            "unsupported ref schema version {} (expected {CAS_REF_SCHEMA_VERSION})",
            record.schema_version
        )));
    }
    if record.namespace != expected_namespace {
        return Err(CheckError::StoreIntegrity(format!(
            "ref namespace mismatch: expected `{expected_namespace}`, found `{}`",
            record.namespace
        )));
    }
    if let Some(expected) = expected_key
        && record.key != *expected
    {
        return Err(CheckError::StoreIntegrity(format!(
            "ref key mismatch: expected {expected}, found {}",
            record.key
        )));
    }
    Ok(())
}

fn encode_signed_record<T: Serialize>(value: &T) -> Result<Vec<u8>, CheckError> {
    let payload_bytes = postcard::to_allocvec(value)
        .map_err(|err| CheckError::Serialization(format!("signed record payload encode: {err}")))?;
    let checksum = ContentDigest::from_bytes(*blake3::hash(&payload_bytes).as_bytes());
    let envelope = SignedRecordEnvelope {
        checksum,
        payload_bytes,
    };
    postcard::to_allocvec(&envelope)
        .map_err(|err| CheckError::Serialization(format!("signed record envelope encode: {err}")))
}

fn read_signed_record_optional<T: DeserializeOwned>(
    path: &Path,
    label: &str,
) -> Result<Option<T>, CheckError> {
    let raw = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(CheckError::Io(err)),
    };
    decode_signed_record(&raw, path, label).map(Some)
}

fn read_signed_record<T: DeserializeOwned>(path: &Path, label: &str) -> Result<T, CheckError> {
    let raw = fs::read(path)?;
    decode_signed_record(&raw, path, label)
}

fn decode_signed_record<T: DeserializeOwned>(
    raw: &[u8],
    path: &Path,
    label: &str,
) -> Result<T, CheckError> {
    let envelope: SignedRecordEnvelope = postcard::from_bytes(raw).map_err(|err| {
        CheckError::StoreIntegrity(format!("corrupt {label} envelope `{}`: {err}", path.display()))
    })?;
    let computed = ContentDigest::from_bytes(*blake3::hash(&envelope.payload_bytes).as_bytes());
    if computed != envelope.checksum {
        return Err(CheckError::StoreIntegrity(format!(
            "{label} checksum mismatch in `{}`: expected {}, computed {computed}",
            path.display(),
            envelope.checksum
        )));
    }
    postcard::from_bytes(&envelope.payload_bytes).map_err(|err| {
        CheckError::StoreIntegrity(format!("corrupt {label} payload `{}`: {err}", path.display()))
    })
}

fn collect_files_with_extension(root: &Path, extension: &str) -> Result<Vec<PathBuf>, CheckError> {
    let mut stack = vec![root.to_path_buf()];
    let mut out = Vec::new();
    while let Some(dir) = stack.pop() {
        let entries = match fs::read_dir(&dir) {
            Ok(rd) => rd,
            Err(err) if err.kind() == ErrorKind::NotFound => continue,
            Err(err) => return Err(CheckError::Io(err)),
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

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::fs;

    use kayo_cas_core::{CacheKey, ToolchainId};
    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::{
        ActiveKeySource, ArtifactKind, CasStore, GcOptions, compute_blob_digest,
        run_artifact_ref_key,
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
    }

    #[test]
    fn byte_flip_corruption_in_blob_or_ref_is_caught_as_store_integrity() {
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

        let err = store
            .get_blob(&digest)
            .expect_err("corrupt blob must fail loudly");
        assert!(
            matches!(err, CheckError::StoreIntegrity(_)),
            "expected StoreIntegrity, got {err:?}"
        );

        let key = compute_blob_digest(ArtifactKind::OutcomeRecord, b"ref-key");
        store
            .put_ref("flow-gate", &key, digest)
            .expect("put ref entry");
        let ref_path = store.ref_path("flow-gate", &key).expect("ref path");
        let mut ref_bytes = fs::read(&ref_path).expect("read ref");
        let last = ref_bytes.len() - 1;
        ref_bytes[last] ^= 0x01;
        fs::write(&ref_path, &ref_bytes).expect("corrupt ref");

        let ref_err = store
            .get_ref("flow-gate", &key)
            .expect_err("corrupt ref must fail loudly");
        assert!(
            matches!(ref_err, CheckError::StoreIntegrity(_)),
            "expected StoreIntegrity on corrupt ref, got {ref_err:?}"
        );
    }

    #[test]
    fn fail_closed_gc_aborts_on_unreadable_or_malformed_active_source() {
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
        assert!(matches!(err, CheckError::GcAborted(_)));

        assert_eq!(store.entry_count().expect("entry count"), 2);
        assert!(store.get_blob(&d1).expect("read d1").is_some());
        assert!(store.get_blob(&d2).expect("read d2").is_some());

        let bad_lock = dir.path().join("broken.lock");
        fs::write(&bad_lock, "this = [not valid toml").expect("write broken lock");
        let lock_err = store
            .gc(&[ActiveKeySource::Lockfile(bad_lock)])
            .expect_err("GC must fail closed on malformed lockfile");
        assert!(matches!(lock_err, CheckError::GcAborted(_)));
        assert_eq!(store.entry_count().expect("entry count intact"), 2);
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
        assert!(matches!(err, CheckError::GcAborted(_)));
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
        assert!(store.get_blob(&digest).is_err());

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
        assert!(matches!(err, CheckError::EphemeralToolchain { .. }));
        assert!(store.list_refs("ns").expect("list refs").is_empty());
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
    fn artifact_kind_domain_tags_roundtrip() {
        for kind in ArtifactKind::ALL {
            let tag = kind.domain_tag();
            assert_eq!(ArtifactKind::from_domain_tag(tag), Some(kind));
        }
        assert_eq!(ArtifactKind::from_domain_tag(0), None);
        assert_eq!(ArtifactKind::from_domain_tag(255), None);
    }
}

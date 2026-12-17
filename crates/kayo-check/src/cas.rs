//! Unified pure-Rust binary content-addressed store (CAS) with cross-process file locking,
//! `BLAKE3` integrity verification, and locked fail-closed mark-and-sweep garbage collection.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use kayo_kore::ContentDigest;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::lockfile::Lockfile;
use crate::model::{ArtifactStore, CaseId, CheckError, EvaluatorId, RunArtifact};

/// Current binary schema version for `index.bin.zst`.
pub const CAS_INDEX_SCHEMA_VERSION: u32 = 1;

/// Machine-readable schema identifier for [`GcReport`].
pub const GC_REPORT_SCHEMA: &str = "kayo-cas-gc";

/// Machine-readable schema version for [`GcReport`].
pub const GC_REPORT_SCHEMA_VERSION: u32 = 1;

const INDEX_FILE_NAME: &str = "index.bin.zst";
const LOCK_FILE_NAME: &str = "cas.lock";
const BLOBS_DIR_NAME: &str = "blobs";
const ZSTD_COMPRESSION_LEVEL: i32 = 1;

static NEXT_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Raw artifact kinds stored inside the unified content-addressed store.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ArtifactKind {
    /// Reference to a compiled bundle manifest and digest.
    CompiledBundleRef,
    /// Raw execution artifact from an evaluator on a case.
    RunArtifact,
    /// Dense rule-hit coverage snapshot.
    CoverageSnapshot,
    /// Cached projected value for an evaluator and case.
    ProjectionValue,
}

impl ArtifactKind {
    const fn domain_tag(self) -> u8 {
        match self {
            Self::CompiledBundleRef => 1,
            Self::RunArtifact => 2,
            Self::CoverageSnapshot => 3,
            Self::ProjectionValue => 4,
        }
    }
}

/// Computes the domain-separated `BLAKE3` content digest for an artifact kind and payload.
#[must_use]
pub fn compute_blob_digest(kind: ArtifactKind, payload: &[u8]) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&[kind.domain_tag()]);
    hasher.update(payload);
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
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

/// Atomically writes `bytes` to `dest` using a PID + monotonic sequence temporary file and rename.
///
/// # Errors
/// Returns [`CheckError`] on parent directory creation, file write, or rename failure.
pub fn atomic_write(dest: &Path, bytes: &[u8]) -> Result<(), CheckError> {
    if let Some(parent) = dest.parent() {
        fs::create_dir_all(parent)?;
    }
    let pid = std::process::id();
    let seq = NEXT_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let base_name = dest
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .unwrap_or("artifact");
    let tmp_path = dest.with_file_name(format!(".{base_name}.tmp.{pid}.{seq}"));

    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)?;
    if let Err(err) = file.write_all(bytes).and_then(|()| file.flush()) {
        drop(file);
        let _ = fs::remove_file(&tmp_path);
        return Err(CheckError::Io(err));
    }
    drop(file);

    if let Err(err) = fs::rename(&tmp_path, dest) {
        let _ = fs::remove_file(&tmp_path);
        return Err(CheckError::Io(err));
    }
    Ok(())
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

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CasIndexEntry {
    kind: ArtifactKind,
    compressed_size: u64,
    uncompressed_size: u64,
    created_unix_secs: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CasIndexPayload {
    schema_version: u32,
    entries: BTreeMap<ContentDigest, CasIndexEntry>,
    run_artifacts: BTreeMap<(EvaluatorId, CaseId), ContentDigest>,
}

impl Default for CasIndexPayload {
    fn default() -> Self {
        Self {
            schema_version: CAS_INDEX_SCHEMA_VERSION,
            entries: BTreeMap::new(),
            run_artifacts: BTreeMap::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct SignedIndexEnvelope {
    checksum: ContentDigest,
    payload_bytes: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct BlobEnvelope {
    kind: ArtifactKind,
    payload: Vec<u8>,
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

/// Report returned by [`CasStore::gc`] and [`CasStore::gc_with_options`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GcReport {
    /// Machine-readable schema identifier.
    pub schema: String,
    /// Machine-readable schema version.
    pub schema_version: u32,
    /// Whether GC ran in dry-run mode without deleting files.
    pub dry_run: bool,
    /// Total indexed blobs before GC.
    pub total_before: u64,
    /// Total indexed blobs retained after GC.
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

/// Unified binary content-addressed store backed by a single verified `index.bin.zst`
/// catalog and sharded `blobs/<2-hex>/<64-hex>.zst` payloads.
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

    /// Returns the path of the binary index catalog (`index.bin.zst`).
    #[must_use]
    pub fn index_path(&self) -> PathBuf {
        self.root.join(INDEX_FILE_NAME)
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

    /// Atomically stores a raw blob of `kind` and returns its domain-separated `BLAKE3` digest.
    ///
    /// # Errors
    /// Returns an error if locking, compression, index verification, or disk persistence fails.
    pub fn put_blob(
        &self,
        kind: ArtifactKind,
        payload: &[u8],
    ) -> Result<ContentDigest, CheckError> {
        self.with_exclusive_lock(|| {
            let mut index = self.read_index_unlocked()?;
            let digest = self.write_blob_and_index_unlocked(&mut index, kind, payload)?;
            self.write_index_unlocked(&index)?;
            Ok(digest)
        })
    }

    /// Atomically stores a batch of `(kind, payload)` blobs under a single exclusive lock
    /// and a single catalog write, returning their digests in input order.
    ///
    /// # Errors
    /// Returns an error if locking, compression, index verification, or disk persistence fails.
    pub fn put_blobs_batch(
        &self,
        items: &[(ArtifactKind, Vec<u8>)],
    ) -> Result<Vec<ContentDigest>, CheckError> {
        self.with_exclusive_lock(|| {
            let mut index = self.read_index_unlocked()?;
            let mut digests = Vec::with_capacity(items.len());
            for (kind, payload) in items {
                let digest = self.write_blob_and_index_unlocked(&mut index, *kind, payload)?;
                digests.push(digest);
            }
            self.write_index_unlocked(&index)?;
            Ok(digests)
        })
    }

    /// Reads and verifies a blob by `digest`, returning its [`ArtifactKind`] and raw payload.
    ///
    /// # Errors
    /// Returns [`CheckError::StoreIntegrity`] if the index or blob fails decompression, decoding,
    /// kind validation, or `BLAKE3` checksum verification.
    pub fn get_blob(
        &self,
        digest: &ContentDigest,
    ) -> Result<Option<(ArtifactKind, Vec<u8>)>, CheckError> {
        self.with_shared_lock(|| {
            let index = self.read_index_unlocked()?;
            let Some(entry) = index.entries.get(digest) else {
                return Ok(None);
            };
            let envelope = self.read_and_verify_blob_unlocked(digest, entry.kind)?;
            Ok(Some((envelope.kind, envelope.payload)))
        })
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
        let bytes = postcard::to_allocvec(value)
            .map_err(|err| CheckError::Serialization(format!("postcard encode: {err}")))?;
        self.put_blob(kind, &bytes)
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
        let Some((actual_kind, payload)) = self.get_blob(digest)? else {
            return Ok(None);
        };
        if actual_kind != expected_kind {
            return Err(CheckError::StoreIntegrity(format!(
                "artifact kind mismatch for {digest}: expected {expected_kind:?}, found {actual_kind:?}"
            )));
        }
        let decoded = postcard::from_bytes(&payload).map_err(|err| {
            CheckError::StoreIntegrity(format!("corrupt typed payload for {digest}: {err}"))
        })?;
        Ok(Some(decoded))
    }

    /// Returns the total number of entries currently tracked in `index.bin.zst`.
    ///
    /// # Errors
    /// Returns an error if locking or index verification fails.
    pub fn entry_count(&self) -> Result<usize, CheckError> {
        self.with_shared_lock(|| Ok(self.read_index_unlocked()?.entries.len()))
    }

    /// Executes locked, fail-closed mark-and-sweep garbage collection over `active_sources`.
    ///
    /// If any source in `active_sources` is unreadable or malformed, GC aborts immediately
    /// without deleting any blobs or modifying `index.bin.zst`.
    ///
    /// # Errors
    /// Returns [`CheckError::GcAborted`] if any active-key source fails to load or parse,
    /// [`CheckError::StoreIntegrity`] if the catalog is corrupted, or [`CheckError::Io`] on I/O failure.
    pub fn gc(&self, active_sources: &[ActiveKeySource]) -> Result<GcReport, CheckError> {
        self.gc_with_options(active_sources, false)
    }

    /// Executes locked, fail-closed mark-and-sweep garbage collection with optional `dry_run`.
    ///
    /// # Errors
    /// Returns [`CheckError::GcAborted`] if any active-key source fails to load or parse,
    /// [`CheckError::StoreIntegrity`] if the catalog is corrupted, or [`CheckError::Io`] on I/O failure.
    pub fn gc_with_options(
        &self,
        active_sources: &[ActiveKeySource],
        dry_run: bool,
    ) -> Result<GcReport, CheckError> {
        let started = Instant::now();
        self.with_exclusive_lock(|| {
            let mut index = self.read_index_unlocked()?;
            let active_digests = collect_active_digests(&index, active_sources)?;

            let total_before = u64::try_from(index.entries.len()).unwrap_or(u64::MAX);
            let mut swept_digests = Vec::new();
            let mut swept_bytes = 0_u64;
            let mut kept_entries = 0_u64;
            let mut kept_bytes = 0_u64;

            for (digest, entry) in &index.entries {
                if active_digests.contains(digest) {
                    kept_entries += 1;
                    kept_bytes = kept_bytes.saturating_add(entry.compressed_size);
                } else {
                    swept_digests.push(*digest);
                    swept_bytes = swept_bytes.saturating_add(entry.compressed_size);
                }
            }

            let swept_entries = u64::try_from(swept_digests.len()).unwrap_or(u64::MAX);

            if !dry_run && !swept_digests.is_empty() {
                for digest in &swept_digests {
                    index.entries.remove(digest);
                }
                index
                    .run_artifacts
                    .retain(|_, digest| active_digests.contains(digest));
                self.write_index_unlocked(&index)?;

                for digest in &swept_digests {
                    let path = self.blob_path(digest);
                    match fs::remove_file(&path) {
                        Ok(()) => {}
                        Err(err) if err.kind() == ErrorKind::NotFound => {}
                        Err(err) => return Err(CheckError::Io(err)),
                    }
                }
            }

            let elapsed_micros =
                u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
            Ok(GcReport {
                schema: GC_REPORT_SCHEMA.to_owned(),
                schema_version: GC_REPORT_SCHEMA_VERSION,
                dry_run,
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

    fn write_blob_and_index_unlocked(
        &self,
        index: &mut CasIndexPayload,
        kind: ArtifactKind,
        payload: &[u8],
    ) -> Result<ContentDigest, CheckError> {
        let digest = compute_blob_digest(kind, payload);
        let blob_path = self.blob_path(&digest);

        let compressed_size = if let Some(existing) = index.entries.get(&digest)
            && blob_path.exists()
        {
            existing.compressed_size
        } else {
            let envelope = BlobEnvelope {
                kind,
                payload: payload.to_vec(),
            };
            let encoded = postcard::to_allocvec(&envelope)
                .map_err(|err| CheckError::Serialization(format!("blob postcard encode: {err}")))?;
            let compressed = zstd::encode_all(encoded.as_slice(), ZSTD_COMPRESSION_LEVEL)?;
            let size = u64::try_from(compressed.len()).unwrap_or(u64::MAX);
            atomic_write(&blob_path, &compressed)?;
            size
        };

        index.entries.entry(digest).or_insert_with(|| CasIndexEntry {
            kind,
            compressed_size,
            uncompressed_size: u64::try_from(payload.len()).unwrap_or(u64::MAX),
            created_unix_secs: unix_now_secs(),
        });
        Ok(digest)
    }

    fn read_and_verify_blob_unlocked(
        &self,
        digest: &ContentDigest,
        expected_kind: ArtifactKind,
    ) -> Result<BlobEnvelope, CheckError> {
        let blob_path = self.blob_path(digest);
        let compressed = match fs::read(&blob_path) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == ErrorKind::NotFound => {
                return Err(CheckError::StoreIntegrity(format!(
                    "missing blob file for indexed digest {digest}"
                )));
            }
            Err(err) => return Err(CheckError::Io(err)),
        };

        let decoded_bytes = zstd::decode_all(compressed.as_slice()).map_err(|err| {
            CheckError::StoreIntegrity(format!(
                "zstd decompression failed for blob {digest}: {err}"
            ))
        })?;
        let envelope: BlobEnvelope = postcard::from_bytes(&decoded_bytes).map_err(|err| {
            CheckError::StoreIntegrity(format!(
                "postcard decode failed for blob {digest}: {err}"
            ))
        })?;
        let actual_digest = compute_blob_digest(envelope.kind, &envelope.payload);
        if actual_digest != *digest {
            return Err(CheckError::StoreIntegrity(format!(
                "blob checksum mismatch: expected {digest}, computed {actual_digest}"
            )));
        }
        if envelope.kind != expected_kind {
            return Err(CheckError::StoreIntegrity(format!(
                "blob kind mismatch for {digest}: index recorded {expected_kind:?}, blob holds {:?}",
                envelope.kind
            )));
        }
        Ok(envelope)
    }

    fn read_index_unlocked(&self) -> Result<CasIndexPayload, CheckError> {
        let path = self.index_path();
        let compressed = match fs::read(&path) {
            Ok(bytes) => bytes,
            Err(err) if err.kind() == ErrorKind::NotFound => return Ok(CasIndexPayload::default()),
            Err(err) => return Err(CheckError::Io(err)),
        };
        let decoded_bytes = zstd::decode_all(compressed.as_slice()).map_err(|err| {
            CheckError::StoreIntegrity(format!("corrupt index zstd stream: {err}"))
        })?;
        let envelope: SignedIndexEnvelope = postcard::from_bytes(&decoded_bytes).map_err(|err| {
            CheckError::StoreIntegrity(format!("corrupt index envelope: {err}"))
        })?;
        let computed = ContentDigest::from_bytes(*blake3::hash(&envelope.payload_bytes).as_bytes());
        if computed != envelope.checksum {
            return Err(CheckError::StoreIntegrity(format!(
                "index checksum mismatch: expected {}, computed {computed}",
                envelope.checksum
            )));
        }
        let payload: CasIndexPayload =
            postcard::from_bytes(&envelope.payload_bytes).map_err(|err| {
                CheckError::StoreIntegrity(format!("corrupt index payload: {err}"))
            })?;
        if payload.schema_version != CAS_INDEX_SCHEMA_VERSION {
            return Err(CheckError::StoreIntegrity(format!(
                "unsupported CAS index schema version {} (expected {CAS_INDEX_SCHEMA_VERSION})",
                payload.schema_version
            )));
        }
        Ok(payload)
    }

    fn write_index_unlocked(&self, index: &CasIndexPayload) -> Result<(), CheckError> {
        let payload_bytes = postcard::to_allocvec(index)
            .map_err(|err| CheckError::Serialization(format!("index payload encode: {err}")))?;
        let checksum = ContentDigest::from_bytes(*blake3::hash(&payload_bytes).as_bytes());
        let envelope = SignedIndexEnvelope {
            checksum,
            payload_bytes,
        };
        let encoded = postcard::to_allocvec(&envelope)
            .map_err(|err| CheckError::Serialization(format!("index envelope encode: {err}")))?;
        let compressed = zstd::encode_all(encoded.as_slice(), ZSTD_COMPRESSION_LEVEL)?;
        atomic_write(&self.index_path(), &compressed)
    }
}

impl ArtifactStore for CasStore {
    fn get(
        &self,
        evaluator: &EvaluatorId,
        case: &CaseId,
    ) -> Result<Option<RunArtifact>, CheckError> {
        self.with_shared_lock(|| {
            let index = self.read_index_unlocked()?;
            let key = (evaluator.clone(), case.clone());
            let Some(digest) = index.run_artifacts.get(&key) else {
                return Ok(None);
            };
            let Some(entry) = index.entries.get(digest) else {
                return Err(CheckError::StoreIntegrity(format!(
                    "dangling run artifact pointer for ({evaluator}, {case}) -> {digest}"
                )));
            };
            let envelope = self.read_and_verify_blob_unlocked(digest, entry.kind)?;
            if envelope.kind != ArtifactKind::RunArtifact {
                return Err(CheckError::StoreIntegrity(format!(
                    "expected RunArtifact blob for {digest}, found {:?}",
                    envelope.kind
                )));
            }
            let artifact: RunArtifact =
                postcard::from_bytes(&envelope.payload).map_err(|err| {
                    CheckError::StoreIntegrity(format!(
                        "corrupt RunArtifact payload for {digest}: {err}"
                    ))
                })?;
            Ok(Some(artifact))
        })
    }

    fn put(&self, artifact: &RunArtifact) -> Result<(), CheckError> {
        let payload = postcard::to_allocvec(artifact)
            .map_err(|err| CheckError::Serialization(format!("RunArtifact encode: {err}")))?;
        self.with_exclusive_lock(|| {
            let mut index = self.read_index_unlocked()?;
            let digest = self.write_blob_and_index_unlocked(
                &mut index,
                ArtifactKind::RunArtifact,
                &payload,
            )?;
            index
                .run_artifacts
                .insert((artifact.evaluator.clone(), artifact.case.clone()), digest);
            self.write_index_unlocked(&index)
        })
    }
}

fn collect_active_digests(
    index: &CasIndexPayload,
    active_sources: &[ActiveKeySource],
) -> Result<BTreeSet<ContentDigest>, CheckError> {
    let mut active = BTreeSet::new();
    for source in active_sources {
        match source {
            ActiveKeySource::Digests(digests) => {
                active.extend(digests.iter().copied());
            }
            ActiveKeySource::RunKeys(keys) => {
                for key in keys {
                    if let Some(digest) = index.run_artifacts.get(key) {
                        active.insert(*digest);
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

fn unix_now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |dur| dur.as_secs())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::fs;

    use kayo_kore::ContentDigest;
    use tempfile::tempdir;

    use super::{ActiveKeySource, ArtifactKind, CasStore};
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
        let case = CaseId("c001".to_owned());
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
    fn byte_flip_corruption_in_blob_or_index_is_caught_as_store_integrity() {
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

        let index_path = store.index_path();
        let mut index_bytes = fs::read(&index_path).expect("read index");
        let last = index_bytes.len() - 1;
        index_bytes[last] ^= 0x01;
        fs::write(&index_path, &index_bytes).expect("corrupt index");

        let idx_err = store
            .entry_count()
            .expect_err("corrupt index must fail loudly");
        assert!(
            matches!(idx_err, CheckError::StoreIntegrity(_)),
            "expected StoreIntegrity on corrupt index, got {idx_err:?}"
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
                store.get_blob(digest).expect("active blob readable").is_some(),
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
}

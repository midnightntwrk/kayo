//! Three-tier cached differential oracle with permanent no-TTL Reference-K storage.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs::{self, File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use clap::ValueEnum;
use kayo_check::CheckError;
pub use kayo_check::snapshot::{
    AnswerLane, AnswerRecordKind, CompareViewSummary, DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH,
    IndexedAnswer, KinkLockSummary, KrustDirectPin, LlvmDirectPin, PinBundle, ProjectionSummary,
    ReferenceKPin, SnapshotArchive, SnapshotEntry, SnapshotOracle,
};
use serde::{Deserialize, Serialize};
use thiserror::Error;

const CACHE_SCHEMA_VERSION: u32 = 1;
const CACHE_KEY_DOMAIN: &[u8] = b"kayo:oracle:reference-k-cache:v1\0";
const CACHE_PAYLOAD_DOMAIN: &[u8] = b"kayo:oracle:reference-k-payload:v1\0";
const HASH_CHUNK_BYTES: usize = 8192;

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Oracle execution tier enforcing zero live Reference-K invocations by default.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Serialize, Deserialize, ValueEnum)]
#[serde(rename_all = "kebab-case")]
pub enum OracleTier {
    /// Tier 0 (default): read frozen snapshots and permanent cache only; live tools are forbidden.
    #[default]
    Cached,
    /// Tier 1: allow on-demand live pinned `k-rust` (`39e3e276bf`), while forbidding Reference-K.
    KrustLive,
    /// Tier 2: explicitly allow live Reference-K `7.1.337` and store results permanently.
    RefKLive,
}

impl OracleTier {
    /// Returns a concise human-readable label for this tier.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Cached => "cached (Tier 0)",
            Self::KrustLive => "krust-live (Tier 1)",
            Self::RefKLive => "ref-k-live (Tier 2)",
        }
    }

    /// Enforces that live Reference-K execution is permitted under this tier.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::LiveReferenceKForbiddenInCachedMode`] under [`Self::Cached`], or
    /// [`OracleError::LiveReferenceKRequiresRefKTier`] under [`Self::KrustLive`].
    pub fn ensure_live_reference_k_allowed(self, tool: &str) -> Result<(), OracleError> {
        match self {
            Self::Cached => Err(OracleError::LiveReferenceKForbiddenInCachedMode),
            Self::KrustLive => Err(OracleError::LiveReferenceKRequiresRefKTier {
                tool: tool.to_owned(),
            }),
            Self::RefKLive => Ok(()),
        }
    }
}

/// Errors produced by snapshot loading, permanent caching, or live oracle guards.
#[derive(Debug, Error)]
pub enum OracleError {
    /// Attempted to invoke live Reference-K (`kompile`, `krun`, `kprove`, `kore-exec`) in Tier 0.
    #[error(
        "live Reference-K invocation is forbidden in cached (Tier 0) mode; pass `--tier ref-k-live` explicitly"
    )]
    LiveReferenceKForbiddenInCachedMode,
    /// Attempted to invoke live Reference-K while running in Tier 1 (`krust-live`).
    #[error("live Reference-K tool `{tool}` requires `--tier ref-k-live` (not `krust-live`)")]
    LiveReferenceKRequiresRefKTier {
        /// Reference-K tool name that was blocked.
        tool: String,
    },
    /// Corpus directory does not exist or is not a directory.
    #[error("corpus directory does not exist: {}", path.display())]
    MissingCorpusDirectory {
        /// Path that failed validation.
        path: PathBuf,
    },
    /// Underlying filesystem I/O error.
    #[error("oracle I/O error at {}: {source}", path.display())]
    Io {
        /// File or directory path involved in the error.
        path: PathBuf,
        /// Underlying I/O error.
        source: std::io::Error,
    },
    /// Failed to parse JSON metadata, snapshot, or cache entry.
    #[error("oracle JSON error in {}: {source}", path.display())]
    JsonParse {
        /// Path to the malformed JSON file.
        path: PathBuf,
        /// Underlying JSON error.
        source: serde_json::Error,
    },
    /// Failed to serialize oracle output to JSON.
    #[error("oracle JSON serialization error: {0}")]
    JsonSerialize(#[from] serde_json::Error),
    /// Failed to parse TOML pin metadata or `kink.lock`.
    #[error("oracle TOML error in {}: {source}", path.display())]
    TomlParse {
        /// Path to the malformed TOML file.
        path: PathBuf,
        /// Underlying TOML deserialization error.
        source: toml::de::Error,
    },
    /// Stored permanent cache entry failed BLAKE3 integrity verification.
    #[error(
        "permanent cache checksum mismatch for key `{key}`: expected {expected}, computed {actual}"
    )]
    CacheChecksumMismatch {
        /// Hex cache key digest.
        key: String,
        /// Digest recorded inside the cache file.
        expected: String,
        /// Digest recomputed from payload fields.
        actual: String,
    },
    /// Stored permanent cache entry is structurally corrupted.
    #[error("corrupted cache entry at {}: {reason}", path.display())]
    CacheCorrupted {
        /// Path to the corrupted cache entry.
        path: PathBuf,
        /// Description of the structural corruption.
        reason: String,
    },
    /// Frozen `definition.kore` file digest did not match the expected BLAKE3 digest.
    #[error(
        "frozen definition digest mismatch at {}: expected {expected}, got {actual}",
        path.display()
    )]
    FrozenDefinitionMismatch {
        /// Path to the frozen `definition.kore` file.
        path: PathBuf,
        /// Expected BLAKE3 hex digest.
        expected: String,
        /// Observed BLAKE3 hex digest.
        actual: String,
    },
    /// Failed to spawn a live Reference-K subprocess in Tier 2.
    #[error("failed to spawn live Reference-K tool `{tool}` ({}): {source}", program.display())]
    LiveToolSpawnFailed {
        /// Logical tool name (for example `kompile` or `kore-exec`).
        tool: String,
        /// Executable path attempted.
        program: PathBuf,
        /// Underlying process spawn error.
        source: std::io::Error,
    },
    /// Failed to load or verify a packed `.zst` Tier-0 snapshot archive.
    #[error("packed snapshot archive error at {}: {source}", path.display())]
    SnapshotArchive {
        /// Path to the packed `.zst` snapshot archive.
        path: PathBuf,
        /// Underlying verification, decoding, or I/O error.
        source: Box<CheckError>,
    },
}

/// Aggregate summary of a single frozen answer lane directory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LaneSummary {
    /// Answer lane represented by this summary.
    pub lane: AnswerLane,
    /// Directory or archive path scanned on disk.
    pub directory: PathBuf,
    /// Total `.json` snapshot files parsed.
    pub total_files: usize,
    /// Number of `implementation-answer/v1` records.
    pub implementation_answers: usize,
    /// Number of `implementation-calls-answer/v1` records.
    pub calls_answers: usize,
    /// Number of `implementation-call/v1` transcript records.
    pub call_records: usize,
    /// Counts of terminal `end` states across parsed answers.
    pub end_counts: BTreeMap<String, usize>,
    /// Distinct implementation `identity_sha256` digests observed.
    pub identities: BTreeSet<String>,
}

/// Serializable summary of a verified packed `.zst` Tier-0 snapshot archive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackedSnapshotSummary {
    /// Path to the loaded `.zst` archive file.
    pub archive_path: PathBuf,
    /// Archive wire schema version.
    pub schema_version: u32,
    /// Verified lowercase hex `BLAKE3` integrity checksum.
    pub checksum: String,
    /// Total packed answer entries across all lanes.
    pub total_entries: usize,
    /// Distinct `request_sha256` keys indexed for constant-time lookup.
    pub unique_request_count: usize,
    /// Parsed pin metadata stored inside the archive.
    pub pins: PinBundle,
    /// Per-lane snapshot counts reconstructed from packed entries.
    pub lanes: Vec<LaneSummary>,
    /// Parsed `kink.lock` verdict summary stored inside the archive, when present.
    pub kink_lock: Option<KinkLockSummary>,
}

/// Tier-0 cached oracle supporting O(1) lookup against either a packed `.zst` [`SnapshotOracle`]
/// (`snapshots/ref-k-7.1.337.zst`) or a loose legacy corpus directory (`answers*/`).
#[derive(Clone, Debug)]
pub enum CachedOracle {
    /// Indexed constant-time oracle backed by a verified packed `.zst` archive.
    Packed {
        /// Archive path on disk.
        archive_path: PathBuf,
        /// Indexed snapshot oracle from `kayo-check`.
        oracle: Arc<SnapshotOracle>,
    },
    /// Loose JSON answer directory snapshot loaded from a legacy corpus root.
    Loose(Box<CorpusSnapshot>),
}

impl CachedOracle {
    /// Loads and `BLAKE3`-verifies a packed `.zst` snapshot archive via [`SnapshotOracle::load`].
    ///
    /// # Errors
    /// Returns [`OracleError::SnapshotArchive`] if reading, decoding, or checksum verification fails.
    pub fn from_snapshot_file(path: &Path) -> Result<Self, OracleError> {
        let oracle = SnapshotOracle::load(path).map_err(|source| OracleError::SnapshotArchive {
            path: path.to_path_buf(),
            source: Box::new(source),
        })?;
        Ok(Self::Packed {
            archive_path: path.to_path_buf(),
            oracle: Arc::new(oracle),
        })
    }

    /// Wraps an already-loaded [`SnapshotOracle`] as a Tier-0 [`CachedOracle`].
    #[must_use]
    pub const fn from_snapshot_oracle(archive_path: PathBuf, oracle: Arc<SnapshotOracle>) -> Self {
        Self::Packed {
            archive_path,
            oracle,
        }
    }

    /// Opens a corpus directory in Tier-0 mode, loading loose `answers*/` lanes when present or
    /// automatically loading `snapshots/ref-k-7.1.337.zst` in migrated zero-sidecar repositories.
    ///
    /// # Errors
    /// Returns [`OracleError::MissingCorpusDirectory`] if `corpus_dir` does not exist, or snapshot
    /// loading errors if reading or verification fails.
    pub fn from_corpus_dir(corpus_dir: &Path) -> Result<Self, OracleError> {
        if !corpus_dir.is_dir() {
            return Err(OracleError::MissingCorpusDirectory {
                path: corpus_dir.to_path_buf(),
            });
        }

        let has_loose_lanes = AnswerLane::ALL
            .iter()
            .any(|lane| corpus_dir.join(lane.directory_name()).is_dir());
        if has_loose_lanes {
            return Ok(Self::Loose(Box::new(CorpusSnapshot::load(corpus_dir)?)));
        }

        let packed_path = corpus_dir.join(DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH);
        if packed_path.is_file() {
            return Self::from_snapshot_file(&packed_path);
        }

        Ok(Self::Loose(Box::new(CorpusSnapshot::load(corpus_dir)?)))
    }

    /// Returns the underlying [`SnapshotOracle`] when backed by a packed `.zst` archive.
    #[must_use]
    pub const fn snapshot_oracle(&self) -> Option<&Arc<SnapshotOracle>> {
        match self {
            Self::Packed { oracle, .. } => Some(oracle),
            Self::Loose(_) => None,
        }
    }

    /// Performs O(1) lookup of all frozen answers matching `request_sha256` across loaded lanes.
    #[must_use]
    pub fn lookup_by_request(&self, request_sha256: &str) -> Vec<IndexedAnswer> {
        match self {
            Self::Packed { oracle, .. } => oracle
                .lookup_request(request_sha256)
                .into_iter()
                .map(entry_to_indexed_answer)
                .collect(),
            Self::Loose(snapshot) => snapshot.lookup_by_request(request_sha256).to_vec(),
        }
    }

    /// Resolves `key` first as `request_sha256` and then as `file_stem`, optionally pinned to `lane`.
    #[must_use]
    pub fn resolve(&self, key: &str, lane: Option<AnswerLane>) -> Option<IndexedAnswer> {
        match self {
            Self::Packed { oracle, .. } => oracle.resolve(key, lane).map(entry_to_indexed_answer),
            Self::Loose(snapshot) => {
                if let Some(found) = snapshot
                    .lookup_by_request(key)
                    .iter()
                    .find(|ans| lane.is_none_or(|required| ans.lane == required))
                {
                    return Some(found.clone());
                }
                snapshot
                    .answers_by_request
                    .values()
                    .flatten()
                    .find(|ans| {
                        ans.file_stem == key && lane.is_none_or(|required| ans.lane == required)
                    })
                    .cloned()
            }
        }
    }

    /// Returns a [`PackedSnapshotSummary`] when backed by a packed `.zst` archive.
    #[must_use]
    pub fn packed_summary(&self) -> Option<PackedSnapshotSummary> {
        match self {
            Self::Packed {
                archive_path,
                oracle,
            } => Some(summarize_packed_snapshot(archive_path, oracle)),
            Self::Loose(_) => None,
        }
    }

    /// Returns a [`CorpusSnapshotSummary`] when backed by a loose legacy corpus directory.
    #[must_use]
    pub fn corpus_summary(&self) -> Option<CorpusSnapshotSummary> {
        match self {
            Self::Loose(snapshot) => Some(snapshot.summary()),
            Self::Packed { .. } => None,
        }
    }
}

fn entry_to_indexed_answer(entry: &SnapshotEntry) -> IndexedAnswer {
    entry.indexed.clone().unwrap_or_else(|| IndexedAnswer {
        lane: entry.lane,
        file_stem: entry.file_stem.clone(),
        kind: AnswerRecordKind::ImplementationCall,
        request_sha256: String::new(),
        identity_sha256: String::new(),
        end_state: None,
        answer_cell: None,
        call_count: 0,
    })
}

fn summarize_archive_lanes(source_path: &Path, entries: &[SnapshotEntry]) -> Vec<LaneSummary> {
    let mut by_lane: BTreeMap<AnswerLane, LaneSummary> = BTreeMap::new();
    for entry in entries {
        let summary = by_lane
            .entry(entry.lane)
            .or_insert_with(|| LaneSummary {
                lane: entry.lane,
                directory: source_path.to_path_buf(),
                total_files: 0,
                implementation_answers: 0,
                calls_answers: 0,
                call_records: 0,
                end_counts: BTreeMap::new(),
                identities: BTreeSet::new(),
            });
        summary.total_files += 1;
        if let Some(meta) = &entry.indexed {
            match meta.kind {
                AnswerRecordKind::ImplementationAnswer => summary.implementation_answers += 1,
                AnswerRecordKind::ImplementationCallsAnswer => summary.calls_answers += 1,
                AnswerRecordKind::ImplementationCall => summary.call_records += 1,
            }
            if let Some(end) = &meta.end_state {
                *summary.end_counts.entry(end.clone()).or_insert(0) += 1;
            }
            if !meta.identity_sha256.is_empty() {
                summary.identities.insert(meta.identity_sha256.clone());
            }
        } else {
            summary.call_records += 1;
        }
    }
    by_lane.into_values().collect()
}

fn summarize_packed_snapshot(
    archive_path: &Path,
    oracle: &SnapshotOracle,
) -> PackedSnapshotSummary {
    let archive = oracle.archive();
    PackedSnapshotSummary {
        archive_path: archive_path.to_path_buf(),
        schema_version: archive.schema_version,
        checksum: archive.checksum.clone(),
        total_entries: archive.entry_count(),
        unique_request_count: oracle.unique_request_count(),
        pins: archive.pins.clone(),
        lanes: summarize_archive_lanes(archive_path, &archive.entries),
        kink_lock: archive.kink_lock.clone(),
    }
}

/// Loaded Tier-0 corpus snapshot holding pins, lane summaries, indexed answers, and `kink.lock`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorpusSnapshot {
    /// Root corpus directory scanned.
    pub corpus_dir: PathBuf,
    /// Parsed pin files (`reference-k.pin`, `llvm-direct.pin`, `krust-direct.pin`).
    pub pins: PinBundle,
    /// Per-lane summary statistics across all existing answer directories.
    pub lanes: Vec<LaneSummary>,
    /// Parsed `kink.lock` summary, when present.
    pub kink_lock: Option<KinkLockSummary>,
    /// All indexed answers keyed by `request_sha256` for Tier-0 lookup.
    pub answers_by_request: BTreeMap<String, Vec<IndexedAnswer>>,
}

/// Serializable compact summary of a [`CorpusSnapshot`] for CLI reports.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CorpusSnapshotSummary {
    /// Root corpus directory scanned.
    pub corpus_dir: PathBuf,
    /// Parsed pin metadata.
    pub pins: PinBundle,
    /// Per-lane snapshot counts.
    pub lanes: Vec<LaneSummary>,
    /// Parsed `kink.lock` verdict summary.
    pub kink_lock: Option<KinkLockSummary>,
    /// Distinct `request_sha256` entries indexed across all lanes.
    pub unique_request_count: usize,
}

impl CorpusSnapshot {
    /// Scans a corpus directory without invoking any external Reference-K or `k-rust` process.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::MissingCorpusDirectory`] if `corpus_dir` does not exist, or
    /// [`OracleError::Io`], [`OracleError::JsonParse`], or [`OracleError::TomlParse`] when a
    /// discovered file cannot be read or parsed.
    pub fn load(corpus_dir: &Path) -> Result<Self, OracleError> {
        if !corpus_dir.is_dir() {
            return Err(OracleError::MissingCorpusDirectory {
                path: corpus_dir.to_path_buf(),
            });
        }

        let pins = load_pin_bundle(corpus_dir)?;
        let mut lanes = Vec::new();
        let mut answers_by_request: BTreeMap<String, Vec<IndexedAnswer>> = BTreeMap::new();

        for lane in AnswerLane::ALL {
            let dir = corpus_dir.join(lane.directory_name());
            if dir.is_dir() {
                let (summary, indexed) = load_answer_lane(lane, &dir)?;
                lanes.push(summary);
                for entry in indexed {
                    answers_by_request
                        .entry(entry.request_sha256.clone())
                        .or_default()
                        .push(entry);
                }
            }
        }

        let lock_path = corpus_dir.join("kink.lock");
        let kink_lock = if lock_path.is_file() {
            Some(parse_kink_lock(&lock_path)?)
        } else {
            None
        };

        Ok(Self {
            corpus_dir: corpus_dir.to_path_buf(),
            pins,
            lanes,
            kink_lock,
            answers_by_request,
        })
    }

    /// Looks up all frozen answers matching `request_sha256` across loaded lanes.
    #[must_use]
    pub fn lookup_by_request(&self, request_sha256: &str) -> &[IndexedAnswer] {
        self.answers_by_request
            .get(request_sha256)
            .map_or(&[], Vec::as_slice)
    }

    /// Produces a compact serializable summary suitable for CLI reporting.
    #[must_use]
    pub fn summary(&self) -> CorpusSnapshotSummary {
        CorpusSnapshotSummary {
            corpus_dir: self.corpus_dir.clone(),
            pins: self.pins.clone(),
            lanes: self.lanes.clone(),
            kink_lock: self.kink_lock.clone(),
            unique_request_count: self.answers_by_request.len(),
        }
    }
}

/// Read-only index summary of an existing `~/.cache/k-rust/reference-outputs/v1` directory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LegacyReferenceCacheIndex {
    /// Root path of the legacy `reference-outputs/v1` cache.
    pub root: PathBuf,
    /// Number of verified `entries/<2hex>/<key>/` directories containing `manifest.sha256`.
    pub entry_count: usize,
    /// Number of direct-mode index files under `direct/<2hex>/*.json`.
    pub direct_index_count: usize,
    /// Entry count grouped by tool name from `meta.json`.
    pub tools: BTreeMap<String, usize>,
}

impl LegacyReferenceCacheIndex {
    /// Scans an optional legacy `k-rust` reference-outputs cache directory in read-only mode.
    ///
    /// Returns `Ok(None)` when `root` does not exist.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::Io`] if directory traversal fails.
    pub fn scan(root: &Path) -> Result<Option<Self>, OracleError> {
        if !root.is_dir() {
            return Ok(None);
        }

        let mut entry_count = 0_usize;
        let mut tools: BTreeMap<String, usize> = BTreeMap::new();
        let entries_root = root.join("entries");
        if entries_root.is_dir() {
            for shard in read_dir_sorted(&entries_root)? {
                if !shard.is_dir() {
                    continue;
                }
                for entry_dir in read_dir_sorted(&shard)? {
                    if !entry_dir.is_dir() || !entry_dir.join("manifest.sha256").is_file() {
                        continue;
                    }
                    entry_count += 1;
                    let meta_path = entry_dir.join("meta.json");
                    if let Ok(text) = fs::read_to_string(&meta_path)
                        && let Ok(meta) = serde_json::from_str::<LegacyCacheMeta>(&text)
                    {
                        *tools.entry(meta.tool).or_insert(0) += 1;
                    }
                }
            }
        }

        let mut direct_index_count = 0_usize;
        let direct_root = root.join("direct");
        if direct_root.is_dir() {
            for shard in read_dir_sorted(&direct_root)? {
                if !shard.is_dir() {
                    continue;
                }
                for file in read_dir_sorted(&shard)? {
                    if file.extension().and_then(|ext| ext.to_str()) == Some("json") {
                        direct_index_count += 1;
                    }
                }
            }
        }

        Ok(Some(Self {
            root: root.to_path_buf(),
            entry_count,
            direct_index_count,
            tools,
        }))
    }
}

/// Content-verified frozen `definition.kore` snapshot preventing redundant 198-second compiles.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrozenDefinitionSnapshot {
    /// Path to the frozen `definition.kore` file.
    pub path: PathBuf,
    /// Size of the file in bytes.
    pub byte_len: u64,
    /// Lowercase hex BLAKE3 digest of the file contents.
    pub blake3_digest: String,
}

impl FrozenDefinitionSnapshot {
    /// Hashes a frozen `definition.kore` file on disk using streaming BLAKE3.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::Io`] if the file cannot be opened or read.
    pub fn from_file(path: &Path) -> Result<Self, OracleError> {
        let mut file = File::open(path).map_err(|source| OracleError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        let mut hasher = blake3::Hasher::new();
        let mut buf = vec![0_u8; HASH_CHUNK_BYTES];
        let mut byte_len = 0_u64;
        loop {
            let read = file.read(&mut buf).map_err(|source| OracleError::Io {
                path: path.to_path_buf(),
                source,
            })?;
            if read == 0 {
                break;
            }
            byte_len = byte_len.saturating_add(u64::try_from(read).unwrap_or(u64::MAX));
            hasher.update(&buf[..read]);
        }
        Ok(Self {
            path: path.to_path_buf(),
            byte_len,
            blake3_digest: hasher.finalize().to_hex().to_string(),
        })
    }

    /// Verifies that the snapshot matches an expected BLAKE3 hex digest.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::FrozenDefinitionMismatch`] when the digests differ.
    pub fn verify_digest(&self, expected_hex: &str) -> Result<(), OracleError> {
        let normalized = expected_hex.trim().to_ascii_lowercase();
        if self.blake3_digest == normalized {
            Ok(())
        } else {
            Err(OracleError::FrozenDefinitionMismatch {
                path: self.path.clone(),
                expected: normalized,
                actual: self.blake3_digest.clone(),
            })
        }
    }
}

/// Content-addressed key for permanent Reference-K cache lookups.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ReferenceCacheKey {
    /// Pinned Reference-K version (for example `7.1.337`).
    pub ref_k_version: String,
    /// Reference-K tool identifier (for example `kompile`, `krun`, `kprove`, `kore-exec`).
    pub tool: String,
    /// Digest of the canonical inputs read by the tool.
    pub input_digest: String,
    /// Canonicalized argument vector.
    pub canonical_args: Vec<String>,
    /// Final BLAKE3 hex digest over all key fields.
    pub digest: String,
}

impl ReferenceCacheKey {
    /// Computes `blake3(ref_k_version || tool || input_digest || canonical_args)` with framing.
    #[must_use]
    pub fn compute(
        ref_k_version: impl Into<String>,
        tool: impl Into<String>,
        input_digest: impl Into<String>,
        canonical_args: Vec<String>,
    ) -> Self {
        let ref_k_version = ref_k_version.into();
        let tool = tool.into();
        let input_digest = input_digest.into();

        let mut hasher = blake3::Hasher::new();
        hasher.update(CACHE_KEY_DOMAIN);
        update_len_prefixed(&mut hasher, ref_k_version.as_bytes());
        update_len_prefixed(&mut hasher, tool.as_bytes());
        update_len_prefixed(&mut hasher, input_digest.as_bytes());
        let arg_count = u64::try_from(canonical_args.len()).unwrap_or(u64::MAX);
        hasher.update(&arg_count.to_le_bytes());
        for arg in &canonical_args {
            update_len_prefixed(&mut hasher, arg.as_bytes());
        }
        let digest = hasher.finalize().to_hex().to_string();

        Self {
            ref_k_version,
            tool,
            input_digest,
            canonical_args,
            digest,
        }
    }
}

/// Permanent cached result of a Reference-K tool invocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReferenceCacheEntry {
    /// Content-addressed lookup key.
    pub key: ReferenceCacheKey,
    /// Process exit status code.
    pub exit_code: i32,
    /// Captured standard output bytes.
    pub stdout: Vec<u8>,
    /// Captured standard error bytes.
    pub stderr: Vec<u8>,
    /// Unix creation timestamp in seconds (informational only; entries never expire).
    pub created_unix_secs: u64,
}

/// Permanent, no-TTL content-addressed store for pinned Reference-K outputs.
///
/// Entries are written atomically via same-directory temporary file + `rename` and verified with
/// BLAKE3 checksums on every read. Pinned `7.1.337` entries never expire.
#[derive(Clone, Debug)]
pub struct ReferenceCacheStore {
    root: PathBuf,
}

impl ReferenceCacheStore {
    /// Opens or prepares a permanent Reference-K cache store rooted at `root`.
    #[must_use]
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    /// Returns the root directory of this store.
    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Returns the on-disk path for a given cache key digest.
    #[must_use]
    pub fn entry_path(&self, key: &ReferenceCacheKey) -> PathBuf {
        let prefix = key.digest.get(..2).unwrap_or("00");
        self.root
            .join("v1")
            .join("entries")
            .join(prefix)
            .join(format!("{}.json", key.digest))
    }

    /// Atomically persists a Reference-K result with a BLAKE3 payload checksum.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::Io`] or [`OracleError::JsonSerialize`] if writing or renaming fails.
    pub fn put(&self, entry: &ReferenceCacheEntry) -> Result<PathBuf, OracleError> {
        let final_path = self.entry_path(&entry.key);
        let parent = final_path
            .parent()
            .map_or_else(|| self.root.clone(), Path::to_path_buf);
        fs::create_dir_all(&parent).map_err(|source| OracleError::Io {
            path: parent.clone(),
            source,
        })?;

        let payload_blake3 = compute_payload_checksum(
            CACHE_SCHEMA_VERSION,
            &entry.key.digest,
            entry.exit_code,
            &entry.stdout,
            &entry.stderr,
        );
        let envelope = StoredCacheEnvelope {
            schema_version: CACHE_SCHEMA_VERSION,
            permanent: true,
            created_unix_secs: entry.created_unix_secs,
            key: entry.key.clone(),
            exit_code: entry.exit_code,
            stdout_hex: encode_hex(&entry.stdout),
            stderr_hex: encode_hex(&entry.stderr),
            payload_blake3,
        };
        let encoded = serde_json::to_vec_pretty(&envelope)?;

        let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let short = entry.key.digest.get(..16).unwrap_or(entry.key.digest.as_str());
        let tmp_path = parent.join(format!(".tmp-{short}-{}-{seq}.json", std::process::id()));

        if let Err(source) = write_new_file_synced(&tmp_path, &encoded) {
            let _ = fs::remove_file(&tmp_path);
            return Err(OracleError::Io {
                path: tmp_path,
                source,
            });
        }

        if let Err(source) = fs::rename(&tmp_path, &final_path) {
            let _ = fs::remove_file(&tmp_path);
            return Err(OracleError::Io {
                path: final_path,
                source,
            });
        }

        Ok(final_path)
    }

    /// Reads and verifies a cached entry without applying any TTL expiration.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::Io`] on filesystem failure, [`OracleError::JsonParse`] on malformed
    /// JSON, [`OracleError::CacheCorrupted`] on schema/key/hex corruption, or
    /// [`OracleError::CacheChecksumMismatch`] if the stored BLAKE3 checksum does not match.
    pub fn get(&self, key: &ReferenceCacheKey) -> Result<Option<ReferenceCacheEntry>, OracleError> {
        let path = self.entry_path(key);
        if !path.is_file() {
            return Ok(None);
        }

        let text = fs::read_to_string(&path).map_err(|source| OracleError::Io {
            path: path.clone(),
            source,
        })?;
        let envelope: StoredCacheEnvelope =
            serde_json::from_str(&text).map_err(|source| OracleError::JsonParse {
                path: path.clone(),
                source,
            })?;

        if envelope.schema_version != CACHE_SCHEMA_VERSION {
            return Err(OracleError::CacheCorrupted {
                path,
                reason: format!("unsupported schema version {}", envelope.schema_version),
            });
        }
        if envelope.key.digest != key.digest {
            return Err(OracleError::CacheCorrupted {
                path,
                reason: format!(
                    "stored key digest `{}` does not match lookup key `{}`",
                    envelope.key.digest, key.digest
                ),
            });
        }
        let stdout = decode_hex(&envelope.stdout_hex).ok_or_else(|| OracleError::CacheCorrupted {
            path: path.clone(),
            reason: "invalid hex encoding in `stdout_hex`".to_owned(),
        })?;
        let stderr = decode_hex(&envelope.stderr_hex).ok_or_else(|| OracleError::CacheCorrupted {
            path,
            reason: "invalid hex encoding in `stderr_hex`".to_owned(),
        })?;

        let actual_checksum = compute_payload_checksum(
            envelope.schema_version,
            &envelope.key.digest,
            envelope.exit_code,
            &stdout,
            &stderr,
        );
        if actual_checksum != envelope.payload_blake3 {
            return Err(OracleError::CacheChecksumMismatch {
                key: key.digest.clone(),
                expected: envelope.payload_blake3,
                actual: actual_checksum,
            });
        }

        Ok(Some(ReferenceCacheEntry {
            key: envelope.key,
            exit_code: envelope.exit_code,
            stdout,
            stderr,
            created_unix_secs: envelope.created_unix_secs,
        }))
    }

    /// Counts persisted permanent cache entries on disk.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::Io`] if directory traversal fails.
    pub fn count_entries(&self) -> Result<usize, OracleError> {
        let entries_root = self.root.join("v1").join("entries");
        if !entries_root.is_dir() {
            return Ok(0);
        }
        let mut count = 0_usize;
        for shard in read_dir_sorted(&entries_root)? {
            if !shard.is_dir() {
                continue;
            }
            for entry in read_dir_sorted(&shard)? {
                let is_temp = entry
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with(".tmp-"));
                if !is_temp && entry.extension().and_then(|ext| ext.to_str()) == Some("json") {
                    count += 1;
                }
            }
        }
        Ok(count)
    }
}

/// Request describing a single Reference-K tool invocation routed through [`OracleSession`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReferenceKRequest {
    /// Pinned Reference-K version (for example `7.1.337`).
    pub ref_k_version: String,
    /// Tool identifier (`kompile`, `krun`, `kprove`, `kore-exec`).
    pub tool: String,
    /// Executable path to invoke only if Tier 2 (`ref-k-live`) is explicitly active.
    pub program: PathBuf,
    /// Input content digest.
    pub input_digest: String,
    /// Canonicalized argument vector.
    pub canonical_args: Vec<String>,
}

/// Source that satisfied an oracle invocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum OutcomeSource {
    /// Returned directly from the permanent no-TTL cache without running Reference-K.
    PermanentCache,
    /// Computed live by Reference-K under explicit Tier 2 (`ref-k-live`) and cached permanently.
    LiveRefK,
}

impl OutcomeSource {
    /// Returns a concise human-readable label for this outcome source.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::PermanentCache => "permanent-cache",
            Self::LiveRefK => "live-ref-k",
        }
    }
}

/// Result returned by [`OracleSession::run_reference_k`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReferenceKOutcome {
    /// Whether the result came from the permanent cache or a Tier 2 live execution.
    pub source: OutcomeSource,
    /// Cached or freshly recorded Reference-K result.
    pub entry: ReferenceCacheEntry,
}

/// Serializable invocation summary included in [`OracleReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InvocationSummary {
    /// Logical tool name requested.
    pub tool: String,
    /// Computed BLAKE3 cache key digest.
    pub cache_key: String,
    /// Source that satisfied the request.
    pub source: OutcomeSource,
    /// Process exit status code.
    pub exit_code: i32,
    /// Byte length of captured standard output.
    pub stdout_bytes: usize,
    /// Byte length of captured standard error.
    pub stderr_bytes: usize,
}

/// Stateful oracle session combining tier enforcement with permanent Reference-K caching.
#[derive(Clone, Debug)]
pub struct OracleSession {
    tier: OracleTier,
    cache: ReferenceCacheStore,
}

impl OracleSession {
    /// Creates an oracle session enforcing `tier` and backed by `cache`.
    #[must_use]
    pub const fn new(tier: OracleTier, cache: ReferenceCacheStore) -> Self {
        Self { tier, cache }
    }

    /// Resolves a Reference-K invocation from the permanent cache, or invokes live only in Tier 2.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::LiveReferenceKForbiddenInCachedMode`] on a cache miss in Tier 0,
    /// [`OracleError::LiveReferenceKRequiresRefKTier`] on a cache miss in Tier 1,
    /// [`OracleError::LiveToolSpawnFailed`] if spawning the Tier 2 tool fails, or cache I/O and
    /// integrity errors.
    pub fn run_reference_k(
        &self,
        request: &ReferenceKRequest,
    ) -> Result<ReferenceKOutcome, OracleError> {
        let key = ReferenceCacheKey::compute(
            request.ref_k_version.clone(),
            request.tool.clone(),
            request.input_digest.clone(),
            request.canonical_args.clone(),
        );

        if let Some(cached) = self.cache.get(&key)? {
            return Ok(ReferenceKOutcome {
                source: OutcomeSource::PermanentCache,
                entry: cached,
            });
        }

        self.tier.ensure_live_reference_k_allowed(&request.tool)?;

        let output = Command::new(&request.program)
            .args(&request.canonical_args)
            .output()
            .map_err(|source| OracleError::LiveToolSpawnFailed {
                tool: request.tool.clone(),
                program: request.program.clone(),
                source,
            })?;

        let entry = ReferenceCacheEntry {
            key,
            exit_code: output.status.code().unwrap_or(-1),
            stdout: output.stdout,
            stderr: output.stderr,
            created_unix_secs: current_unix_secs(),
        };
        let _ = self.cache.put(&entry)?;

        Ok(ReferenceKOutcome {
            source: OutcomeSource::LiveRefK,
            entry,
        })
    }
}

/// Top-level structured report produced by `kayo oracle`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OracleReport {
    /// Active oracle tier.
    pub tier: OracleTier,
    /// Loaded loose corpus snapshot summary, when `--corpus` scanned loose answer directories.
    pub corpus: Option<CorpusSnapshotSummary>,
    /// Loaded packed `.zst` snapshot archive summary, when `--snapshot` or a migrated corpus archive was loaded.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub snapshot: Option<PackedSnapshotSummary>,
    /// Permanent Reference-K cache directory.
    pub permanent_cache_dir: PathBuf,
    /// Number of persisted permanent cache entries.
    pub permanent_cache_entries: usize,
    /// Read-only index summary of the legacy `k-rust` reference-outputs cache, when found.
    pub legacy_cache: Option<LegacyReferenceCacheIndex>,
    /// Verified frozen `definition.kore` snapshot, when supplied.
    pub frozen_definition: Option<FrozenDefinitionSnapshot>,
    /// Optional single-tool invocation summary.
    pub invocation: Option<InvocationSummary>,
    /// Frozen answers matched when `--request <sha256>` is queried against `--corpus` or `--snapshot`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub matched_answers: Vec<IndexedAnswer>,
}

impl OracleReport {
    /// Renders this report as pretty-printed JSON.
    ///
    /// # Errors
    ///
    /// Returns [`OracleError::JsonSerialize`] if serialization fails.
    pub fn render_json(&self) -> Result<String, OracleError> {
        Ok(serde_json::to_string_pretty(self)?)
    }

    /// Renders this report as clean aligned Markdown.
    #[must_use]
    pub fn render_markdown(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "# Kayo Differential Oracle Report\n");
        let _ = writeln!(out, "- Tier: `{}`", self.tier.label());
        let _ = writeln!(
            out,
            "- Permanent cache: `{}` ({} entries, no TTL)",
            self.permanent_cache_dir.display(),
            self.permanent_cache_entries
        );

        if let Some(legacy) = &self.legacy_cache {
            let _ = writeln!(
                out,
                "- Legacy k-rust cache: `{}` ({} entries, {} direct index files)",
                legacy.root.display(),
                legacy.entry_count,
                legacy.direct_index_count
            );
        }

        if let Some(def) = &self.frozen_definition {
            let _ = writeln!(
                out,
                "- Frozen definition: `{}` ({} bytes, blake3 `{}`)",
                def.path.display(),
                def.byte_len,
                def.blake3_digest
            );
        }

        if let Some(inv) = &self.invocation {
            let _ = writeln!(
                out,
                "- Invocation: `{}` via `{}` (exit {}, stdout {} B, stderr {} B, key `{}`)",
                inv.tool,
                inv.source.label(),
                inv.exit_code,
                inv.stdout_bytes,
                inv.stderr_bytes,
                inv.cache_key.get(..16).unwrap_or(inv.cache_key.as_str())
            );
        }

        if let Some(corpus) = &self.corpus {
            render_corpus_markdown(&mut out, corpus);
        }

        if let Some(snapshot) = &self.snapshot {
            render_packed_snapshot_markdown(&mut out, snapshot);
        }

        if !self.matched_answers.is_empty() {
            let _ = writeln!(out, "\n## Matched Frozen Answers\n");
            for answer in &self.matched_answers {
                let end = answer.end_state.as_deref().unwrap_or("n/a");
                let _ = writeln!(
                    out,
                    "- `{}` (`{}`): end=`{end}`, calls={}",
                    answer.lane.directory_name(),
                    answer.file_stem,
                    answer.call_count
                );
            }
        }

        out
    }
}

fn render_corpus_markdown(out: &mut String, corpus: &CorpusSnapshotSummary) {
    let _ = writeln!(
        out,
        "\n## Corpus Snapshot (`{}`)\n",
        corpus.corpus_dir.display()
    );
    let _ = writeln!(
        out,
        "- Unique indexed requests: {}",
        corpus.unique_request_count
    );
    render_pins_lanes_and_lock(out, &corpus.pins, &corpus.lanes, corpus.kink_lock.as_ref());
}

fn render_packed_snapshot_markdown(out: &mut String, snapshot: &PackedSnapshotSummary) {
    let _ = writeln!(
        out,
        "\n## Packed Snapshot Archive (`{}`)\n",
        snapshot.archive_path.display()
    );
    let _ = writeln!(out, "- Schema version: {}", snapshot.schema_version);
    let _ = writeln!(
        out,
        "- Verified BLAKE3 checksum: `{}`",
        snapshot
            .checksum
            .get(..16)
            .unwrap_or(snapshot.checksum.as_str())
    );
    let _ = writeln!(out, "- Packed entries: {}", snapshot.total_entries);
    let _ = writeln!(
        out,
        "- Unique indexed requests: {}",
        snapshot.unique_request_count
    );
    render_pins_lanes_and_lock(
        out,
        &snapshot.pins,
        &snapshot.lanes,
        snapshot.kink_lock.as_ref(),
    );
}

fn render_pins_lanes_and_lock(
    out: &mut String,
    pins: &PinBundle,
    lanes: &[LaneSummary],
    kink_lock: Option<&KinkLockSummary>,
) {
    if let Some(pin) = &pins.reference_k {
        let _ = writeln!(out, "- Reference-K pin: `{}` (`{}`)", pin.version, pin.pin);
    }
    if let Some(pin) = &pins.llvm_direct {
        let _ = writeln!(
            out,
            "- LLVM direct pin: K `{}` / llvm-backend `{}`",
            pin.version, pin.llvm_backend
        );
    }
    if let Some(pin) = &pins.krust_direct {
        let short_commit = pin
            .source_commit
            .get(..12)
            .unwrap_or(pin.source_commit.as_str());
        let _ = writeln!(
            out,
            "- k-rust direct pin: `{}` commit `{short_commit}` (z3 `{}`, {})",
            pin.crate_name, pin.z3, pin.z3_link
        );
    }

    if !lanes.is_empty() {
        let _ = writeln!(
            out,
            "\n| Lane | Files | Answers | Calls-Answers | Call Logs | Identities |"
        );
        let _ = writeln!(
            out,
            "| ---- | ----- | ------- | ------------- | --------- | ---------- |"
        );
        for lane in lanes {
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} | {} | {} |",
                lane.lane.label(),
                lane.total_files,
                lane.implementation_answers,
                lane.calls_answers,
                lane.call_records,
                lane.identities.len()
            );
        }
    }

    if let Some(lock) = kink_lock {
        let _ = writeln!(out, "\n### Locked Verdicts (`kink.lock`)\n");
        let _ = writeln!(out, "- Schema: `{}`", lock.schema);
        let _ = writeln!(out, "- Mutations: {}", lock.mutation_count);
        let _ = writeln!(
            out,
            "- Compared programs: {} ({} verdicts across {} views)",
            lock.unique_compared_programs,
            lock.compare_verdict_count,
            lock.compare_views.len()
        );
        let _ = writeln!(out, "- Open rule obligations: {}", lock.coverage_open_rules);
        for view in &lock.compare_views {
            let _ = writeln!(
                out,
                "- View `{}` / `{}`: {}/{} agreeing",
                view.implementation, view.view, view.agreeing, view.compared
            );
        }
    }
}

/// Resolves the default permanent Reference-K cache directory for Kayo.
#[must_use]
pub fn default_reference_cache_dir() -> PathBuf {
    if let Some(explicit) = std::env::var_os("KAYO_REFERENCE_CACHE_DIR")
        && !explicit.is_empty()
    {
        return PathBuf::from(explicit);
    }
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return PathBuf::from(xdg).join("kayo").join("reference-k");
    }
    if let Some(home) = std::env::var_os("HOME")
        && !home.is_empty()
    {
        return PathBuf::from(home)
            .join(".cache")
            .join("kayo")
            .join("reference-k");
    }
    PathBuf::from(".kayo-reference-cache")
}

/// Resolves the default read-only path to an existing `k-rust` `reference-outputs/v1` cache.
#[must_use]
pub fn default_legacy_krust_cache_dir() -> Option<PathBuf> {
    if let Some(explicit) = std::env::var_os("REFERENCE_CACHE_DIR")
        && !explicit.is_empty()
    {
        return Some(PathBuf::from(explicit));
    }
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return Some(
            PathBuf::from(xdg)
                .join("k-rust")
                .join("reference-outputs")
                .join("v1"),
        );
    }
    std::env::var_os("HOME")
        .filter(|h| !h.is_empty())
        .map(|home| {
            PathBuf::from(home)
                .join(".cache")
                .join("k-rust")
                .join("reference-outputs")
                .join("v1")
        })
}

#[derive(Deserialize)]
struct RawAnswerEnvelope {
    version: String,
    #[serde(default)]
    identity_sha256: String,
    #[serde(default)]
    request_sha256: String,
    answer: Option<serde_json::Value>,
    #[serde(default)]
    calls: Vec<String>,
}

#[derive(Deserialize)]
struct StructuredAnswerPayload {
    end: Option<String>,
    #[serde(default)]
    cells: BTreeMap<String, serde_json::Value>,
}

#[derive(Deserialize)]
struct RawKinkLock {
    schema: String,
    run: Option<RawKinkLockRun>,
    coverage: Option<RawKinkLockCoverage>,
    compare: Option<RawKinkLockCompare>,
}

#[derive(Deserialize)]
struct RawKinkLockRun {
    profile: Option<String>,
    #[serde(default)]
    mutation: Vec<RawKinkLockMutation>,
    #[serde(default)]
    projection: Vec<ProjectionSummary>,
}

#[derive(Deserialize)]
struct RawKinkLockMutation {
    status: String,
}

#[derive(Deserialize)]
struct RawKinkLockCoverage {
    rules: Option<RawKinkLockCoverageRules>,
}

#[derive(Deserialize)]
struct RawKinkLockCoverageRules {
    #[serde(default)]
    open: Vec<String>,
}

#[derive(Deserialize)]
struct RawKinkLockCompare {
    profile: Option<String>,
    #[serde(default)]
    verdict: Vec<RawKinkLockCompareVerdict>,
    #[serde(default)]
    view: Vec<CompareViewSummary>,
}

#[derive(Deserialize)]
struct RawKinkLockCompareVerdict {
    program: String,
    verdict: String,
}

#[derive(Deserialize)]
struct LegacyCacheMeta {
    #[serde(default)]
    tool: String,
}

#[derive(Serialize, Deserialize)]
struct StoredCacheEnvelope {
    schema_version: u32,
    permanent: bool,
    created_unix_secs: u64,
    key: ReferenceCacheKey,
    exit_code: i32,
    stdout_hex: String,
    stderr_hex: String,
    payload_blake3: String,
}

fn load_pin_bundle(corpus_dir: &Path) -> Result<PinBundle, OracleError> {
    Ok(PinBundle {
        reference_k: read_optional_toml(&corpus_dir.join("reference-k.pin"))?,
        llvm_direct: read_optional_toml(&corpus_dir.join("llvm-direct.pin"))?,
        krust_direct: read_optional_toml(&corpus_dir.join("krust-direct.pin"))?,
    })
}

fn read_optional_toml<T>(path: &Path) -> Result<Option<T>, OracleError>
where
    T: for<'de> Deserialize<'de>,
{
    if !path.is_file() {
        return Ok(None);
    }
    let text = fs::read_to_string(path).map_err(|source| OracleError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let parsed = toml::from_str(&text).map_err(|source| OracleError::TomlParse {
        path: path.to_path_buf(),
        source,
    })?;
    Ok(Some(parsed))
}

fn load_answer_lane(
    lane: AnswerLane,
    dir: &Path,
) -> Result<(LaneSummary, Vec<IndexedAnswer>), OracleError> {
    let mut total_files = 0_usize;
    let mut implementation_answers = 0_usize;
    let mut calls_answers = 0_usize;
    let mut call_records = 0_usize;
    let mut end_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut identities: BTreeSet<String> = BTreeSet::new();
    let mut indexed = Vec::new();

    for path in read_dir_sorted(dir)? {
        if path.extension().and_then(|ext| ext.to_str()) != Some("json") {
            continue;
        }
        total_files += 1;
        let text = fs::read_to_string(&path).map_err(|source| OracleError::Io {
            path: path.clone(),
            source,
        })?;
        let raw: RawAnswerEnvelope =
            serde_json::from_str(&text).map_err(|source| OracleError::JsonParse {
                path: path.clone(),
                source,
            })?;

        if !raw.identity_sha256.is_empty() {
            identities.insert(raw.identity_sha256.clone());
        }

        let file_stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or_default()
            .to_owned();

        let (kind, end_state, answer_cell, call_count) = match raw.version.as_str() {
            "kink-flow/implementation-answer/v1" => {
                implementation_answers += 1;
                let (end, cell) = extract_answer_fields(raw.answer.as_ref());
                (AnswerRecordKind::ImplementationAnswer, end, cell, 0)
            }
            "kink-flow/implementation-calls-answer/v1" => {
                calls_answers += 1;
                let (end, cell) = extract_answer_fields(raw.answer.as_ref());
                (
                    AnswerRecordKind::ImplementationCallsAnswer,
                    end,
                    cell,
                    raw.calls.len(),
                )
            }
            _ => {
                call_records += 1;
                (AnswerRecordKind::ImplementationCall, None, None, 0)
            }
        };

        if let Some(end) = &end_state {
            *end_counts.entry(end.clone()).or_insert(0) += 1;
        }

        indexed.push(IndexedAnswer {
            lane,
            file_stem,
            kind,
            request_sha256: raw.request_sha256,
            identity_sha256: raw.identity_sha256,
            end_state,
            answer_cell,
            call_count,
        });
    }

    let summary = LaneSummary {
        lane,
        directory: dir.to_path_buf(),
        total_files,
        implementation_answers,
        calls_answers,
        call_records,
        end_counts,
        identities,
    };
    Ok((summary, indexed))
}

fn extract_answer_fields(value: Option<&serde_json::Value>) -> (Option<String>, Option<String>) {
    let Some(val) = value else {
        return (None, None);
    };
    let parsed: Option<StructuredAnswerPayload> = match val {
        serde_json::Value::String(inner) => serde_json::from_str(inner.trim()).ok(),
        serde_json::Value::Object(_) => serde_json::from_value(val.clone()).ok(),
        _ => None,
    };
    let Some(payload) = parsed else {
        return (None, None);
    };
    let answer_cell = payload
        .cells
        .get("answer")
        .and_then(serde_json::Value::as_str)
        .map(str::to_owned);
    (payload.end, answer_cell)
}

fn parse_kink_lock(path: &Path) -> Result<KinkLockSummary, OracleError> {
    let text = fs::read_to_string(path).map_err(|source| OracleError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let raw: RawKinkLock = toml::from_str(&text).map_err(|source| OracleError::TomlParse {
        path: path.to_path_buf(),
        source,
    })?;

    let mut mutation_verdicts: BTreeMap<String, usize> = BTreeMap::new();
    let (run_profile, mutation_count, run_projections) = if let Some(run) = raw.run {
        for mutation in &run.mutation {
            *mutation_verdicts.entry(mutation.status.clone()).or_insert(0) += 1;
        }
        (run.profile, run.mutation.len(), run.projection)
    } else {
        (None, 0, Vec::new())
    };

    let mut compare_verdicts_by_status: BTreeMap<String, usize> = BTreeMap::new();
    let mut unique_programs: BTreeSet<String> = BTreeSet::new();
    let (compare_profile, compare_verdict_count, compare_views) =
        if let Some(compare) = raw.compare {
            for verdict in &compare.verdict {
                unique_programs.insert(verdict.program.clone());
                *compare_verdicts_by_status
                    .entry(verdict.verdict.clone())
                    .or_insert(0) += 1;
            }
            (compare.profile, compare.verdict.len(), compare.view)
        } else {
            (None, 0, Vec::new())
        };

    let coverage_open_rules = raw
        .coverage
        .and_then(|cov| cov.rules)
        .map_or(0, |rules| rules.open.len());

    Ok(KinkLockSummary {
        schema: raw.schema,
        run_profile,
        mutation_count,
        mutation_verdicts,
        run_projections,
        compare_profile,
        unique_compared_programs: unique_programs.len(),
        compare_verdict_count,
        compare_verdicts_by_status,
        compare_views,
        coverage_open_rules,
    })
}

fn read_dir_sorted(dir: &Path) -> Result<Vec<PathBuf>, OracleError> {
    let entries = fs::read_dir(dir).map_err(|source| OracleError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    let mut paths = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|source| OracleError::Io {
            path: dir.to_path_buf(),
            source,
        })?;
        paths.push(entry.path());
    }
    paths.sort();
    Ok(paths)
}

fn compute_payload_checksum(
    schema_version: u32,
    key_digest: &str,
    exit_code: i32,
    stdout: &[u8],
    stderr: &[u8],
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CACHE_PAYLOAD_DOMAIN);
    hasher.update(&schema_version.to_le_bytes());
    update_len_prefixed(&mut hasher, key_digest.as_bytes());
    hasher.update(&exit_code.to_le_bytes());
    update_len_prefixed(&mut hasher, stdout);
    update_len_prefixed(&mut hasher, stderr);
    hasher.finalize().to_hex().to_string()
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

fn decode_hex(hex: &str) -> Option<Vec<u8>> {
    let bytes = hex.as_bytes();
    if !bytes.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

const fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

fn write_new_file_synced(path: &Path, bytes: &[u8]) -> Result<(), std::io::Error> {
    let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(())
}

fn current_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |dur| dur.as_secs())
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use tempfile::TempDir;

    use super::{
        AnswerLane, AnswerRecordKind, CachedOracle, CorpusSnapshot,
        DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH, FrozenDefinitionSnapshot, LegacyReferenceCacheIndex,
        OracleError, OracleSession, OracleTier, OutcomeSource, ReferenceCacheEntry,
        ReferenceCacheKey, ReferenceCacheStore, ReferenceKRequest, SnapshotArchive,
    };

    fn write_sample_corpus_fixture(root: &std::path::Path) {
        fs::write(
            root.join("reference-k.pin"),
            "version = \"7.1.337\"\nstore = \"/nix/store/ref-k\"\npin = \"k-7.1.337-4a46d1231473\"\n",
        )
        .expect("write reference-k.pin");
        fs::write(
            root.join("llvm-direct.pin"),
            "version = \"7.1.337\"\nstore = \"/nix/store/ref-k\"\nllvm_backend = \"0.1.140\"\n",
        )
        .expect("write llvm-direct.pin");
        fs::write(
            root.join("krust-direct.pin"),
            "crate = \"k-rust-napi\"\nsource_commit = \"39e3e276bf00\"\nprofile = \"release\"\nbuild_route = \"nix\"\nfeatures = [\"z3-inference\"]\ndefault_features = false\nz3 = \"5.3.3\"\nz3_link = \"static\"\nz3_store = \"/nix/store/z3\"\n",
        )
        .expect("write krust-direct.pin");

        fs::create_dir_all(root.join("answers")).expect("mkdir answers");
        fs::write(
            root.join("answers/a1.json"),
            r#"{"answer":"{\"end\":\"final\",\"cells\":{\"answer\":\"done()\"},\"readings\":[]}\n","command":["bun","adapters/reference-k-kore-k.mts"],"identity_sha256":"id-ref","protocol":"kink-implementation/6","request_sha256":"req-001","version":"kink-flow/implementation-answer/v1"}"#,
        )
        .expect("write answers/a1.json");

        fs::create_dir_all(root.join("answers-l2")).expect("mkdir answers-l2");
        fs::write(
            root.join("answers-l2/c1.json"),
            r#"{"earlier_sha256":[],"identity_sha256":"id-l2","protocol":"kink-implementation-calls/1","raw":{"exit":0,"output":"ok","stderr":""},"request_sha256":"req-002","session_sha256":"sess-1","version":"kink-flow/implementation-call/v1"}"#,
        )
        .expect("write answers-l2/c1.json");
        fs::write(
            root.join("answers-l2/c2.json"),
            r#"{"answer":{"end":"could-not-apply","reason":"backend-refused"},"calls":["c1"],"identity_sha256":"id-l2","protocol":"kink-implementation-calls/1","request_sha256":"req-002","version":"kink-flow/implementation-calls-answer/v1"}"#,
        )
        .expect("write answers-l2/c2.json");

        fs::create_dir_all(root.join("answers-llvm")).expect("mkdir answers-llvm");
        fs::write(
            root.join("answers-llvm/l1.json"),
            r#"{"answer":{"end":"final","cells":{"answer":"done(3)"},"readings":[]},"calls":["x1","x2"],"identity_sha256":"id-llvm","protocol":"kink-implementation-calls/1","request_sha256":"req-003","version":"kink-flow/implementation-calls-answer/v1"}"#,
        )
        .expect("write answers-llvm/l1.json");

        fs::create_dir_all(root.join("answers-krust")).expect("mkdir answers-krust");
        fs::write(
            root.join("answers-krust/k1.json"),
            r#"{"answer":"{\"end\":\"rejected\",\"message\":\"bad dv\",\"readings\":[]}\n","command":["bash","adapters/krust-direct-capped.sh"],"identity_sha256":"id-krust","protocol":"kink-implementation/6","request_sha256":"req-001","version":"kink-flow/implementation-answer/v1"}"#,
        )
        .expect("write answers-krust/k1.json");

        fs::write(
            root.join("kink.lock"),
            "schema = \"kink-flow-verdicts\"\n\
[run]\nprofile = \"no-z3\"\nwork_factor = 4\n\
[[run.mutation]]\nid = \"m-1\"\nstatus = \"killed\"\nkiller = \"texts/t1/kore-k.toml\"\n\
[[run.mutation]]\nid = \"m-2\"\nstatus = \"survived\"\n\
[[run.projection]]\nname = \"answer\"\nkilled = 1\nsurvivors = 1\n\
[coverage.rules]\nopen = [\"rule:kore.k:10\", \"rule:kore.k:20\"]\n\
[compare]\nprofile = \"no-z3\"\n\
[[compare.verdict]]\nimplementation = \"reference-k-kore-k\"\nprogram = \"texts/t1/kore-k.toml\"\nview = \"answer\"\nrequired = true\nverdict = \"equal\"\n\
[[compare.verdict]]\nimplementation = \"reference-k-kore-k\"\nprogram = \"texts/t1/kore-k.toml\"\nview = \"kore-text\"\nrequired = true\nverdict = \"equal\"\n\
[[compare.view]]\nimplementation = \"reference-k-kore-k\"\nview = \"answer\"\nrequired = true\ncompared = 1\nagreeing = 1\n",
        )
        .expect("write kink.lock");
    }

    #[test]
    fn tier0_loader_parses_real_answer_formats_pins_and_kink_lock() {
        let dir = TempDir::new().expect("temp dir");
        let root = dir.path();
        write_sample_corpus_fixture(root);

        let snapshot = CorpusSnapshot::load(root).expect("load snapshot");
        assert_eq!(
            snapshot.pins.reference_k.as_ref().map(|p| p.version.as_str()),
            Some("7.1.337")
        );
        assert_eq!(
            snapshot
                .pins
                .llvm_direct
                .as_ref()
                .map(|p| p.llvm_backend.as_str()),
            Some("0.1.140")
        );
        assert_eq!(
            snapshot
                .pins
                .krust_direct
                .as_ref()
                .map(|p| p.z3.as_str()),
            Some("5.3.3")
        );

        assert_eq!(snapshot.lanes.len(), 4);
        assert_eq!(snapshot.lanes[0].lane, AnswerLane::ReferenceKHaskell);
        assert_eq!(snapshot.lanes[0].implementation_answers, 1);
        assert_eq!(snapshot.lanes[1].lane, AnswerLane::ReferenceKL2);
        assert_eq!(snapshot.lanes[1].call_records, 1);
        assert_eq!(snapshot.lanes[1].calls_answers, 1);
        assert_eq!(snapshot.lanes[2].lane, AnswerLane::ReferenceKLlvm);
        assert_eq!(snapshot.lanes[2].calls_answers, 1);
        assert_eq!(snapshot.lanes[3].lane, AnswerLane::KrustDirect);
        assert_eq!(snapshot.lanes[3].implementation_answers, 1);

        let req_001 = snapshot.lookup_by_request("req-001");
        assert_eq!(req_001.len(), 2);
        assert_eq!(req_001[0].kind, AnswerRecordKind::ImplementationAnswer);
        assert_eq!(req_001[0].answer_cell.as_deref(), Some("done()"));
        assert_eq!(req_001[1].end_state.as_deref(), Some("rejected"));

        let lock = snapshot.kink_lock.expect("parsed kink.lock");
        assert_eq!(lock.schema, "kink-flow-verdicts");
        assert_eq!(lock.mutation_count, 2);
        assert_eq!(lock.mutation_verdicts.get("killed"), Some(&1));
        assert_eq!(lock.unique_compared_programs, 1);
        assert_eq!(lock.compare_verdict_count, 2);
        assert_eq!(lock.coverage_open_rules, 2);
    }

    #[test]
    fn reference_cache_store_round_trip_no_ttl_and_corruption_detection() {
        let dir = TempDir::new().expect("temp dir");
        let store = ReferenceCacheStore::new(dir.path());
        let key = ReferenceCacheKey::compute(
            "7.1.337",
            "kompile",
            "blake3-input-digest",
            vec!["--backend".to_owned(), "haskell".to_owned()],
        );

        // Store with Unix epoch timestamp (0 = Jan 1, 1970) to prove permanent no-TTL behavior.
        let original = ReferenceCacheEntry {
            key: key.clone(),
            exit_code: 0,
            stdout: b"compiled definition.kore".to_vec(),
            stderr: Vec::new(),
            created_unix_secs: 0,
        };
        let path = store.put(&original).expect("put entry");
        assert_eq!(store.count_entries().expect("count entries"), 1);

        let loaded = store
            .get(&key)
            .expect("get permanent entry")
            .expect("entry should not expire even at epoch 0");
        assert_eq!(loaded, original);

        // Tamper with stored exit_code without updating payload_blake3 -> must fail checksum check.
        let original_text = fs::read_to_string(&path).expect("read stored file");
        let corrupted_text = original_text.replace("\"exit_code\": 0", "\"exit_code\": 1");
        assert_ne!(original_text, corrupted_text);
        fs::write(&path, corrupted_text).expect("write tampered file");

        let err = store.get(&key);
        assert!(matches!(err, Err(OracleError::CacheChecksumMismatch { .. })));
    }

    #[test]
    fn cached_tier_forbids_live_reference_k_execution() {
        let dir = TempDir::new().expect("temp dir");
        let store = ReferenceCacheStore::new(dir.path());
        let session = OracleSession::new(OracleTier::Cached, store);

        let request = ReferenceKRequest {
            ref_k_version: "7.1.337".to_owned(),
            tool: "kompile".to_owned(),
            program: PathBuf::from("/nonexistent/kompile"),
            input_digest: "uncached-input".to_owned(),
            canonical_args: vec!["kore.k".to_owned()],
        };

        let err = session.run_reference_k(&request);
        assert!(matches!(
            err,
            Err(OracleError::LiveReferenceKForbiddenInCachedMode)
        ));
    }

    #[test]
    fn cached_tier_serves_permanent_cache_hits_without_spawning() {
        let dir = TempDir::new().expect("temp dir");
        let store = ReferenceCacheStore::new(dir.path());
        let key = ReferenceCacheKey::compute(
            "7.1.337",
            "kore-exec",
            "input-hash-42",
            vec!["definition.kore".to_owned()],
        );
        let entry = ReferenceCacheEntry {
            key,
            exit_code: 0,
            stdout: b"\\top{SortGeneratedTopCell{}}()".to_vec(),
            stderr: Vec::new(),
            created_unix_secs: 1_700_000_000,
        };
        store.put(&entry).expect("seed permanent cache");

        let session = OracleSession::new(OracleTier::Cached, store);
        let outcome = session
            .run_reference_k(&ReferenceKRequest {
                ref_k_version: "7.1.337".to_owned(),
                tool: "kore-exec".to_owned(),
                program: PathBuf::from("/nonexistent/kore-exec"),
                input_digest: "input-hash-42".to_owned(),
                canonical_args: vec!["definition.kore".to_owned()],
            })
            .expect("cached hit succeeds in Tier 0");
        assert_eq!(outcome.source, OutcomeSource::PermanentCache);
        assert_eq!(outcome.entry, entry);
    }

    #[test]
    fn frozen_definition_and_legacy_cache_index_work_read_only() {
        let dir = TempDir::new().expect("temp dir");
        let def_path = dir.path().join("definition.kore");
        fs::write(&def_path, b"[] module KORE endmodule []\n").expect("write definition.kore");

        let snapshot = FrozenDefinitionSnapshot::from_file(&def_path).expect("hash definition");
        assert!(snapshot.verify_digest(&snapshot.blake3_digest).is_ok());
        let mismatch = snapshot.verify_digest("0000");
        assert!(matches!(
            mismatch,
            Err(OracleError::FrozenDefinitionMismatch { .. })
        ));

        let legacy_root = dir.path().join("legacy-v1");
        let entry_dir = legacy_root.join("entries").join("ab").join("abcdef");
        fs::create_dir_all(&entry_dir).expect("mkdir legacy entry");
        fs::write(entry_dir.join("manifest.sha256"), "deadbeef  meta.json\n")
            .expect("write manifest");
        fs::write(entry_dir.join("meta.json"), r#"{"tool":"kompile"}"#).expect("write meta");
        let direct_dir = legacy_root.join("direct").join("12");
        fs::create_dir_all(&direct_dir).expect("mkdir direct");
        fs::write(direct_dir.join("1234.json"), "{}").expect("write direct index");

        let index = LegacyReferenceCacheIndex::scan(&legacy_root)
            .expect("scan legacy cache")
            .expect("legacy cache exists");
        assert_eq!(index.entry_count, 1);
        assert_eq!(index.direct_index_count, 1);
        assert_eq!(index.tools.get("kompile"), Some(&1));
    }

    #[test]
    fn cached_oracle_queries_packed_zst_archive_and_migrated_zero_json_corpus() {
        let dir = TempDir::new().expect("temp dir");
        let legacy_root = dir.path().join("legacy");
        fs::create_dir_all(&legacy_root).expect("mkdir legacy");
        write_sample_corpus_fixture(&legacy_root);

        let migrated_root = dir.path().join("migrated");
        let archive_path = migrated_root.join(DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH);
        let archive =
            SnapshotArchive::pack_corpus_directory(&legacy_root).expect("pack archive");
        archive.save_atomic(&archive_path).expect("save packed archive");

        // 1. Direct query against `--snapshot <path.zst>`.
        let direct = CachedOracle::from_snapshot_file(&archive_path).expect("load packed archive");
        assert!(direct.snapshot_oracle().is_some());
        let direct_summary = direct
            .packed_summary()
            .expect("packed summary present for .zst archive");
        assert_eq!(direct_summary.total_entries, 5);
        assert_eq!(direct_summary.unique_request_count, 3);
        assert_eq!(direct_summary.lanes.len(), 4);
        assert_eq!(
            direct_summary
                .pins
                .reference_k
                .as_ref()
                .map(|p| p.version.as_str()),
            Some("7.1.337")
        );
        assert_eq!(
            direct_summary
                .kink_lock
                .as_ref()
                .map(|lock| lock.mutation_count),
            Some(2)
        );

        let req_001 = direct.lookup_by_request("req-001");
        assert_eq!(req_001.len(), 2);
        assert!(req_001.iter().any(|ans| {
            ans.lane == AnswerLane::ReferenceKHaskell && ans.answer_cell.as_deref() == Some("done()")
        }));
        assert!(req_001.iter().any(|ans| {
            ans.lane == AnswerLane::KrustDirect && ans.end_state.as_deref() == Some("rejected")
        }));

        let stem_hit = direct
            .resolve("l1", Some(AnswerLane::ReferenceKLlvm))
            .expect("stem lookup in LLVM lane");
        assert_eq!(stem_hit.request_sha256, "req-003");
        assert_eq!(stem_hit.answer_cell.as_deref(), Some("done(3)"));

        // 2. Migrated corpus directory with ZERO loose `answers*/` JSON directories auto-loads the archive.
        assert!(!migrated_root.join("answers").exists());
        let from_migrated =
            CachedOracle::from_corpus_dir(&migrated_root).expect("auto-load packed corpus");
        assert!(from_migrated.snapshot_oracle().is_some());
        assert_eq!(from_migrated.lookup_by_request("req-001").len(), 2);
        assert_eq!(
            from_migrated
                .resolve("req-002", Some(AnswerLane::ReferenceKL2))
                .map(|ans| ans.kind),
            Some(AnswerRecordKind::ImplementationCallsAnswer)
        );
    }
}

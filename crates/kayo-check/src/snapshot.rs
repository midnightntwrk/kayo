//! Packed `Postcard` + `Zstd` Tier-0 reference snapshot archive reader, `BLAKE3` integrity
//! verifier, indexed [`SnapshotOracle`], and zero-subprocess [`SnapshotEvaluator`].

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use kayo_bundle::{TelemetryEvent, TelemetrySink};
use kayo_kore::ContentDigest;
use kayo_symbolic::RunRequest;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

use crate::cas::atomic_write;
use crate::model::{
    CaseId, CheckError, EvaluatorId, ProjectedValue, ProjectionKind, RunArtifact,
};
use crate::runner::{CaseEvaluator, EvaluatorObservation};

/// Current wire schema version for packed [`SnapshotArchive`] files.
pub const SNAPSHOT_ARCHIVE_SCHEMA_VERSION: u32 = 1;

/// Default relative path for the packed Reference-K snapshot archive inside a Kayo corpus.
pub const DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH: &str = "snapshots/ref-k-7.1.337.zst";

/// Default `Zstd` compression level used when packing [`SnapshotArchive`] files.
pub const DEFAULT_SNAPSHOT_COMPRESSION_LEVEL: i32 = 3;

const ARCHIVE_CHECKSUM_DOMAIN: &[u8] = b"kayo:migrate:snapshot-archive:v1\0";
const SNAPSHOT_DIGEST_DOMAIN: &[u8] = b"kayo-check:v1:snapshot-entry-digest\0";

/// Pin metadata parsed from `reference-k.pin`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReferenceKPin {
    /// Reference K release version (for example `7.1.337`).
    pub version: String,
    /// Nix store path of the pinned K distribution.
    pub store: String,
    /// Short pin identifier (for example `k-7.1.337-4a46d1231473`).
    pub pin: String,
}

/// Pin metadata parsed from `llvm-direct.pin`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LlvmDirectPin {
    /// Reference K release version.
    pub version: String,
    /// Nix store path of the pinned K distribution.
    pub store: String,
    /// Pinned LLVM backend version (for example `0.1.140`).
    pub llvm_backend: String,
}

/// Pin metadata parsed from `krust-direct.pin`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KrustDirectPin {
    /// Rust crate name backing the direct adapter.
    #[serde(rename = "crate")]
    pub crate_name: String,
    /// Pinned `k-rust` commit SHA.
    pub source_commit: String,
    /// Cargo build profile.
    pub profile: String,
    /// Build route identifier (for example `nix`).
    pub build_route: String,
    /// Enabled Cargo feature flags.
    #[serde(default)]
    pub features: Vec<String>,
    /// Whether default Cargo features were enabled.
    #[serde(default)]
    pub default_features: bool,
    /// Linked Z3 version.
    pub z3: String,
    /// Z3 linkage mode (for example `static`).
    pub z3_link: String,
    /// Nix store path of the linked Z3 artifact.
    pub z3_store: String,
}

/// Collection of optional toolchain pin metadata files packed inside a [`SnapshotArchive`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinBundle {
    /// Parsed `reference-k.pin`, when present.
    pub reference_k: Option<ReferenceKPin>,
    /// Parsed `llvm-direct.pin`, when present.
    pub llvm_direct: Option<LlvmDirectPin>,
    /// Parsed `krust-direct.pin`, when present.
    pub krust_direct: Option<KrustDirectPin>,
}

impl PinBundle {
    /// Returns the number of populated pin records in this bundle.
    #[must_use]
    pub fn pin_count(&self) -> usize {
        usize::from(self.reference_k.is_some())
            + usize::from(self.llvm_direct.is_some())
            + usize::from(self.krust_direct.is_some())
    }
}

/// Frozen answer directory lane inside a KORE corpus snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AnswerLane {
    /// Reference-K Haskell backend snapshots (`answers/`).
    ReferenceKHaskell,
    /// Reference-K L2 RPC/exec call and answer snapshots (`answers-l2/`).
    ReferenceKL2,
    /// Reference-K LLVM direct snapshots (`answers-llvm/`).
    ReferenceKLlvm,
    /// Pinned `k-rust` direct snapshots (`answers-krust/`).
    KrustDirect,
}

impl AnswerLane {
    /// All four canonical frozen answer lanes in deterministic order.
    pub const ALL: [Self; 4] = [
        Self::ReferenceKHaskell,
        Self::ReferenceKL2,
        Self::ReferenceKLlvm,
        Self::KrustDirect,
    ];

    /// Relative directory name inside a native corpus root.
    #[must_use]
    pub const fn directory_name(self) -> &'static str {
        match self {
            Self::ReferenceKHaskell => "answers",
            Self::ReferenceKL2 => "answers-l2",
            Self::ReferenceKLlvm => "answers-llvm",
            Self::KrustDirect => "answers-krust",
        }
    }

    /// Concise display label for reports.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::ReferenceKHaskell => "Reference-K (answers/)",
            Self::ReferenceKL2 => "Reference-K L2 (answers-l2/)",
            Self::ReferenceKLlvm => "Reference-K LLVM (answers-llvm/)",
            Self::KrustDirect => "k-rust Direct (answers-krust/)",
        }
    }
}

/// Schema variant of an individual frozen JSON snapshot record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AnswerRecordKind {
    /// `kink-flow/implementation-answer/v1` (single answer string envelope).
    ImplementationAnswer,
    /// `kink-flow/implementation-calls-answer/v1` (structured answer referencing calls).
    ImplementationCallsAnswer,
    /// `kink-flow/implementation-call/v1` (raw backend call transcript).
    ImplementationCall,
}

impl AnswerRecordKind {
    /// Returns `true` when this record holds an evaluator answer rather than a raw call log.
    #[must_use]
    pub const fn is_answer(self) -> bool {
        matches!(
            self,
            Self::ImplementationAnswer | Self::ImplementationCallsAnswer
        )
    }
}

/// Lightweight indexed metadata extracted from a frozen answer snapshot JSON record.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedAnswer {
    /// Source lane directory.
    pub lane: AnswerLane,
    /// File name stem (content hash) on disk.
    pub file_stem: String,
    /// Parsed schema variant.
    pub kind: AnswerRecordKind,
    /// `request_sha256` tying the answer to a corpus request.
    pub request_sha256: String,
    /// `identity_sha256` identifying the exact implementation build.
    pub identity_sha256: String,
    /// Outcome `end` classification (for example `final`, `rejected`, `could-not-apply`).
    pub end_state: Option<String>,
    /// Extracted `cells.answer` text when present.
    pub answer_cell: Option<String>,
    /// Number of referenced backend calls (for `calls-answer` records).
    pub call_count: usize,
}

/// Projection kill/survivor counts parsed from `[[run.projection]]` in `kink.lock`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectionSummary {
    /// Projection name (for example `answer` or `kore-text`).
    pub name: String,
    /// Mutations killed under this projection.
    pub killed: usize,
    /// Mutations surviving or undecided under this projection.
    pub survivors: usize,
}

/// Compare view agreement counts parsed from `[[compare.view]]` in `kink.lock`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompareViewSummary {
    /// Implementation name (for example `reference-k-kore-k`).
    pub implementation: String,
    /// View name (for example `answer` or `kore-text`).
    pub view: String,
    /// Whether agreement on this view is required.
    pub required: bool,
    /// Total programs compared.
    pub compared: usize,
    /// Total programs agreeing with the specification.
    pub agreeing: usize,
}

/// Parsed summary of a corpus `kink.lock` verdict file packed inside a [`SnapshotArchive`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KinkLockSummary {
    /// Lockfile schema identifier (`kink-flow-verdicts`).
    pub schema: String,
    /// Profile recorded under `[run]`, when present.
    pub run_profile: Option<String>,
    /// Total mutation entries under `[[run.mutation]]`.
    pub mutation_count: usize,
    /// Mutation count grouped by status (`killed`, `survived`, `equivalent`, etc.).
    pub mutation_verdicts: BTreeMap<String, usize>,
    /// Per-projection mutation kill counts.
    pub run_projections: Vec<ProjectionSummary>,
    /// Profile recorded under `[compare]`, when present.
    pub compare_profile: Option<String>,
    /// Distinct corpus program paths covered by `[[compare.verdict]]`.
    pub unique_compared_programs: usize,
    /// Total `[[compare.verdict]]` entries.
    pub compare_verdict_count: usize,
    /// Verdict count grouped by status (`equal`, `different`, etc.).
    pub compare_verdicts_by_status: BTreeMap<String, usize>,
    /// Per-view agreement summaries from `[[compare.view]]`.
    pub compare_views: Vec<CompareViewSummary>,
    /// Number of open rule obligations under `[coverage.rules]`.
    pub coverage_open_rules: usize,
}

/// Single frozen answer record packed inside a [`SnapshotArchive`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapshotEntry {
    /// Answer lane directory (`answers/`, `answers-l2/`, `answers-llvm/`, or `answers-krust/`).
    pub lane: AnswerLane,
    /// Original JSON filename stem (content hash).
    pub file_stem: String,
    /// Exact raw JSON bytes of the frozen answer file.
    pub payload: Vec<u8>,
    /// Indexed metadata parsed from the answer envelope, when available.
    pub indexed: Option<IndexedAnswer>,
}

/// Integrity-checked wire envelope serialized with `Postcard` and compressed with `Zstd`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArchiveEnvelope {
    /// Archive schema version ([`SNAPSHOT_ARCHIVE_SCHEMA_VERSION`]).
    pub schema_version: u32,
    /// Lowercase hex `BLAKE3` checksum over `(schema_version, pins, kink_lock, entries)`.
    pub checksum: String,
    /// Pinned toolchain metadata (`reference-k.pin`, `llvm-direct.pin`, `krust-direct.pin`).
    pub pins: PinBundle,
    /// Parsed `kink.lock` summary, when present in the source corpus.
    pub kink_lock: Option<KinkLockSummary>,
    /// Deterministically sorted answer entries across all four answer lanes.
    pub entries: Vec<SnapshotEntry>,
}

/// Loaded and `BLAKE3`-verified Tier-0 snapshot archive replacing loose JSON answer directories.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapshotArchive {
    /// Verified schema version.
    pub schema_version: u32,
    /// Verified lowercase hex `BLAKE3` integrity checksum.
    pub checksum: String,
    /// Pinned toolchain metadata (`reference-k.pin`, `llvm-direct.pin`, `krust-direct.pin`).
    pub pins: PinBundle,
    /// Parsed `kink.lock` verdict summary, when present.
    pub kink_lock: Option<KinkLockSummary>,
    /// All frozen answer entries ordered deterministically by `(lane, file_stem)`.
    pub entries: Vec<SnapshotEntry>,
}

impl SnapshotArchive {
    /// Constructs a deterministically sorted, checksummed [`SnapshotArchive`] from raw parts.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if `Postcard` encoding fails while hashing.
    pub fn from_parts(
        pins: PinBundle,
        kink_lock: Option<KinkLockSummary>,
        mut entries: Vec<SnapshotEntry>,
    ) -> Result<Self, CheckError> {
        entries.sort_by(|a, b| (a.lane, a.file_stem.as_str()).cmp(&(b.lane, b.file_stem.as_str())));
        let checksum = compute_archive_checksum(
            SNAPSHOT_ARCHIVE_SCHEMA_VERSION,
            &pins,
            kink_lock.as_ref(),
            &entries,
        )?;
        Ok(Self {
            schema_version: SNAPSHOT_ARCHIVE_SCHEMA_VERSION,
            checksum,
            pins,
            kink_lock,
            entries,
        })
    }

    /// Scans loose answer directories (`answers/`, `answers-l2/`, `answers-llvm/`,
    /// `answers-krust/`), optional `.pin` files, and optional `kink.lock` under `source_corpus`,
    /// packing only the requested `lanes` into a verified [`SnapshotArchive`].
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] or [`CheckError::Serialization`] if reading or parsing fails.
    pub fn pack_corpus_lanes(
        source_corpus: &Path,
        lanes: &[AnswerLane],
    ) -> Result<Self, CheckError> {
        if !source_corpus.is_dir() {
            return Err(CheckError::StoreIntegrity(format!(
                "source corpus directory does not exist: {}",
                source_corpus.display()
            )));
        }

        let pins = load_pin_bundle(source_corpus)?;
        let lock_path = source_corpus.join("kink.lock");
        let kink_lock = if lock_path.is_file() {
            Some(parse_kink_lock(&lock_path)?)
        } else {
            None
        };

        let mut entries = Vec::new();
        for &lane in lanes {
            let dir = source_corpus.join(lane.directory_name());
            if !dir.is_dir() {
                continue;
            }
            for path in read_dir_sorted(&dir)? {
                if path.extension().and_then(OsStr::to_str) != Some("json") {
                    continue;
                }
                let payload = fs::read(&path)?;
                let file_stem = path
                    .file_stem()
                    .and_then(OsStr::to_str)
                    .unwrap_or_default()
                    .to_owned();
                let indexed = parse_indexed_answer(lane, &file_stem, &payload)?;
                entries.push(SnapshotEntry {
                    lane,
                    file_stem,
                    payload,
                    indexed: Some(indexed),
                });
            }
        }

        Self::from_parts(pins, kink_lock, entries)
    }

    /// Scans all four frozen answer lanes under `source_corpus` into a verified [`SnapshotArchive`].
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] or [`CheckError::Serialization`] if reading or parsing fails.
    pub fn pack_corpus_directory(source_corpus: &Path) -> Result<Self, CheckError> {
        Self::pack_corpus_lanes(source_corpus, &AnswerLane::ALL)
    }

    /// Encodes this archive as a `Postcard` + `Zstd` byte stream compatible with `kayo migrate-corpus`.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] or [`CheckError::Io`] if encoding or compression fails.
    pub fn to_zstd_bytes(&self, compression_level: i32) -> Result<Vec<u8>, CheckError> {
        let envelope = self.to_envelope();
        let encoded = postcard::to_stdvec(&envelope)
            .map_err(|err| CheckError::Serialization(format!("snapshot archive encode: {err}")))?;
        zstd::bulk::compress(&encoded, compression_level).map_err(CheckError::Io)
    }

    /// Atomically writes this packed snapshot archive to `path` via sibling temporary file and rename.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] or [`CheckError::Io`] on encoding or filesystem failure.
    pub fn save_atomic(&self, path: &Path) -> Result<(), CheckError> {
        let bytes = self.to_zstd_bytes(DEFAULT_SNAPSHOT_COMPRESSION_LEVEL)?;
        atomic_write(path, &bytes)
    }

    /// Decompresses, decodes, and `BLAKE3`-verifies a packed [`SnapshotArchive`] from raw `Zstd` bytes.
    ///
    /// # Errors
    /// Returns [`CheckError::StoreIntegrity`] if decompression, decoding, schema version, or
    /// `BLAKE3` integrity verification fails.
    pub fn from_zstd_bytes(bytes: &[u8]) -> Result<Self, CheckError> {
        let raw = zstd::decode_all(bytes).map_err(|err| {
            CheckError::StoreIntegrity(format!("snapshot archive zstd decode failed: {err}"))
        })?;
        let envelope: ArchiveEnvelope = postcard::from_bytes(&raw).map_err(|err| {
            CheckError::StoreIntegrity(format!("snapshot archive postcard decode failed: {err}"))
        })?;

        if envelope.schema_version != SNAPSHOT_ARCHIVE_SCHEMA_VERSION {
            return Err(CheckError::StoreIntegrity(format!(
                "unsupported snapshot archive schema version {} (expected {SNAPSHOT_ARCHIVE_SCHEMA_VERSION})",
                envelope.schema_version
            )));
        }

        let computed = compute_archive_checksum(
            envelope.schema_version,
            &envelope.pins,
            envelope.kink_lock.as_ref(),
            &envelope.entries,
        )?;
        if computed != envelope.checksum {
            return Err(CheckError::StoreIntegrity(format!(
                "snapshot archive checksum mismatch: expected {}, computed {computed}",
                envelope.checksum
            )));
        }

        Ok(Self {
            schema_version: envelope.schema_version,
            checksum: envelope.checksum,
            pins: envelope.pins,
            kink_lock: envelope.kink_lock,
            entries: envelope.entries,
        })
    }

    /// Loads and `BLAKE3`-verifies a packed [`SnapshotArchive`] from `path`.
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] if reading fails, or [`CheckError::StoreIntegrity`] if
    /// decompression, decoding, schema check, or `BLAKE3` checksum verification fails.
    pub fn load(path: &Path) -> Result<Self, CheckError> {
        let compressed = fs::read(path)?;
        Self::from_zstd_bytes(&compressed)
    }

    /// Returns the total number of packed answer records across all lanes.
    #[must_use]
    pub fn entry_count(&self) -> usize {
        self.entries.len()
    }

    /// Computes packed entry counts grouped by [`AnswerLane`].
    #[must_use]
    pub fn lane_counts(&self) -> BTreeMap<AnswerLane, usize> {
        let mut counts = BTreeMap::new();
        for entry in &self.entries {
            *counts.entry(entry.lane).or_insert(0) += 1;
        }
        counts
    }

    /// Looks up all packed entries matching `request_sha256` via linear scan.
    #[must_use]
    pub fn lookup_by_request(&self, request_sha256: &str) -> Vec<&SnapshotEntry> {
        self.entries
            .iter()
            .filter(|entry| {
                entry
                    .indexed
                    .as_ref()
                    .is_some_and(|meta| meta.request_sha256 == request_sha256)
            })
            .collect()
    }

    /// Converts this verified archive into its serializable [`ArchiveEnvelope`].
    #[must_use]
    pub fn to_envelope(&self) -> ArchiveEnvelope {
        ArchiveEnvelope {
            schema_version: self.schema_version,
            checksum: self.checksum.clone(),
            pins: self.pins.clone(),
            kink_lock: self.kink_lock.clone(),
            entries: self.entries.clone(),
        }
    }
}

/// Computes the exact wire-format `BLAKE3` integrity checksum over a snapshot archive's fields.
///
/// # Errors
/// Returns [`CheckError::Serialization`] if `Postcard` serialization fails.
pub fn compute_archive_checksum(
    schema_version: u32,
    pins: &PinBundle,
    kink_lock: Option<&KinkLockSummary>,
    entries: &[SnapshotEntry],
) -> Result<String, CheckError> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(ARCHIVE_CHECKSUM_DOMAIN);
    hasher.update(&schema_version.to_le_bytes());

    let mut scratch = Vec::with_capacity(4096);

    scratch.clear();
    scratch = postcard::to_extend(pins, scratch)
        .map_err(|err| CheckError::Serialization(format!("snapshot pins encode: {err}")))?;
    update_len_prefixed(&mut hasher, &scratch);

    scratch.clear();
    scratch = postcard::to_extend(&kink_lock, scratch)
        .map_err(|err| CheckError::Serialization(format!("snapshot lock encode: {err}")))?;
    update_len_prefixed(&mut hasher, &scratch);

    let count = u64::try_from(entries.len()).unwrap_or(u64::MAX);
    hasher.update(&count.to_le_bytes());
    for entry in entries {
        scratch.clear();
        scratch = postcard::to_extend(entry, scratch)
            .map_err(|err| CheckError::Serialization(format!("snapshot entry encode: {err}")))?;
        update_len_prefixed(&mut hasher, &scratch);
    }

    Ok(hasher.finalize().to_hex().to_string())
}

/// Indexed Tier-0 snapshot oracle providing constant-time lookups over a verified [`SnapshotArchive`].
#[derive(Clone, Debug)]
pub struct SnapshotOracle {
    archive: Arc<SnapshotArchive>,
    by_request: FxHashMap<String, Vec<usize>>,
    by_lane_stem: FxHashMap<(AnswerLane, String), usize>,
    by_stem: FxHashMap<String, Vec<usize>>,
}

impl SnapshotOracle {
    /// Builds O(1) lookup indices over a verified [`SnapshotArchive`].
    #[must_use]
    pub fn new(archive: Arc<SnapshotArchive>) -> Self {
        let mut by_request: FxHashMap<String, Vec<usize>> = FxHashMap::default();
        let mut by_lane_stem: FxHashMap<(AnswerLane, String), usize> = FxHashMap::default();
        let mut by_stem: FxHashMap<String, Vec<usize>> = FxHashMap::default();

        for (idx, entry) in archive.entries.iter().enumerate() {
            by_lane_stem.insert((entry.lane, entry.file_stem.clone()), idx);
            by_stem.entry(entry.file_stem.clone()).or_default().push(idx);
            if let Some(indexed) = &entry.indexed
                && !indexed.request_sha256.is_empty()
            {
                by_request
                    .entry(indexed.request_sha256.clone())
                    .or_default()
                    .push(idx);
            }
        }

        Self {
            archive,
            by_request,
            by_lane_stem,
            by_stem,
        }
    }

    /// Loads a packed `.zst` snapshot archive from `path`, verifies its `BLAKE3` checksum, and
    /// builds an indexed [`SnapshotOracle`].
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] or [`CheckError::StoreIntegrity`] if loading or verification fails.
    pub fn load(path: &Path) -> Result<Self, CheckError> {
        let archive = SnapshotArchive::load(path)?;
        Ok(Self::new(Arc::new(archive)))
    }

    /// Returns the underlying verified [`SnapshotArchive`].
    #[must_use]
    pub const fn archive(&self) -> &Arc<SnapshotArchive> {
        &self.archive
    }

    /// Returns the number of distinct `request_sha256` keys indexed across all lanes.
    #[must_use]
    pub fn unique_request_count(&self) -> usize {
        self.by_request.len()
    }

    /// Returns all entries matching `request_sha256` in deterministic archive order.
    #[must_use]
    pub fn lookup_request(&self, request_sha256: &str) -> Vec<&SnapshotEntry> {
        let Some(indices) = self.by_request.get(request_sha256) else {
            return Vec::new();
        };
        indices
            .iter()
            .filter_map(|&idx| self.archive.entries.get(idx))
            .collect()
    }

    /// Looks up the best answer record for `request_sha256` in a specific [`AnswerLane`],
    /// preferring answer envelopes over raw backend call transcripts.
    #[must_use]
    pub fn lookup_request_in_lane(
        &self,
        request_sha256: &str,
        lane: AnswerLane,
    ) -> Option<&SnapshotEntry> {
        let indices = self.by_request.get(request_sha256)?;
        select_preferred_entry(&self.archive.entries, indices, Some(lane))
    }

    /// Looks up a packed entry by `file_stem`, optionally restricted to `lane`.
    #[must_use]
    pub fn lookup_stem(&self, file_stem: &str, lane: Option<AnswerLane>) -> Option<&SnapshotEntry> {
        if let Some(target_lane) = lane {
            let &idx = self.by_lane_stem.get(&(target_lane, file_stem.to_owned()))?;
            return self.archive.entries.get(idx);
        }
        let indices = self.by_stem.get(file_stem)?;
        select_preferred_entry(&self.archive.entries, indices, None)
    }

    /// Resolves `key` first as a `request_sha256` and then as a `file_stem`, optionally pinned to
    /// `lane`.
    #[must_use]
    pub fn resolve(&self, key: &str, lane: Option<AnswerLane>) -> Option<&SnapshotEntry> {
        if let Some(indices) = self.by_request.get(key)
            && let Some(entry) = select_preferred_entry(&self.archive.entries, indices, lane)
        {
            return Some(entry);
        }
        self.lookup_stem(key, lane)
    }

    /// Projects a packed [`SnapshotEntry`] under `projection` into a comparable [`ProjectedValue`].
    #[must_use]
    pub fn project_entry(entry: &SnapshotEntry, projection: &ProjectionKind) -> ProjectedValue {
        let details = extract_entry_details(entry);

        if let Some(reason) = details.incomplete_reason {
            return ProjectedValue::Incomplete { reason };
        }

        match projection {
            ProjectionKind::CanonicalOutput => ProjectedValue::Digest(snapshot_entry_digest(entry)),
            ProjectionKind::Classify { name } => {
                let bucket = classify_snapshot_end(name, details.end_state.as_deref());
                ProjectedValue::Bucket(bucket)
            }
            ProjectionKind::Cell { name } => {
                if let Some(text) = details.extract_cell(name) {
                    ProjectedValue::Text(text)
                } else {
                    ProjectedValue::Incomplete {
                        reason: format!("snapshot entry `{}` has no `{name}` cell", entry.file_stem),
                    }
                }
            }
            ProjectionKind::RegexCitation { pattern } => {
                let haystack = details.searchable_text();
                ProjectedValue::Citations(extract_citation_tokens(&haystack, pattern))
            }
        }
    }
}

/// Computes a deterministic domain-separated `BLAKE3` digest for a [`SnapshotEntry`].
#[must_use]
pub fn snapshot_entry_digest(entry: &SnapshotEntry) -> ContentDigest {
    let details = extract_entry_details(entry);
    let mut hasher = blake3::Hasher::new();
    hasher.update(SNAPSHOT_DIGEST_DOMAIN);
    if let Some(end) = &details.end_state {
        update_len_prefixed(&mut hasher, end.as_bytes());
    } else {
        update_len_prefixed(&mut hasher, b"");
    }
    if let Some(cell) = &details.answer_cell {
        update_len_prefixed(&mut hasher, cell.as_bytes());
    } else if let Some(reason) = &details.refused_reason {
        update_len_prefixed(&mut hasher, reason.as_bytes());
    } else {
        update_len_prefixed(&mut hasher, &entry.payload);
    }
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

type SnapshotKeyResolver = dyn Fn(&CaseId, &RunRequest) -> Option<String> + Send + Sync;

/// Tier-0 [`CaseEvaluator`] leg backed by a verified [`SnapshotOracle`] (`snapshots/ref-k-7.1.337.zst`).
///
/// Evaluates checks directly against frozen snapshot records in memory with zero live Reference-K
/// or external adapter subprocesses.
pub struct SnapshotEvaluator {
    evaluator_id: EvaluatorId,
    oracle: Arc<SnapshotOracle>,
    lane: Option<AnswerLane>,
    case_map: FxHashMap<CaseId, String>,
    key_resolver: Option<Arc<SnapshotKeyResolver>>,
}

impl SnapshotEvaluator {
    /// Creates a Tier-0 snapshot evaluator leg backed by `oracle`.
    #[must_use]
    pub fn new(evaluator_id: EvaluatorId, oracle: Arc<SnapshotOracle>) -> Self {
        Self {
            evaluator_id,
            oracle,
            lane: None,
            case_map: FxHashMap::default(),
            key_resolver: None,
        }
    }

    /// Pins this evaluator leg to a specific frozen [`AnswerLane`].
    #[must_use]
    pub const fn with_lane(mut self, lane: AnswerLane) -> Self {
        self.lane = Some(lane);
        self
    }

    /// Binds explicit `(CaseId, request_sha256_or_stem)` mappings for deterministic case lookup.
    #[must_use]
    pub fn with_case_map(
        mut self,
        mappings: impl IntoIterator<Item = (CaseId, String)>,
    ) -> Self {
        self.case_map.extend(mappings);
        self
    }

    /// Attaches a custom key resolver mapping `(CaseId, RunRequest)` to a `request_sha256` or stem.
    #[must_use]
    pub fn with_key_resolver<F>(mut self, resolver: F) -> Self
    where
        F: Fn(&CaseId, &RunRequest) -> Option<String> + Send + Sync + 'static,
    {
        self.key_resolver = Some(Arc::new(resolver));
        self
    }

    /// Returns the underlying [`SnapshotOracle`].
    #[must_use]
    pub const fn oracle(&self) -> &Arc<SnapshotOracle> {
        &self.oracle
    }

    /// Returns the configured [`AnswerLane`] filter, if any.
    #[must_use]
    pub const fn lane(&self) -> Option<AnswerLane> {
        self.lane
    }

    fn resolve_entry(&self, case: &CaseId, request: &RunRequest) -> Option<&SnapshotEntry> {
        if let Some(mapped) = self.case_map.get(case)
            && let Some(entry) = self.oracle.resolve(mapped, self.lane)
        {
            return Some(entry);
        }
        if let Some(resolver) = &self.key_resolver
            && let Some(key) = resolver(case, request)
            && let Some(entry) = self.oracle.resolve(&key, self.lane)
        {
            return Some(entry);
        }
        self.oracle.resolve(&case.0, self.lane)
    }
}

impl fmt::Debug for SnapshotEvaluator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SnapshotEvaluator")
            .field("evaluator_id", &self.evaluator_id)
            .field("lane", &self.lane)
            .field("entries", &self.oracle.archive().entry_count())
            .field("mapped_cases", &self.case_map.len())
            .finish_non_exhaustive()
    }
}

impl CaseEvaluator for SnapshotEvaluator {
    fn evaluator_id(&self) -> &EvaluatorId {
        &self.evaluator_id
    }

    fn evaluate_projected(
        &self,
        case: &CaseId,
        request: &RunRequest,
        projection: &ProjectionKind,
        telemetry: &dyn TelemetrySink,
    ) -> Result<EvaluatorObservation, CheckError> {
        let Some(entry) = self.resolve_entry(case, request) else {
            telemetry.record(TelemetryEvent {
                stage: "check.snapshot.miss".to_owned(),
                duration_micros: 0,
                count: Some(1),
            });
            return Ok(EvaluatorObservation {
                evaluator: self.evaluator_id.clone(),
                value: ProjectedValue::Incomplete {
                    reason: format!("no frozen snapshot entry found for case `{case}`"),
                },
                artifact: None,
                trace: None,
                cache_hit: false,
            });
        };

        telemetry.record(TelemetryEvent {
            stage: "check.snapshot.hit".to_owned(),
            duration_micros: 0,
            count: Some(1),
        });

        let value = SnapshotOracle::project_entry(entry, projection);
        let artifact = RunArtifact {
            evaluator: self.evaluator_id.clone(),
            case: case.clone(),
            output_digest: snapshot_entry_digest(entry),
            steps: 0,
            polls: 0,
        };

        Ok(EvaluatorObservation {
            evaluator: self.evaluator_id.clone(),
            value,
            artifact: Some(artifact),
            trace: None,
            cache_hit: true,
        })
    }
}

struct EntryDetails {
    end_state: Option<String>,
    answer_cell: Option<String>,
    cells: BTreeMap<String, String>,
    refused_end: Option<String>,
    refused_reason: Option<String>,
    incomplete_reason: Option<String>,
}

impl EntryDetails {
    fn extract_cell(&self, name: &str) -> Option<String> {
        if name == "answer"
            && let Some(cell) = &self.answer_cell
        {
            return Some(cell.clone());
        }
        if let Some(cell) = self.cells.get(name) {
            return Some(cell.clone());
        }
        if name == "answer" {
            if let (Some(refused_end), Some(reason)) = (&self.refused_end, &self.refused_reason) {
                return Some(format!("{refused_end}({reason})"));
            }
            if let Some(reason) = &self.refused_reason {
                return Some(reason.clone());
            }
        }
        None
    }

    fn searchable_text(&self) -> String {
        let mut parts = Vec::new();
        if let Some(cell) = &self.answer_cell {
            parts.push(cell.as_str());
        }
        if let Some(reason) = &self.refused_reason {
            parts.push(reason.as_str());
        }
        for val in self.cells.values() {
            parts.push(val.as_str());
        }
        parts.join("\n")
    }
}

fn extract_entry_details(entry: &SnapshotEntry) -> EntryDetails {
    let mut end_state = entry
        .indexed
        .as_ref()
        .and_then(|meta| meta.end_state.clone());
    let mut answer_cell = entry
        .indexed
        .as_ref()
        .and_then(|meta| meta.answer_cell.clone());
    let mut cells = BTreeMap::new();
    let mut refused_end = None;
    let mut refused_reason = None;
    let mut reason_field = None;

    if let Ok(raw) = serde_json::from_slice::<RawAnswerEnvelope>(&entry.payload)
        && let Some(answer_val) = raw.answer
    {
        let structured = parse_structured_answer(&answer_val);
        if let Some(parsed) = structured {
            if end_state.is_none() {
                end_state = parsed.end;
            }
            for (k, v) in parsed.cells {
                let text = json_value_as_text(&v);
                if k == "answer" && answer_cell.is_none() {
                    answer_cell = Some(text.clone());
                }
                cells.insert(k, text);
            }
            if let Some(refused) = parsed.refused {
                refused_end = refused.end;
                refused_reason = refused.reason;
            }
            reason_field = parsed.reason;
        }
    }

    let incomplete_reason = match end_state.as_deref() {
        Some("could-not-apply" | "exhausted" | "unavailable" | "timeout" | "unknown" | "error") => {
            let state = end_state.as_deref().unwrap_or("incomplete");
            let detail = reason_field
                .as_deref()
                .map_or_else(|| state.to_owned(), |r| format!("{state}: {r}"));
            Some(detail)
        }
        None if entry
            .indexed
            .as_ref()
            .is_some_and(|meta| !meta.kind.is_answer()) =>
        {
            Some("snapshot entry is a backend call transcript, not an answer".to_owned())
        }
        _ => None,
    };

    EntryDetails {
        end_state,
        answer_cell,
        cells,
        refused_end,
        refused_reason,
        incomplete_reason,
    }
}

fn classify_snapshot_end(classifier_name: &str, end_state: Option<&str>) -> String {
    let end = end_state.unwrap_or("unknown");
    if classifier_name == "accepts" {
        match end {
            "final" => "accepted".to_owned(),
            "rejected" => "rejected".to_owned(),
            other => other.to_owned(),
        }
    } else {
        end.to_owned()
    }
}

fn select_preferred_entry<'a>(
    entries: &'a [SnapshotEntry],
    indices: &[usize],
    lane: Option<AnswerLane>,
) -> Option<&'a SnapshotEntry> {
    let mut fallback: Option<&'a SnapshotEntry> = None;
    for &idx in indices {
        let Some(entry) = entries.get(idx) else {
            continue;
        };
        if let Some(required_lane) = lane
            && entry.lane != required_lane
        {
            continue;
        }
        let is_answer = entry
            .indexed
            .as_ref()
            .is_none_or(|meta| meta.kind.is_answer());
        if is_answer {
            return Some(entry);
        }
        if fallback.is_none() {
            fallback = Some(entry);
        }
    }
    fallback
}

fn extract_citation_tokens(haystack: &str, pattern: &str) -> Vec<String> {
    if pattern.is_empty() {
        return Vec::new();
    }
    let mut tokens = Vec::new();
    let mut rest = haystack;
    while let Some(pos) = rest.find(pattern) {
        let tail = &rest[pos..];
        let end = tail
            .find(|ch: char| {
                !(ch.is_ascii_alphanumeric() || ch == ':' || ch == '-' || ch == '_' || ch == '.')
            })
            .unwrap_or(tail.len());
        let token = &tail[..end];
        if !token.is_empty() {
            tokens.push(token.to_owned());
        }
        let advance = pos.saturating_add(end.max(pattern.len()));
        if advance >= rest.len() {
            break;
        }
        rest = &rest[advance..];
    }
    tokens
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

#[derive(Deserialize)]
struct RawAnswerEnvelope {
    #[serde(default)]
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
    refused: Option<StructuredRefusedPayload>,
    reason: Option<String>,
}

#[derive(Deserialize)]
struct StructuredRefusedPayload {
    end: Option<String>,
    reason: Option<String>,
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

fn parse_structured_answer(val: &serde_json::Value) -> Option<StructuredAnswerPayload> {
    match val {
        serde_json::Value::String(s) => serde_json::from_str::<StructuredAnswerPayload>(s).ok(),
        serde_json::Value::Object(_) => serde_json::from_value(val.clone()).ok(),
        _ => None,
    }
}

fn json_value_as_text(val: &serde_json::Value) -> String {
    match val {
        serde_json::Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

fn parse_indexed_answer(
    lane: AnswerLane,
    file_stem: &str,
    payload: &[u8],
) -> Result<IndexedAnswer, CheckError> {
    let raw: RawAnswerEnvelope = serde_json::from_slice(payload).map_err(|err| {
        CheckError::Serialization(format!("snapshot JSON parse for `{file_stem}`: {err}"))
    })?;
    let (kind, end_state, answer_cell, call_count) = match raw.version.as_str() {
        "kink-flow/implementation-answer/v1" => {
            let (end, cell) = extract_indexed_fields(raw.answer.as_ref());
            (AnswerRecordKind::ImplementationAnswer, end, cell, 0)
        }
        "kink-flow/implementation-calls-answer/v1" => {
            let (end, cell) = extract_indexed_fields(raw.answer.as_ref());
            (
                AnswerRecordKind::ImplementationCallsAnswer,
                end,
                cell,
                raw.calls.len(),
            )
        }
        _ => (AnswerRecordKind::ImplementationCall, None, None, 0),
    };
    Ok(IndexedAnswer {
        lane,
        file_stem: file_stem.to_owned(),
        kind,
        request_sha256: raw.request_sha256,
        identity_sha256: raw.identity_sha256,
        end_state,
        answer_cell,
        call_count,
    })
}

fn extract_indexed_fields(answer: Option<&serde_json::Value>) -> (Option<String>, Option<String>) {
    let Some(parsed) = answer.and_then(parse_structured_answer) else {
        return (None, None);
    };
    let answer_cell = parsed.cells.get("answer").map(json_value_as_text);
    (parsed.end, answer_cell)
}

fn load_pin_bundle(corpus_dir: &Path) -> Result<PinBundle, CheckError> {
    Ok(PinBundle {
        reference_k: read_optional_toml(&corpus_dir.join("reference-k.pin"))?,
        llvm_direct: read_optional_toml(&corpus_dir.join("llvm-direct.pin"))?,
        krust_direct: read_optional_toml(&corpus_dir.join("krust-direct.pin"))?,
    })
}

fn read_optional_toml<T>(path: &Path) -> Result<Option<T>, CheckError>
where
    T: for<'de> Deserialize<'de>,
{
    if !path.is_file() {
        return Ok(None);
    }
    let text = fs::read_to_string(path)?;
    let parsed = toml::from_str(&text).map_err(|err| {
        CheckError::Serialization(format!("TOML parse error in `{}`: {err}", path.display()))
    })?;
    Ok(Some(parsed))
}

fn parse_kink_lock(path: &Path) -> Result<KinkLockSummary, CheckError> {
    let text = fs::read_to_string(path)?;
    let raw: RawKinkLock = toml::from_str(&text).map_err(|err| {
        CheckError::Serialization(format!("kink.lock TOML parse error: {err}"))
    })?;

    let (run_profile, mutation_count, mutation_verdicts, run_projections) = match raw.run {
        Some(run) => {
            let mut verdicts = BTreeMap::new();
            for m in &run.mutation {
                *verdicts.entry(m.status.clone()).or_insert(0) += 1;
            }
            (
                run.profile,
                run.mutation.len(),
                verdicts,
                run.projection,
            )
        }
        None => (None, 0, BTreeMap::new(), Vec::new()),
    };

    let (
        compare_profile,
        unique_compared_programs,
        compare_verdict_count,
        compare_verdicts_by_status,
        compare_views,
    ) = match raw.compare {
        Some(cmp) => {
            let mut programs = BTreeSet::new();
            let mut by_status = BTreeMap::new();
            for v in &cmp.verdict {
                programs.insert(v.program.clone());
                *by_status.entry(v.verdict.clone()).or_insert(0) += 1;
            }
            (
                cmp.profile,
                programs.len(),
                cmp.verdict.len(),
                by_status,
                cmp.view,
            )
        }
        None => (None, 0, 0, BTreeMap::new(), Vec::new()),
    };

    let coverage_open_rules = raw
        .coverage
        .and_then(|c| c.rules)
        .map_or(0, |r| r.open.len());

    Ok(KinkLockSummary {
        schema: raw.schema,
        run_profile,
        mutation_count,
        mutation_verdicts,
        run_projections,
        compare_profile,
        unique_compared_programs,
        compare_verdict_count,
        compare_verdicts_by_status,
        compare_views,
        coverage_open_rules,
    })
}

fn read_dir_sorted(dir: &Path) -> Result<Vec<PathBuf>, CheckError> {
    let mut paths = Vec::new();
    for entry in fs::read_dir(dir)? {
        paths.push(entry?.path());
    }
    paths.sort();
    Ok(paths)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::Arc;

    use kayo_bundle::CollectingTelemetrySink;
    use kayo_kore::{Identifier, Pattern, Sort};
    use kayo_symbolic::RunRequest;
    use tempfile::tempdir;

    use super::{
        AnswerLane, AnswerRecordKind, IndexedAnswer, PinBundle, ReferenceKPin,
        SNAPSHOT_ARCHIVE_SCHEMA_VERSION, SnapshotArchive, SnapshotEntry, SnapshotEvaluator,
        SnapshotOracle,
    };
    use crate::model::{
        CaseId, CheckDefinition, CheckError, EvaluatorId, JudgePolicy, ProjectedValue,
        ProjectionKind, SpecId,
    };
    use crate::runner::{BatchRunner, CaseEvaluator};

    fn sample_request() -> RunRequest {
        RunRequest::single_path(Pattern::DomainValue {
            sort: Sort::Actual {
                name: Identifier::new("SortInt"),
                args: Box::new([]),
            },
            value: "1".to_owned(),
        })
    }

    fn make_entry(
        lane: AnswerLane,
        stem: &str,
        req_sha: &str,
        end: &str,
        answer_cell: Option<&str>,
    ) -> SnapshotEntry {
        let inner = match answer_cell {
            Some(cell) => serde_json::json!({
                "end": end,
                "cells": { "answer": cell }
            }),
            None => serde_json::json!({
                "end": end,
                "refused": {
                    "end": "answerRefused",
                    "reason": "example:ill-sorted-application"
                }
            }),
        };
        let outer = serde_json::json!({
            "version": "kink-flow/implementation-answer/v1",
            "request_sha256": req_sha,
            "identity_sha256": "id-0001",
            "answer": inner.to_string(),
        });
        let payload = serde_json::to_vec(&outer).expect("encode json");
        SnapshotEntry {
            lane,
            file_stem: stem.to_owned(),
            payload,
            indexed: Some(IndexedAnswer {
                lane,
                file_stem: stem.to_owned(),
                kind: AnswerRecordKind::ImplementationAnswer,
                request_sha256: req_sha.to_owned(),
                identity_sha256: "id-0001".to_owned(),
                end_state: Some(end.to_owned()),
                answer_cell: answer_cell.map(str::to_owned),
                call_count: 0,
            }),
        }
    }

    #[test]
    fn snapshot_archive_roundtrip_verifies_blake3_and_catches_tampering() {
        let dir = tempdir().expect("create tempdir");
        let path = dir.path().join("snapshots").join("ref-k-7.1.337.zst");

        let pins = PinBundle {
            reference_k: Some(ReferenceKPin {
                version: "7.1.337".to_owned(),
                store: "/nix/store/ref-k".to_owned(),
                pin: "k-7.1.337-test".to_owned(),
            }),
            ..PinBundle::default()
        };
        let entries = vec![
            make_entry(
                AnswerLane::ReferenceKHaskell,
                "stem-a",
                "req-001",
                "final",
                Some("done(c)"),
            ),
            make_entry(
                AnswerLane::KrustDirect,
                "stem-b",
                "req-001",
                "final",
                Some("done(c)"),
            ),
            make_entry(
                AnswerLane::ReferenceKHaskell,
                "stem-c",
                "req-002",
                "rejected",
                None,
            ),
        ];

        let archive = SnapshotArchive::from_parts(pins, None, entries).expect("build archive");
        assert_eq!(archive.schema_version, SNAPSHOT_ARCHIVE_SCHEMA_VERSION);
        assert_eq!(archive.entry_count(), 3);

        archive.save_atomic(&path).expect("save archive");
        let loaded = SnapshotArchive::load(&path).expect("load archive");
        assert_eq!(loaded, archive);

        let mut tampered = archive.to_envelope();
        tampered.entries[0].file_stem = "corrupted".to_owned();
        let bad_encoded = postcard::to_stdvec(&tampered).expect("encode tampered");
        let bad_compressed = zstd::bulk::compress(&bad_encoded, 1).expect("compress tampered");
        fs::write(&path, &bad_compressed).expect("write tampered");

        let err = SnapshotArchive::load(&path).expect_err("tampered checksum must fail");
        assert!(matches!(err, CheckError::StoreIntegrity(_)));
    }

    fn build_two_lane_test_oracle() -> Arc<SnapshotOracle> {
        let entries = vec![
            make_entry(
                AnswerLane::ReferenceKHaskell,
                "h-1",
                "req-agree",
                "final",
                Some("done(ok)"),
            ),
            make_entry(
                AnswerLane::KrustDirect,
                "k-1",
                "req-agree",
                "final",
                Some("done(ok)"),
            ),
            make_entry(
                AnswerLane::ReferenceKHaskell,
                "h-2",
                "req-split",
                "final",
                Some("done(left)"),
            ),
            make_entry(
                AnswerLane::KrustDirect,
                "k-2",
                "req-split",
                "final",
                Some("done(right)"),
            ),
            make_entry(
                AnswerLane::ReferenceKHaskell,
                "h-3",
                "req-refused",
                "rejected",
                None,
            ),
        ];
        let archive =
            SnapshotArchive::from_parts(PinBundle::default(), None, entries).expect("build archive");
        Arc::new(SnapshotOracle::new(Arc::new(archive)))
    }

    #[test]
    fn snapshot_evaluator_integrates_with_batch_runner_across_lanes() {
        let oracle = build_two_lane_test_oracle();
        let case_map = [
            (CaseId("c-agree".to_owned()), "req-agree".to_owned()),
            (CaseId("c-split".to_owned()), "req-split".to_owned()),
        ];

        let ref_id = EvaluatorId::Baseline(SpecId("ref-k".to_owned()));
        let krust_id = EvaluatorId::Adapter("krust-direct".to_owned());

        let ref_leg: Arc<dyn CaseEvaluator> = Arc::new(
            SnapshotEvaluator::new(ref_id.clone(), Arc::clone(&oracle))
                .with_lane(AnswerLane::ReferenceKHaskell)
                .with_case_map(case_map.clone()),
        );
        let krust_leg: Arc<dyn CaseEvaluator> = Arc::new(
            SnapshotEvaluator::new(krust_id.clone(), Arc::clone(&oracle))
                .with_lane(AnswerLane::KrustDirect)
                .with_case_map(case_map),
        );

        let check = CheckDefinition {
            name: "snapshot-tier0-agreement".to_owned(),
            projection: ProjectionKind::Cell {
                name: "answer".to_owned(),
            },
            evaluators: vec![ref_id, krust_id],
        };
        let cases = vec![
            (
                CaseId("c-agree".to_owned()),
                sample_request(),
                JudgePolicy::baseline_agreement(),
            ),
            (
                CaseId("c-split".to_owned()),
                sample_request(),
                JudgePolicy::baseline_agreement(),
            ),
        ];

        let telemetry = CollectingTelemetrySink::new();
        let out = BatchRunner::new(&telemetry)
            .run_check_batch(&check, &[ref_leg, krust_leg], &cases, None)
            .expect("snapshot batch succeeds");

        assert_eq!(out.verdicts.len(), 2);
        assert!(out.verdicts[0].verdict.is_pass());
        assert!(out.verdicts[1].verdict.is_fail());
        assert_eq!(out.cache_hits, 4);
        assert_eq!(out.cache_misses, 0);

        let refused = oracle
            .lookup_request_in_lane("req-refused", AnswerLane::ReferenceKHaskell)
            .expect("refused entry");
        assert_eq!(
            SnapshotOracle::project_entry(
                refused,
                &ProjectionKind::Classify {
                    name: "accepts".to_owned(),
                },
            ),
            ProjectedValue::Bucket("rejected".to_owned())
        );
        assert_eq!(
            SnapshotOracle::project_entry(
                refused,
                &ProjectionKind::RegexCitation {
                    pattern: "example:".to_owned(),
                },
            ),
            ProjectedValue::Citations(vec!["example:ill-sorted-application".to_owned()])
        );
    }
}

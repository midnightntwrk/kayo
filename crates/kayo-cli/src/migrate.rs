//! One-shot legacy `k-rust` KORE corpus cutover, `FLOW.toml` to `kayo.toml` translation,
//! and compressed `Postcard` + `Zstd` snapshot archive packing with `BLAKE3` verification.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use kayo_check::snapshot::AnswerLane;
pub use kayo_check::snapshot::{
    ArchiveEnvelope, DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH, DEFAULT_SNAPSHOT_COMPRESSION_LEVEL,
    SNAPSHOT_ARCHIVE_SCHEMA_VERSION, SnapshotArchive, SnapshotEntry,
};
use kayo_check::{
    CheckError, CitationConfig, CorpusManifest, CorpusSection, DiscoveryRule, ManifestCheck,
    ManifestJudgeMode, ManifestJudgePolicy, ManifestProjection, ManifestProjectionKind,
    ManifestProperty, MetamorphicRelation, SpecSection,
};
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::oracle::OracleError;

const MAX_TEMP_ATTEMPTS: usize = 64;

const SEMANTIC_CORE_FILES: [&str; 3] = ["kore.k", "kore-syntax.k", "MUTATIONS.toml"];

const LEDGER_FILES: [&str; 6] = [
    "TICKETS.toml",
    "OWED.toml",
    "RULED.toml",
    "DEFAULTS.toml",
    "BOUNDARY.toml",
    "HOOK-PLAN.md",
];

const SKIPPED_LEGACY_DIRS: [&str; 2] = ["adapters", "tools"];

static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Errors returned by snapshot packing, `FLOW.toml` translation, or corpus migration.
#[derive(Debug, Error)]
pub enum MigrateError {
    /// Source corpus directory does not exist or is not a directory.
    #[error("source corpus directory does not exist: {}", path.display())]
    MissingSourceDirectory {
        /// Path that failed validation.
        path: PathBuf,
    },
    /// Underlying filesystem I/O error.
    #[error("migration I/O error at {}: {source}", path.display())]
    Io {
        /// File or directory path involved in the error.
        path: PathBuf,
        /// Underlying I/O error.
        source: io::Error,
    },
    /// Underlying oracle snapshot loading error.
    #[error("snapshot load error: {0}")]
    Oracle(Box<OracleError>),
    /// Underlying manifest validation or serialization error from `kayo-check`.
    #[error("corpus manifest error: {0}")]
    Check(Box<CheckError>),
    /// Failed to parse legacy `FLOW.toml`, `OWED.toml`, or `RULED.toml`.
    #[error("TOML parse error in {location}: {source}")]
    TomlParse {
        /// File path or inline label where TOML parsing failed.
        location: String,
        /// Underlying TOML parser error.
        source: Box<toml::de::Error>,
    },
    /// Failed to serialize or deserialize `Postcard` archive bytes.
    #[error("snapshot binary codec error: {0}")]
    Codec(#[from] postcard::Error),
    /// Failed to compress or decompress `Zstd` archive frames.
    #[error("snapshot compression error: {0}")]
    Compression(io::Error),
    /// Failed to serialize migration report as JSON.
    #[error("migration JSON error: {0}")]
    Json(#[from] serde_json::Error),
    /// Snapshot archive schema version is not supported by this binary.
    #[error("unsupported snapshot archive schema version {found} (expected {expected})")]
    UnsupportedSchemaVersion {
        /// Version found inside the archive envelope.
        found: u32,
        /// Schema version expected by this binary.
        expected: u32,
    },
    /// Embedded `BLAKE3` integrity checksum did not match recomputed archive contents.
    #[error(
        "snapshot archive checksum mismatch at {}: expected {expected}, computed {actual}",
        path.display()
    )]
    ChecksumMismatch {
        /// Archive path whose integrity check failed.
        path: PathBuf,
        /// Checksum recorded inside [`ArchiveEnvelope`].
        expected: String,
        /// Checksum recomputed from decoded contents.
        actual: String,
    },
    /// Legacy manifest violated an invariant required for translation.
    #[error("invalid legacy manifest: {0}")]
    InvalidManifest(String),
}

impl From<OracleError> for MigrateError {
    fn from(err: OracleError) -> Self {
        Self::Oracle(Box::new(err))
    }
}

impl From<CheckError> for MigrateError {
    fn from(err: CheckError) -> Self {
        Self::Check(Box::new(err))
    }
}

/// Summary statistics returned by [`pack_snapshot_archive`].
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SnapshotPackReport {
    /// Path where the `.zst` archive was written (or planned during dry-run).
    pub archive_path: PathBuf,
    /// Archive schema version.
    pub schema_version: u32,
    /// Embedded lowercase hex `BLAKE3` integrity checksum.
    pub checksum: String,
    /// Total packed answer entries across all lanes.
    pub total_entries: usize,
    /// Entry count per [`AnswerLane`].
    pub lane_counts: BTreeMap<AnswerLane, usize>,
    /// Total uncompressed bytes of all source JSON answer files.
    pub source_json_bytes: u64,
    /// Uncompressed `Postcard` envelope size in bytes.
    pub encoded_bytes: u64,
    /// Final `Zstd`-compressed archive size in bytes.
    pub compressed_bytes: u64,
    /// Compression ratio (`source_json_bytes / compressed_bytes`, or `1.0` when empty).
    pub compression_ratio: f64,
    /// Whether `kink.lock` summary metadata was packed into the archive.
    pub has_kink_lock: bool,
    /// Number of pin files packed (`reference-k.pin`, `llvm-direct.pin`, `krust-direct.pin`).
    pub pin_count: usize,
}

/// Configuration for one-shot legacy corpus cutover via [`migrate_corpus`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrateOptions {
    /// Legacy `k-rust` native corpus directory (for example `k-rust/krs/semantics/kore/native`).
    pub source: PathBuf,
    /// Destination Kayo semantics directory (for example `kayo/semantics/kore`).
    pub dest: PathBuf,
    /// When `true`, compute all counts and compression statistics without writing any files.
    pub dry_run: bool,
}

/// Structured report returned by [`migrate_corpus`].
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct MigrateReport {
    /// Source legacy corpus directory.
    pub source: PathBuf,
    /// Destination Kayo corpus directory.
    pub dest: PathBuf,
    /// Whether the migration ran in dry-run mode without touching `dest`.
    pub dry_run: bool,
    /// Number of pure semantic core files copied (`kore.k`, `kore-syntax.k`, `MUTATIONS.toml`).
    pub semantic_core_files: usize,
    /// Number of obligations ledger files copied (`TICKETS.toml`, `OWED.toml`, `RULED.toml`, etc.).
    pub ledger_files: usize,
    /// Number of raw `.kore` input files copied from `controls/`.
    pub kore_inputs_copied: usize,
    /// Total files copied (`semantic_core_files + ledger_files + kore_inputs_copied`).
    pub total_files_copied: usize,
    /// Total raw bytes copied across semantic core, ledger, and control `.kore` files.
    pub bytes_copied: u64,
    /// Number of legacy sidecar TOML files (`kore-k.toml`, `kore-k.*.toml`, `end.toml`) skipped.
    pub sidecar_tomls_skipped: usize,
    /// Number of legacy files skipped under `adapters/` and `tools/`.
    pub legacy_files_skipped: usize,
    /// Legacy directories explicitly skipped (for example `adapters`, `tools`).
    pub skipped_legacy_dirs: Vec<String>,
    /// Packed reference snapshot archive statistics (`snapshots/ref-k-7.1.337.zst`).
    pub snapshot: SnapshotPackReport,
    /// Destination path of the generated canonical `kayo.toml`.
    pub manifest_path: PathBuf,
    /// Byte length of the generated canonical `kayo.toml`.
    pub manifest_bytes: u64,
    /// Number of `[[projection]]` entries in `kayo.toml`.
    pub manifest_projections: usize,
    /// Number of `[[check]]` entries in `kayo.toml`.
    pub manifest_checks: usize,
    /// Number of `[[property]]` entries in `kayo.toml`.
    pub manifest_properties: usize,
    /// Number of per-case `[policies]` entries in `kayo.toml`.
    pub manifest_policies: usize,
}

impl MigrateReport {
    /// Renders this migration report as pretty-printed JSON.
    ///
    /// # Errors
    /// Returns [`MigrateError::Json`] if serialization fails.
    pub fn render_json(&self) -> Result<String, MigrateError> {
        let mut out = serde_json::to_string_pretty(self)?;
        out.push('\n');
        Ok(out)
    }

    /// Renders this migration report as concise human-readable text.
    #[must_use]
    pub fn render_text(&self) -> String {
        let mode = if self.dry_run { "dry-run" } else { "migrated" };
        let mut out = String::new();
        let _ = writeln!(
            out,
            "migrate-corpus ({mode}): {} -> {}",
            self.source.display(),
            self.dest.display()
        );
        let _ = writeln!(
            out,
            "  copied: {} files ({} B) [core={}, ledger={}, controls/*.kore={}]",
            self.total_files_copied,
            self.bytes_copied,
            self.semantic_core_files,
            self.ledger_files,
            self.kore_inputs_copied
        );
        let _ = writeln!(
            out,
            "  skipped: {} sidecar TOMLs, {} legacy files in [{}]",
            self.sidecar_tomls_skipped,
            self.legacy_files_skipped,
            self.skipped_legacy_dirs.join(", ")
        );
        let _ = writeln!(
            out,
            "  snapshot {}: {} entries ({} B JSON -> {} B zst, {:.2}x, blake3 {})",
            self.snapshot.archive_path.display(),
            self.snapshot.total_entries,
            self.snapshot.source_json_bytes,
            self.snapshot.compressed_bytes,
            self.snapshot.compression_ratio,
            self.snapshot
                .checksum
                .get(..16)
                .unwrap_or(self.snapshot.checksum.as_str())
        );
        let _ = writeln!(
            out,
            "  manifest {}: {} B ({} projections, {} checks, {} properties, {} policies)",
            self.manifest_path.display(),
            self.manifest_bytes,
            self.manifest_projections,
            self.manifest_checks,
            self.manifest_properties,
            self.manifest_policies
        );
        out
    }
}

/// Packs all four frozen answer lanes (`answers/`, `answers-l2/`, `answers-llvm/`,
/// `answers-krust/`), pin files (`reference-k.pin`, `llvm-direct.pin`, `krust-direct.pin`),
/// and `kink.lock` summary from `source_corpus` into one `Postcard` + `Zstd` archive at
/// `dest_file` with an embedded `BLAKE3` integrity checksum.
///
/// The destination archive is written atomically via sibling temporary file, `sync_all`, and
/// `rename`.
///
/// # Errors
/// Returns [`MigrateError::MissingSourceDirectory`] if `source_corpus` does not exist,
/// [`MigrateError::Oracle`] if pin/answer/`kink.lock` parsing fails, or codec, compression, or
/// I/O errors when encoding or persisting the archive.
pub fn pack_snapshot_archive(
    source_corpus: &Path,
    dest_file: &Path,
) -> Result<SnapshotPackReport, MigrateError> {
    let (archive, report) = build_snapshot_archive(source_corpus, dest_file)?;
    archive.save_atomic(dest_file)?;
    Ok(report)
}

/// Loads a packed [`SnapshotArchive`] from `path`, decompresses its `Zstd` frame, decodes its
/// `Postcard` [`ArchiveEnvelope`], and verifies its schema version and embedded `BLAKE3`
/// integrity checksum via [`SnapshotArchive::load`].
///
/// # Errors
/// Returns [`MigrateError::Io`] if reading fails, [`MigrateError::UnsupportedSchemaVersion`] on
/// an unrecognized schema version, [`MigrateError::ChecksumMismatch`] if the embedded `BLAKE3`
/// checksum does not match, or [`MigrateError::Check`] for other integrity errors.
pub fn load_snapshot_archive(path: &Path) -> Result<SnapshotArchive, MigrateError> {
    SnapshotArchive::load(path).map_err(|err| map_snapshot_load_error(path, err))
}

fn map_snapshot_load_error(path: &Path, err: CheckError) -> MigrateError {
    match err {
        CheckError::Io(source) => MigrateError::Io {
            path: path.to_path_buf(),
            source,
        },
        CheckError::StoreIntegrity(ref msg) => {
            if let Some(rest) = msg.strip_prefix("snapshot archive checksum mismatch: expected ")
                && let Some((expected, actual)) = rest.split_once(", computed ")
            {
                return MigrateError::ChecksumMismatch {
                    path: path.to_path_buf(),
                    expected: expected.to_owned(),
                    actual: actual.to_owned(),
                };
            }
            if let Some(rest) = msg.strip_prefix("unsupported snapshot archive schema version ")
                && let Some((found_str, _)) = rest.split_once(' ')
                && let Ok(found) = found_str.parse::<u32>()
            {
                return MigrateError::UnsupportedSchemaVersion {
                    found,
                    expected: SNAPSHOT_ARCHIVE_SCHEMA_VERSION,
                };
            }
            MigrateError::Check(Box::new(err))
        }
        other => MigrateError::Check(Box::new(other)),
    }
}

/// Translates a legacy `k-rust` `FLOW.toml` manifest into a clean Kayo [`CorpusManifest`]
/// (`kayo.toml`) with `[[projection]]`, `[[check]]`, `[[property]]`, `[citations]`,
/// zero-sidecar `[[discover]]` for `controls/*/*.kore`, and per-case `JudgePolicy` overrides.
///
/// # Errors
/// Returns [`MigrateError::TomlParse`] if `flow_toml` is not valid TOML, or
/// [`MigrateError::InvalidManifest`] / [`MigrateError::Check`] if translated projections, checks,
/// properties, or judging policies fail validation.
pub fn translate_flow_manifest(flow_toml: &str) -> Result<CorpusManifest, MigrateError> {
    translate_flow_manifest_internal(flow_toml, None)
}

/// Executes a one-shot cutover from a legacy `k-rust` native corpus directory to a clean Kayo
/// semantics directory.
///
/// When `options.dry_run` is `true`, computes exact file counts, bytes copied, skipped sidecar
/// TOMLs, skipped legacy `adapters/`/`tools/` files, and snapshot compression statistics without
/// creating directories or writing any files.
///
/// When `options.dry_run` is `false`:
/// 1. Copies pure semantic core files (`kore.k`, `kore-syntax.k`, `MUTATIONS.toml`) and
///    obligations ledger files (`TICKETS.toml`, `OWED.toml`, `RULED.toml`, `DEFAULTS.toml`,
///    `BOUNDARY.toml`, `HOOK-PLAN.md`) when present.
/// 2. Copies only raw `.kore` files from `controls/`, explicitly skipping all `kore-k.toml`,
///    `kore-k.*.toml`, and `end.toml` sidecars as well as `adapters/` and `tools/`.
/// 3. Packs `snapshots/ref-k-7.1.337.zst` atomically with `BLAKE3` integrity checksum.
/// 4. Writes canonical `kayo.toml` atomically.
///
/// # Errors
/// Returns [`MigrateError`] if the source corpus is missing, manifest translation fails,
/// snapshot packing fails, or any file read/write fails.
pub fn migrate_corpus(options: &MigrateOptions) -> Result<MigrateReport, MigrateError> {
    if !options.source.is_dir() {
        return Err(MigrateError::MissingSourceDirectory {
            path: options.source.clone(),
        });
    }

    let mut semantic_core_files = 0_usize;
    let mut ledger_files = 0_usize;
    let mut bytes_copied = 0_u64;

    for name in SEMANTIC_CORE_FILES {
        if let Some(len) = copy_optional_root_file(&options.source, &options.dest, name, options.dry_run)? {
            semantic_core_files += 1;
            bytes_copied = bytes_copied.saturating_add(len);
        }
    }

    for name in LEDGER_FILES {
        if let Some(len) = copy_optional_root_file(&options.source, &options.dest, name, options.dry_run)? {
            ledger_files += 1;
            bytes_copied = bytes_copied.saturating_add(len);
        }
    }

    let controls_stats = migrate_controls_tree(&options.source, &options.dest, options.dry_run)?;
    bytes_copied = bytes_copied.saturating_add(controls_stats.bytes_copied);

    let (skipped_legacy_dirs, legacy_files_skipped) = scan_skipped_legacy_dirs(&options.source)?;

    let archive_path = options.dest.join(DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH);
    let (archive, snapshot_report) = build_snapshot_archive(&options.source, &archive_path)?;
    if !options.dry_run {
        archive.save_atomic(&archive_path)?;
    }

    let manifest = build_migrated_manifest(&options.source)?;
    let canonical_toml = manifest.to_canonical_toml()?;
    let manifest_path = options.dest.join("kayo.toml");
    let manifest_bytes = u64::try_from(canonical_toml.len()).unwrap_or(u64::MAX);
    if !options.dry_run {
        write_atomic(&manifest_path, canonical_toml.as_bytes())?;
    }

    let total_files_copied =
        semantic_core_files + ledger_files + controls_stats.kore_inputs_copied;

    Ok(MigrateReport {
        source: options.source.clone(),
        dest: options.dest.clone(),
        dry_run: options.dry_run,
        semantic_core_files,
        ledger_files,
        kore_inputs_copied: controls_stats.kore_inputs_copied,
        total_files_copied,
        bytes_copied,
        sidecar_tomls_skipped: controls_stats.sidecar_tomls_skipped,
        legacy_files_skipped,
        skipped_legacy_dirs,
        snapshot: snapshot_report,
        manifest_path,
        manifest_bytes,
        manifest_projections: manifest.projection.len(),
        manifest_checks: manifest.check.len(),
        manifest_properties: manifest.property.len(),
        manifest_policies: manifest.policies.len(),
    })
}

fn build_snapshot_archive(
    source_corpus: &Path,
    dest_file: &Path,
) -> Result<(SnapshotArchive, SnapshotPackReport), MigrateError> {
    if !source_corpus.is_dir() {
        return Err(MigrateError::MissingSourceDirectory {
            path: source_corpus.to_path_buf(),
        });
    }

    let archive = SnapshotArchive::pack_corpus_directory(source_corpus)?;
    let source_json_bytes = archive
        .entries
        .iter()
        .map(|entry| u64::try_from(entry.payload.len()).unwrap_or(u64::MAX))
        .fold(0_u64, u64::saturating_add);
    let encoded_bytes =
        u64::try_from(postcard::to_stdvec(&archive.to_envelope())?.len()).unwrap_or(u64::MAX);
    let compressed = archive.to_zstd_bytes(DEFAULT_SNAPSHOT_COMPRESSION_LEVEL)?;
    let compressed_bytes = u64::try_from(compressed.len()).unwrap_or(u64::MAX);

    let report = SnapshotPackReport {
        archive_path: dest_file.to_path_buf(),
        schema_version: archive.schema_version,
        checksum: archive.checksum.clone(),
        total_entries: archive.entry_count(),
        lane_counts: archive.lane_counts(),
        source_json_bytes,
        encoded_bytes,
        compressed_bytes,
        compression_ratio: compute_compression_ratio(source_json_bytes, compressed_bytes),
        has_kink_lock: archive.kink_lock.is_some(),
        pin_count: archive.pins.pin_count(),
    };

    Ok((archive, report))
}

#[expect(
    clippy::cast_precision_loss,
    reason = "display-only compression ratio tolerates f64 precision on byte counts"
)]
fn compute_compression_ratio(source_bytes: u64, compressed_bytes: u64) -> f64 {
    if source_bytes == 0 || compressed_bytes == 0 {
        1.0
    } else {
        (source_bytes as f64) / (compressed_bytes as f64)
    }
}

#[derive(Debug, Default)]
struct ControlsMigrationStats {
    kore_inputs_copied: usize,
    sidecar_tomls_skipped: usize,
    bytes_copied: u64,
}

fn copy_optional_root_file(
    source_dir: &Path,
    dest_dir: &Path,
    file_name: &str,
    dry_run: bool,
) -> Result<Option<u64>, MigrateError> {
    let src = source_dir.join(file_name);
    if !src.is_file() {
        return Ok(None);
    }
    let metadata = fs::metadata(&src).map_err(|source| MigrateError::Io {
        path: src.clone(),
        source,
    })?;
    let byte_len = metadata.len();
    if !dry_run {
        let bytes = fs::read(&src).map_err(|source| MigrateError::Io {
            path: src,
            source,
        })?;
        write_atomic(&dest_dir.join(file_name), &bytes)?;
    }
    Ok(Some(byte_len))
}

fn migrate_controls_tree(
    source_root: &Path,
    dest_root: &Path,
    dry_run: bool,
) -> Result<ControlsMigrationStats, MigrateError> {
    let controls_src = source_root.join("controls");
    if !controls_src.is_dir() {
        return Ok(ControlsMigrationStats::default());
    }

    let mut stats = ControlsMigrationStats::default();
    let mut stack = vec![controls_src];

    while let Some(dir) = stack.pop() {
        for entry_path in read_dir_sorted(&dir)? {
            if entry_path.is_dir() {
                stack.push(entry_path);
                continue;
            }
            if !entry_path.is_file() {
                continue;
            }
            if is_sidecar_toml(&entry_path) {
                stats.sidecar_tomls_skipped += 1;
                continue;
            }
            if entry_path.extension().and_then(OsStr::to_str) == Some("kore") {
                let rel = entry_path
                    .strip_prefix(source_root)
                    .unwrap_or(entry_path.as_path());
                let byte_len = fs::metadata(&entry_path)
                    .map_err(|source| MigrateError::Io {
                        path: entry_path.clone(),
                        source,
                    })?
                    .len();
                if !dry_run {
                    let bytes = fs::read(&entry_path).map_err(|source| MigrateError::Io {
                        path: entry_path.clone(),
                        source,
                    })?;
                    write_atomic(&dest_root.join(rel), &bytes)?;
                }
                stats.kore_inputs_copied += 1;
                stats.bytes_copied = stats.bytes_copied.saturating_add(byte_len);
            }
        }
    }

    Ok(stats)
}

fn is_sidecar_toml(path: &Path) -> bool {
    path.extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("toml"))
}

fn scan_skipped_legacy_dirs(source_root: &Path) -> Result<(Vec<String>, usize), MigrateError> {
    let mut skipped_dirs = Vec::new();
    let mut skipped_files = 0_usize;

    for dir_name in SKIPPED_LEGACY_DIRS {
        let dir = source_root.join(dir_name);
        if dir.is_dir() {
            skipped_dirs.push(dir_name.to_owned());
            skipped_files += count_files_recursively(&dir)?;
        }
    }

    Ok((skipped_dirs, skipped_files))
}

fn count_files_recursively(root: &Path) -> Result<usize, MigrateError> {
    let mut count = 0_usize;
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in read_dir_sorted(&dir)? {
            if entry.is_dir() {
                stack.push(entry);
            } else if entry.is_file() {
                count += 1;
            }
        }
    }
    Ok(count)
}

fn build_migrated_manifest(source_root: &Path) -> Result<CorpusManifest, MigrateError> {
    let flow_path = source_root.join("FLOW.toml");
    if flow_path.is_file() {
        let text = fs::read_to_string(&flow_path).map_err(|source| MigrateError::Io {
            path: flow_path,
            source,
        })?;
        return translate_flow_manifest_internal(&text, Some(source_root));
    }

    let spec = source_root.join("kore.k").is_file().then(|| SpecSection {
        entry: PathBuf::from("kore.k"),
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
    });
    let shared_def = spec
        .as_ref()
        .map_or_else(|| PathBuf::from("kore.k"), |s| s.entry.clone());

    Ok(CorpusManifest {
        spec,
        corpus: Some(CorpusSection {
            root: PathBuf::from("."),
        }),
        default_policy: Some(ManifestJudgePolicy {
            mode: ManifestJudgeMode::BaselineAgreement,
            reference: Some("baseline:kore".to_owned()),
            ..ManifestJudgePolicy::default()
        }),
        discover: vec![
            DiscoveryRule::new("controls/*/*.kore")
                .with_id_prefix("controls/")
                .with_shared_definition(shared_def),
        ],
        ..CorpusManifest::default()
    })
}

#[derive(Debug, Default, Deserialize)]
struct LegacyFlowManifest {
    spec: Option<LegacySpecSection>,
    #[serde(default)]
    end: Vec<LegacyEndEntry>,
    #[serde(default)]
    projection: Vec<LegacyProjectionEntry>,
    owed: Option<LegacyOwedSection>,
    ruled: Option<LegacyRuledSection>,
    citations: Option<LegacyCitationsSection>,
    #[serde(default)]
    same_theory: Vec<LegacySameTheoryEntry>,
    #[serde(default)]
    implementation: Vec<LegacyImplementationEntry>,
    #[serde(default)]
    check: Vec<LegacyCheckEntry>,
    #[serde(default)]
    waiver: Vec<LegacyWaiverEntry>,
}

#[derive(Debug, Deserialize)]
struct LegacySpecSection {
    entry: PathBuf,
    main_module: String,
    syntax_module: Option<String>,
}

#[derive(Debug, Deserialize)]
struct LegacyEndEntry {
    class: String,
    function: String,
    #[serde(default)]
    incomplete: bool,
}

#[derive(Debug, Deserialize)]
struct LegacyProjectionEntry {
    name: String,
    kind: String,
    #[serde(default)]
    compare: Vec<String>,
    target: Option<String>,
}

#[derive(Debug, Deserialize)]
struct LegacyOwedSection {
    programs: Option<LegacyProgramSource>,
    #[serde(default)]
    cases: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(untagged)]
enum LegacyProgramSource {
    File(String),
    List(Vec<String>),
}

#[derive(Debug, Deserialize)]
struct LegacyRuledSection {
    programs: Option<LegacyRuledSource>,
    #[serde(default)]
    cases: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(untagged)]
enum LegacyRuledSource {
    File(String),
    Strings(Vec<String>),
    Entries(Vec<LegacyRuledProgram>),
}

#[derive(Debug, Deserialize)]
struct LegacyRuledProgram {
    program: String,
    why: Option<String>,
}

#[derive(Debug, Deserialize)]
struct LegacyCitationsSection {
    form: String,
    required: Option<bool>,
    pattern: Option<String>,
}

#[derive(Debug, Deserialize)]
struct LegacySameTheoryEntry {
    program: String,
    same_theory_as: String,
    #[serde(default = "default_same_theory_relation")]
    relation: String,
}

#[derive(Debug, Deserialize)]
struct LegacyImplementationEntry {
    name: String,
    #[serde(default)]
    views: Vec<LegacyViewEntry>,
}

#[derive(Debug, Deserialize)]
struct LegacyViewEntry {
    projection: String,
}

#[derive(Debug, Deserialize)]
struct LegacyCheckEntry {
    name: String,
    projection: String,
    #[serde(default)]
    subjects: Vec<String>,
}

#[derive(Debug, Deserialize)]
struct LegacyWaiverEntry {
    check: String,
    program: Option<String>,
    cites: Option<String>,
    ticket: Option<String>,
    reason: Option<String>,
}

#[derive(Debug, Default, Deserialize)]
struct OwedProgramsFile {
    #[serde(default)]
    programs: Vec<String>,
}

#[derive(Debug, Default, Deserialize)]
struct RuledProgramsFile {
    #[serde(default)]
    programs: Vec<LegacyRuledProgram>,
}

fn default_same_theory_relation() -> String {
    "reorder".to_owned()
}

fn translate_flow_manifest_internal(
    flow_toml: &str,
    source_dir: Option<&Path>,
) -> Result<CorpusManifest, MigrateError> {
    let legacy: LegacyFlowManifest = toml::from_str(flow_toml).map_err(|source| {
        let location = source_dir.map_or_else(
            || "<inline FLOW.toml>".to_owned(),
            |dir| dir.join("FLOW.toml").display().to_string(),
        );
        MigrateError::TomlParse {
            location,
            source: Box::new(source),
        }
    })?;

    let spec = legacy.spec.map(|s| SpecSection {
        entry: s.entry,
        main_module: s.main_module,
        syntax_module: s.syntax_module,
    });
    let spec_id = derive_spec_id(spec.as_ref());
    let baseline_eval = format!("baseline:{spec_id}");

    let citations = legacy.citations.map(|c| {
        let pattern = c
            .pattern
            .or_else(|| Some(format!("{}:[A-Za-z0-9_-]+", c.form)));
        CitationConfig {
            form: c.form,
            required: c.required.unwrap_or(true),
            pattern,
        }
    });

    let mut projections = translate_projections(&legacy.projection, &legacy.end);
    let mut projection_names: BTreeSet<String> =
        projections.iter().map(|p| p.name.clone()).collect();

    let checks = translate_checks(
        &baseline_eval,
        &legacy.implementation,
        &legacy.check,
        &mut projections,
        &mut projection_names,
    );

    let properties = translate_same_theory_properties(
        &baseline_eval,
        &legacy.implementation,
        &legacy.same_theory,
        &projection_names,
    );

    let policies = translate_policies(
        &baseline_eval,
        legacy.owed.as_ref(),
        legacy.ruled.as_ref(),
        &legacy.waiver,
        source_dir,
    )?;

    let shared_def = spec
        .as_ref()
        .map_or_else(|| PathBuf::from("kore.k"), |s| s.entry.clone());
    let discover = vec![
        DiscoveryRule::new("controls/*/*.kore")
            .with_id_prefix("controls/")
            .with_shared_definition(shared_def),
    ];

    let manifest = CorpusManifest {
        spec,
        corpus: Some(CorpusSection {
            root: PathBuf::from("."),
        }),
        citations,
        default_policy: Some(ManifestJudgePolicy {
            mode: ManifestJudgeMode::BaselineAgreement,
            reference: Some(baseline_eval),
            ..ManifestJudgePolicy::default()
        }),
        projection: projections,
        check: checks,
        property: properties,
        discover,
        policies,
    };

    validate_translated_manifest(&manifest)?;
    Ok(manifest)
}

fn validate_translated_manifest(manifest: &CorpusManifest) -> Result<(), MigrateError> {
    let _ = manifest.resolve_projections()?;
    let _ = manifest.check_definitions()?;
    let _ = manifest.property_checks()?;
    if let Some(default_policy) = &manifest.default_policy {
        let _ = default_policy.to_judge_policy()?;
    }
    for policy in manifest.policies.values() {
        let _ = policy.to_judge_policy()?;
    }
    Ok(())
}

fn derive_spec_id(spec: Option<&SpecSection>) -> String {
    if let Some(section) = spec {
        if let Some(stem) = section
            .entry
            .file_stem()
            .and_then(OsStr::to_str)
            .filter(|s| !s.is_empty())
        {
            return stem.to_ascii_lowercase();
        }
        if !section.main_module.is_empty() {
            return section.main_module.to_ascii_lowercase();
        }
    }
    "kore".to_owned()
}

fn translate_projections(
    legacy_projections: &[LegacyProjectionEntry],
    legacy_ends: &[LegacyEndEntry],
) -> Vec<ManifestProjection> {
    let mut projections = Vec::new();
    let mut seen = BTreeSet::new();

    for entry in legacy_projections {
        if !seen.insert(entry.name.clone()) {
            continue;
        }
        let (kind, target) = match entry.kind.as_str() {
            "end" => {
                if let Some(cell) = entry.compare.first() {
                    (ManifestProjectionKind::Cell, Some(cell.clone()))
                } else {
                    (ManifestProjectionKind::CanonicalOutput, None)
                }
            }
            "accepts" => (ManifestProjectionKind::Classify, Some("accepts".to_owned())),
            "cell" => (
                ManifestProjectionKind::Cell,
                entry.target.clone().or_else(|| Some(entry.name.clone())),
            ),
            "canonical_output" => (ManifestProjectionKind::CanonicalOutput, None),
            "regex_citation" => (
                ManifestProjectionKind::RegexCitation,
                entry
                    .target
                    .clone()
                    .or_else(|| Some("[a-z]+:[A-Za-z0-9_-]+".to_owned())),
            ),
            other => (
                ManifestProjectionKind::Classify,
                entry.target.clone().or_else(|| Some(other.to_owned())),
            ),
        };
        projections.push(ManifestProjection {
            name: entry.name.clone(),
            kind,
            target,
        });
    }

    if !legacy_ends.is_empty() && seen.insert("end-class".to_owned()) {
        let mut classes: Vec<String> = Vec::new();
        for end in legacy_ends {
            let suffix = if end.incomplete { ":incomplete" } else { "" };
            classes.push(format!("{}:{}{suffix}", end.class, end.function));
        }
        projections.push(ManifestProjection {
            name: "end-class".to_owned(),
            kind: ManifestProjectionKind::Classify,
            target: Some(classes.join(",")),
        });
    }

    projections
}

fn ensure_projection_declared(
    name: &str,
    projections: &mut Vec<ManifestProjection>,
    names: &mut BTreeSet<String>,
) {
    if name == "canonical_output" || !names.insert(name.to_owned()) {
        return;
    }
    let (kind, target) = match name {
        "answer" => (ManifestProjectionKind::Cell, Some("answer".to_owned())),
        "kore-text" => (ManifestProjectionKind::Classify, Some("accepts".to_owned())),
        _ => (ManifestProjectionKind::Classify, Some(name.to_owned())),
    };
    projections.push(ManifestProjection {
        name: name.to_owned(),
        kind,
        target,
    });
}

fn translate_checks(
    baseline_eval: &str,
    implementations: &[LegacyImplementationEntry],
    legacy_checks: &[LegacyCheckEntry],
    projections: &mut Vec<ManifestProjection>,
    projection_names: &mut BTreeSet<String>,
) -> Vec<ManifestCheck> {
    let mut checks = Vec::new();
    let mut seen_names = BTreeSet::new();

    for imp in implementations {
        let adapter_eval = format_evaluator_name(&imp.name);
        let view_names: Vec<&str> = if imp.views.is_empty() {
            vec!["answer"]
        } else {
            imp.views.iter().map(|v| v.projection.as_str()).collect()
        };

        for proj_name in view_names {
            ensure_projection_declared(proj_name, projections, projection_names);
            let check_name = format!("{}-{proj_name}", imp.name);
            if seen_names.insert(check_name.clone()) {
                checks.push(ManifestCheck {
                    name: check_name,
                    projection: proj_name.to_owned(),
                    evaluators: vec![baseline_eval.to_owned(), adapter_eval.clone()],
                });
            }
        }
    }

    for entry in legacy_checks {
        ensure_projection_declared(&entry.projection, projections, projection_names);
        if !seen_names.insert(entry.name.clone()) {
            continue;
        }
        let evaluators = if entry.subjects.is_empty() {
            vec![baseline_eval.to_owned()]
        } else {
            entry
                .subjects
                .iter()
                .map(|subject| format_evaluator_name(subject))
                .collect()
        };
        checks.push(ManifestCheck {
            name: entry.name.clone(),
            projection: entry.projection.clone(),
            evaluators,
        });
    }

    checks
}

fn translate_same_theory_properties(
    baseline_eval: &str,
    implementations: &[LegacyImplementationEntry],
    same_theory: &[LegacySameTheoryEntry],
    projection_names: &BTreeSet<String>,
) -> Vec<ManifestProperty> {
    if same_theory.is_empty() {
        return Vec::new();
    }

    let projection = if projection_names.contains("answer") {
        "answer".to_owned()
    } else {
        "canonical_output".to_owned()
    };

    let mut evaluators = vec![baseline_eval.to_owned()];
    for imp in implementations {
        let supports_proj = imp.views.is_empty()
            || imp
                .views
                .iter()
                .any(|v| v.projection == projection || projection == "canonical_output");
        if supports_proj {
            evaluators.push(format_evaluator_name(&imp.name));
        }
    }

    let mut properties = Vec::with_capacity(same_theory.len());
    for (idx, entry) in same_theory.iter().enumerate() {
        let case_a = normalize_legacy_program_id(&entry.program);
        let case_b = normalize_legacy_program_id(&entry.same_theory_as);
        let rel = entry.relation.trim();
        let rel_label = if rel.is_empty() { "reorder" } else { rel };
        properties.push(ManifestProperty {
            name: format!("same-theory-{rel_label}-{:04}", idx + 1),
            projection: projection.clone(),
            relation: MetamorphicRelation::EquivalentOutputs,
            evaluators: evaluators.clone(),
            cases: vec![case_a, case_b],
        });
    }
    properties
}

fn translate_policies(
    baseline_eval: &str,
    owed: Option<&LegacyOwedSection>,
    ruled: Option<&LegacyRuledSection>,
    waivers: &[LegacyWaiverEntry],
    source_dir: Option<&Path>,
) -> Result<BTreeMap<String, ManifestJudgePolicy>, MigrateError> {
    let mut policies: BTreeMap<String, ManifestJudgePolicy> = BTreeMap::new();
    if let Some(owed_section) = owed {
        apply_owed_policies(owed_section, source_dir, &mut policies)?;
    }
    if let Some(ruled_section) = ruled {
        apply_ruled_policies(baseline_eval, ruled_section, source_dir, &mut policies)?;
    }
    apply_waiver_policies(baseline_eval, waivers, &mut policies);
    Ok(policies)
}

fn apply_owed_policies(
    owed_section: &LegacyOwedSection,
    source_dir: Option<&Path>,
    policies: &mut BTreeMap<String, ManifestJudgePolicy>,
) -> Result<(), MigrateError> {
    let mut owed_programs = owed_section.cases.clone();
    if let Some(programs) = &owed_section.programs {
        match programs {
            LegacyProgramSource::List(items) => owed_programs.extend(items.iter().cloned()),
            LegacyProgramSource::File(rel) => {
                if let Some(dir) = source_dir {
                    let path = dir.join(rel);
                    if path.is_file() {
                        let parsed: OwedProgramsFile = read_toml_file(&path)?;
                        owed_programs.extend(parsed.programs);
                    }
                }
            }
        }
    }
    for raw in owed_programs {
        let id = normalize_legacy_program_id(&raw);
        policies.insert(
            id,
            ManifestJudgePolicy {
                mode: ManifestJudgeMode::NonIncomplete,
                ..ManifestJudgePolicy::default()
            },
        );
    }
    Ok(())
}

fn apply_ruled_policies(
    baseline_eval: &str,
    ruled_section: &LegacyRuledSection,
    source_dir: Option<&Path>,
    policies: &mut BTreeMap<String, ManifestJudgePolicy>,
) -> Result<(), MigrateError> {
    let mut ruled_entries: Vec<LegacyRuledProgram> = ruled_section
        .cases
        .iter()
        .map(|program| LegacyRuledProgram {
            program: program.clone(),
            why: None,
        })
        .collect();
    if let Some(programs) = &ruled_section.programs {
        match programs {
            LegacyRuledSource::Strings(items) => {
                ruled_entries.extend(items.iter().map(|program| LegacyRuledProgram {
                    program: program.clone(),
                    why: None,
                }));
            }
            LegacyRuledSource::Entries(items) => {
                ruled_entries.extend(items.iter().map(|entry| LegacyRuledProgram {
                    program: entry.program.clone(),
                    why: entry.why.clone(),
                }));
            }
            LegacyRuledSource::File(rel) => {
                if let Some(dir) = source_dir {
                    let path = dir.join(rel);
                    if path.is_file() {
                        let parsed: RuledProgramsFile = read_toml_file(&path)?;
                        ruled_entries.extend(parsed.programs);
                    }
                }
            }
        }
    }
    for entry in ruled_entries {
        let id = normalize_legacy_program_id(&entry.program);
        let reason = match entry.why.as_deref() {
            Some(why) if !why.is_empty() => format!("ruled ({why})"),
            _ => "ruled".to_owned(),
        };
        policies.insert(
            id,
            ManifestJudgePolicy {
                mode: ManifestJudgeMode::BaselineAgreement,
                reference: Some(baseline_eval.to_owned()),
                waiver: Some(reason),
                ..ManifestJudgePolicy::default()
            },
        );
    }
    Ok(())
}

fn apply_waiver_policies(
    baseline_eval: &str,
    waivers: &[LegacyWaiverEntry],
    policies: &mut BTreeMap<String, ManifestJudgePolicy>,
) {
    for waiver in waivers {
        if waiver.check != "expectation" {
            continue;
        }
        let Some(program) = &waiver.program else {
            continue;
        };
        let id = normalize_legacy_program_id(program);
        policies.insert(
            id,
            ManifestJudgePolicy {
                mode: ManifestJudgeMode::BaselineAgreement,
                reference: Some(baseline_eval.to_owned()),
                waiver: Some(format_waiver_rationale(waiver)),
                ..ManifestJudgePolicy::default()
            },
        );
    }
}

fn format_waiver_rationale(waiver: &LegacyWaiverEntry) -> String {
    let mut parts = Vec::new();
    if let Some(cites) = &waiver.cites
        && !cites.is_empty()
    {
        parts.push(format!("[{cites}]"));
    }
    if let Some(ticket) = &waiver.ticket
        && !ticket.is_empty()
    {
        parts.push(format!("({ticket})"));
    }
    if let Some(reason) = &waiver.reason
        && !reason.is_empty()
    {
        parts.push(reason.clone());
    }
    if parts.is_empty() {
        "waived expectation".to_owned()
    } else {
        parts.join(" ")
    }
}

fn format_evaluator_name(name: &str) -> String {
    if name.starts_with("baseline:")
        || name.starts_with("mutant:")
        || name.starts_with("adapter:")
    {
        name.to_owned()
    } else {
        format!("adapter:{name}")
    }
}

fn normalize_legacy_program_id(raw: &str) -> String {
    let trimmed = raw.trim().trim_start_matches("./");
    let without_native = trimmed.strip_prefix("native/").unwrap_or(trimmed);
    if let Some(base) = without_native.strip_suffix("/kore-k.toml") {
        return base.to_owned();
    }
    if let Some(base) = without_native.strip_suffix("/end.toml") {
        return base.to_owned();
    }
    if let Some((parent, file_name)) = without_native.rsplit_once('/')
        && let Some(variant) = file_name
            .strip_prefix("kore-k.")
            .and_then(|s| s.strip_suffix(".toml"))
    {
        return format!("{parent}@{variant}");
    }
    without_native.to_owned()
}

fn read_toml_file<T>(path: &Path) -> Result<T, MigrateError>
where
    T: for<'de> Deserialize<'de>,
{
    let text = fs::read_to_string(path).map_err(|source| MigrateError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    toml::from_str(&text).map_err(|source| MigrateError::TomlParse {
        location: path.display().to_string(),
        source: Box::new(source),
    })
}

fn read_dir_sorted(dir: &Path) -> Result<Vec<PathBuf>, MigrateError> {
    let entries = fs::read_dir(dir).map_err(|source| MigrateError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    let mut paths = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|source| MigrateError::Io {
            path: dir.to_path_buf(),
            source,
        })?;
        paths.push(entry.path());
    }
    paths.sort();
    Ok(paths)
}

fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), MigrateError> {
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|source| MigrateError::Io {
        path: parent.to_path_buf(),
        source,
    })?;

    let file_name = path
        .file_name()
        .and_then(OsStr::to_str)
        .unwrap_or("artifact");
    let pid = std::process::id();
    let (tmp_path, mut file) = create_unique_temp_file(parent, file_name, pid)?;

    let write_res = file.write_all(bytes).and_then(|()| file.sync_all());
    drop(file);

    if let Err(source) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(MigrateError::Io {
            path: tmp_path,
            source,
        });
    }

    if let Err(source) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(MigrateError::Io {
            path: path.to_path_buf(),
            source,
        });
    }

    Ok(())
}

fn create_unique_temp_file(
    parent: &Path,
    file_name: &str,
    pid: u32,
) -> Result<(PathBuf, fs::File), MigrateError> {
    for _ in 0..MAX_TEMP_ATTEMPTS {
        let seq = ATOMIC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_path = parent.join(format!(".{file_name}.tmp.{pid}.{seq}"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
        {
            Ok(file) => return Ok((tmp_path, file)),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
            Err(source) => {
                return Err(MigrateError::Io {
                    path: tmp_path,
                    source,
                });
            }
        }
    }

    Err(MigrateError::Io {
        path: parent.to_path_buf(),
        source: io::Error::new(
            io::ErrorKind::AlreadyExists,
            "failed to allocate unique temporary file for atomic migration write",
        ),
    })
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use kayo_check::{
        CaseId, CorpusManifest, JudgeMode, MetamorphicRelation, ProjectionKind,
    };
    use tempfile::TempDir;

    use super::{
        ArchiveEnvelope, DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH, DEFAULT_SNAPSHOT_COMPRESSION_LEVEL,
        MigrateError, MigrateOptions, SNAPSHOT_ARCHIVE_SCHEMA_VERSION, load_snapshot_archive,
        migrate_corpus, pack_snapshot_archive, translate_flow_manifest,
    };
    use crate::oracle::AnswerLane;

    const SAMPLE_FLOW_TOML: &str = r#"
[spec]
entry = "kore.k"
main_module = "KORE-NATIVE"
syntax_module = "KORE-NATIVE-SYNTAX"
assume_joined = []

[corpus]
root = ".."

[[end]]
class = "finished"
function = "answerFinished"

[[end]]
class = "refused"
function = "answerRefused"
reason = "answerReason"

[[end]]
class = "refused"
function = "answerUnsupported"
reason = "answerReason"
incomplete = true

[[projection]]
name = "answer"
kind = "end"
compare = ["answer"]

[[projection]]
name = "kore-text"
kind = "accepts"

[owed]
programs = "OWED.toml"

[ruled]
programs = "RULED.toml"

[citations]
form = "kk"

[[same_theory]]
program = "native/controls/c6800-ac/kore-k.toml"
same_theory_as = "native/controls/c4682-orig/kore-k.toml"
relation = "reorder"

[[same_theory]]
program = "native/controls/c7747-escaped/kore-k.toml"
same_theory_as = "native/controls/c7746-plain/kore-k.toml"
relation = "reprint"

[[implementation]]
name = "reference-k-kore-k"
command = ["bun", "adapters/reference-k-kore-k.mts"]
answers = "answers/"
views = [{ projection = "answer", required = true }, { projection = "kore-text", required = true }]

[[implementation]]
name = "llvm-direct"
command = ["bun", "adapters/llvm-direct.mts"]
answers = "answers-llvm/"
views = [{ projection = "answer", required = true }]

[[check]]
name = "llvm-agrees-with-l1"
projection = "answer"
subjects = ["reference-k-kore-k", "llvm-direct"]

[[waiver]]
check = "expectation"
program = "native/controls/c7716-host-box/kore-k.toml"
cites = "example:int-pow-negative"
ticket = "unsupported:host-size"
reason = "host size box cap"
"#;

    fn seed_four_lane_answers_and_pins(root: &Path) {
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
            r#"{"answer":"{\"end\":\"final\",\"cells\":{\"answer\":\"done()\"},\"readings\":[]}\n","identity_sha256":"id-ref","request_sha256":"req-001","version":"kink-flow/implementation-answer/v1"}"#,
        )
        .expect("write answers/a1.json");

        fs::create_dir_all(root.join("answers-l2")).expect("mkdir answers-l2");
        fs::write(
            root.join("answers-l2/l2a.json"),
            r#"{"identity_sha256":"id-l2","request_sha256":"req-002","version":"kink-flow/implementation-call/v1"}"#,
        )
        .expect("write answers-l2/l2a.json");
        fs::write(
            root.join("answers-l2/l2b.json"),
            r#"{"answer":{"end":"final","cells":{"answer":"done(2)"}},"calls":["l2a"],"identity_sha256":"id-l2","request_sha256":"req-002","version":"kink-flow/implementation-calls-answer/v1"}"#,
        )
        .expect("write answers-l2/l2b.json");

        fs::create_dir_all(root.join("answers-llvm")).expect("mkdir answers-llvm");
        fs::write(
            root.join("answers-llvm/lv1.json"),
            r#"{"answer":{"end":"final","cells":{"answer":"done(3)"}},"calls":["x1"],"identity_sha256":"id-llvm","request_sha256":"req-003","version":"kink-flow/implementation-calls-answer/v1"}"#,
        )
        .expect("write answers-llvm/lv1.json");

        fs::create_dir_all(root.join("answers-krust")).expect("mkdir answers-krust");
        fs::write(
            root.join("answers-krust/k1.json"),
            r#"{"answer":"{\"end\":\"rejected\",\"message\":\"bad dv\"}\n","identity_sha256":"id-krust","request_sha256":"req-001","version":"kink-flow/implementation-answer/v1"}"#,
        )
        .expect("write answers-krust/k1.json");

        fs::write(
            root.join("kink.lock"),
            "schema = \"kink-flow-verdicts\"\n\
[run]\nprofile = \"no-z3\"\n\
[[run.mutation]]\nid = \"m-1\"\nstatus = \"killed\"\n\
[coverage.rules]\nopen = [\"rule:kore.k:10\"]\n",
        )
        .expect("write kink.lock");
    }

    fn seed_synthetic_legacy_corpus(root: &Path) {
        seed_four_lane_answers_and_pins(root);

        fs::write(root.join("kore.k"), "module KORE-NATIVE endmodule\n").expect("write kore.k");
        fs::write(
            root.join("kore-syntax.k"),
            "module KORE-NATIVE-SYNTAX endmodule\n",
        )
        .expect("write kore-syntax.k");
        fs::write(root.join("MUTATIONS.toml"), "[[mutation]]\nid = \"m1\"\n")
            .expect("write MUTATIONS.toml");
        fs::write(root.join("TICKETS.toml"), "[[ticket]]\nid = \"EX-1\"\n")
            .expect("write TICKETS.toml");
        fs::write(
            root.join("OWED.toml"),
            "programs = [\"native/controls/c1-sample/kore-k.toml\"]\n",
        )
        .expect("write OWED.toml");
        fs::write(
            root.join("RULED.toml"),
            "programs = [{ program = \"native/controls/c2-ruled/kore-k.toml\", why = \"p3\" }]\n",
        )
        .expect("write RULED.toml");
        fs::write(root.join("DEFAULTS.toml"), "# defaults\n").expect("write DEFAULTS.toml");
        fs::write(root.join("BOUNDARY.toml"), "# boundary\n").expect("write BOUNDARY.toml");
        fs::write(root.join("HOOK-PLAN.md"), "# hook plan\n").expect("write HOOK-PLAN.md");
        fs::write(root.join("FLOW.toml"), SAMPLE_FLOW_TOML).expect("write FLOW.toml");

        let c1 = root.join("controls/c1-sample");
        fs::create_dir_all(&c1).expect("mkdir c1-sample");
        fs::write(c1.join("c1-sample.kore"), "[] module C1 endmodule []\n")
            .expect("write c1-sample.kore");
        fs::write(c1.join("start.kore"), "a{}()\n").expect("write start.kore");
        fs::write(c1.join("kore-k.toml"), "# legacy sidecar\n").expect("write kore-k.toml");
        fs::write(c1.join("kore-k.alt.reading.toml"), "# legacy variant\n")
            .expect("write variant sidecar");
        fs::write(c1.join("end.toml"), "# legacy end sidecar\n").expect("write end.toml");

        let c2 = root.join("controls/c2-ruled");
        fs::create_dir_all(&c2).expect("mkdir c2-ruled");
        fs::write(c2.join("c2-ruled.kore"), "[] module C2 endmodule []\n")
            .expect("write c2-ruled.kore");
        fs::write(c2.join("kore-k.toml"), "# legacy sidecar 2\n").expect("write c2 kore-k.toml");

        fs::create_dir_all(root.join("adapters/sub")).expect("mkdir adapters");
        fs::write(root.join("adapters/reference-k-kore-k.mts"), "// legacy\n")
            .expect("write adapter");
        fs::write(root.join("adapters/sub/helper.mts"), "// legacy helper\n")
            .expect("write nested adapter");

        fs::create_dir_all(root.join("tools")).expect("mkdir tools");
        fs::write(root.join("tools/expect.ts"), "// legacy tool\n").expect("write tool");
    }

    #[test]
    fn snapshot_archive_round_trip_preserves_all_four_lanes_and_detects_tampering() {
        let dir = TempDir::new().expect("tempdir");
        let corpus_dir = dir.path().join("legacy");
        fs::create_dir_all(&corpus_dir).expect("mkdir legacy");
        seed_four_lane_answers_and_pins(&corpus_dir);

        let archive_path = dir.path().join("snapshots/ref-k-7.1.337.zst");
        let pack_report =
            pack_snapshot_archive(&corpus_dir, &archive_path).expect("pack archive succeeds");
        assert_eq!(pack_report.schema_version, SNAPSHOT_ARCHIVE_SCHEMA_VERSION);
        assert_eq!(pack_report.total_entries, 5);
        assert_eq!(pack_report.pin_count, 3);
        assert!(pack_report.has_kink_lock);
        assert_eq!(
            pack_report.lane_counts.get(&AnswerLane::ReferenceKHaskell),
            Some(&1)
        );
        assert_eq!(
            pack_report.lane_counts.get(&AnswerLane::ReferenceKL2),
            Some(&2)
        );
        assert_eq!(
            pack_report.lane_counts.get(&AnswerLane::ReferenceKLlvm),
            Some(&1)
        );
        assert_eq!(
            pack_report.lane_counts.get(&AnswerLane::KrustDirect),
            Some(&1)
        );

        let loaded = load_snapshot_archive(&archive_path).expect("load archive succeeds");
        assert_eq!(loaded.checksum, pack_report.checksum);
        assert_eq!(loaded.entry_count(), 5);
        assert_eq!(loaded.lane_counts(), pack_report.lane_counts);
        assert_eq!(loaded.lookup_by_request("req-001").len(), 2);
        assert_eq!(
            loaded
                .pins
                .reference_k
                .as_ref()
                .map(|pin| pin.version.as_str()),
            Some("7.1.337")
        );
        assert_eq!(
            loaded.kink_lock.as_ref().map(|lock| lock.mutation_count),
            Some(1)
        );

        // Tamper with a packed entry payload and re-compress without updating the BLAKE3 checksum.
        let mut tampered_envelope: ArchiveEnvelope = loaded.to_envelope();
        tampered_envelope.entries[0].payload.push(b' ');
        let encoded = postcard::to_stdvec(&tampered_envelope).expect("encode tampered envelope");
        let recompressed =
            zstd::bulk::compress(&encoded, DEFAULT_SNAPSHOT_COMPRESSION_LEVEL).expect("compress");
        fs::write(&archive_path, recompressed).expect("write tampered archive");

        let err = load_snapshot_archive(&archive_path);
        assert!(matches!(err, Err(MigrateError::ChecksumMismatch { .. })));
    }

    #[test]
    fn translate_flow_manifest_converts_legacy_sections_into_valid_corpus_manifest() {
        let manifest =
            translate_flow_manifest(SAMPLE_FLOW_TOML).expect("translate FLOW.toml succeeds");

        let spec = manifest.spec.as_ref().expect("spec section present");
        assert_eq!(spec.main_module, "KORE-NATIVE");
        assert_eq!(spec.syntax_module.as_deref(), Some("KORE-NATIVE-SYNTAX"));

        let citations = manifest
            .citations
            .as_ref()
            .expect("citations section present");
        assert_eq!(citations.form, "kk");
        assert!(citations.required);

        let projections = manifest
            .resolve_projections()
            .expect("projections resolve cleanly");
        assert_eq!(
            projections.get("answer"),
            Some(&ProjectionKind::Cell {
                name: "answer".to_owned()
            })
        );
        assert_eq!(
            projections.get("kore-text"),
            Some(&ProjectionKind::Classify {
                name: "accepts".to_owned()
            })
        );
        assert!(projections.contains_key("end-class"));

        let checks = manifest
            .check_definitions()
            .expect("checks resolve cleanly");
        assert_eq!(checks.len(), 4);
        assert!(checks.iter().any(|c| c.name == "reference-k-kore-k-answer"));
        assert!(checks.iter().any(|c| c.name == "llvm-agrees-with-l1"));

        let properties = manifest
            .property_checks()
            .expect("properties resolve cleanly");
        assert_eq!(properties.len(), 2);
        assert_eq!(properties[0].relation, MetamorphicRelation::EquivalentOutputs);
        assert_eq!(
            properties[0].cases,
            vec![
                CaseId("controls/c6800-ac".to_owned()),
                CaseId("controls/c4682-orig".to_owned()),
            ]
        );

        assert_eq!(manifest.discover.len(), 1);
        assert_eq!(manifest.discover[0].pattern, "controls/*/*.kore");

        let waived_policy = manifest
            .judge_policy_for(&CaseId("controls/c7716-host-box".to_owned()))
            .expect("waived policy resolves");
        assert!(
            waived_policy
                .waiver
                .as_deref()
                .is_some_and(|w| w.contains("example:int-pow-negative"))
        );

        let roundtrip_toml = manifest.to_canonical_toml().expect("encode kayo.toml");
        let reparsed = CorpusManifest::from_toml_str(&roundtrip_toml).expect("reparse kayo.toml");
        assert_eq!(reparsed, manifest);
    }

    #[test]
    fn migrate_corpus_end_to_end_copies_core_skips_sidecars_and_respects_dry_run() {
        let dir = TempDir::new().expect("tempdir");
        let source = dir.path().join("legacy-native");
        let dest = dir.path().join("kayo-kore");
        fs::create_dir_all(&source).expect("mkdir source");
        seed_synthetic_legacy_corpus(&source);

        // 1. Dry run reports exact counts without creating dest or writing any files.
        let dry_report = migrate_corpus(&MigrateOptions {
            source: source.clone(),
            dest: dest.clone(),
            dry_run: true,
        })
        .expect("dry-run migration succeeds");
        assert!(dry_report.dry_run);
        assert!(!dest.exists(), "dry-run must not create dest directory");
        assert_eq!(dry_report.semantic_core_files, 3);
        assert_eq!(dry_report.ledger_files, 6);
        assert_eq!(dry_report.kore_inputs_copied, 3);
        assert_eq!(dry_report.total_files_copied, 12);
        assert_eq!(dry_report.sidecar_tomls_skipped, 4);
        assert_eq!(dry_report.legacy_files_skipped, 3);
        assert_eq!(dry_report.skipped_legacy_dirs, vec!["adapters", "tools"]);
        assert_eq!(dry_report.snapshot.total_entries, 5);
        assert!(dry_report.bytes_copied > 0);

        // 2. Live migration writes semantic core, ledger, raw .kore controls, snapshot, and kayo.toml.
        let live_report = migrate_corpus(&MigrateOptions {
            source,
            dest: dest.clone(),
            dry_run: false,
        })
        .expect("live migration succeeds");
        assert!(!live_report.dry_run);
        assert_eq!(live_report.total_files_copied, dry_report.total_files_copied);
        assert_eq!(live_report.bytes_copied, dry_report.bytes_copied);
        assert_eq!(live_report.snapshot.checksum, dry_report.snapshot.checksum);

        // Pure semantic core and ledgers are present.
        for name in [
            "kore.k",
            "kore-syntax.k",
            "MUTATIONS.toml",
            "TICKETS.toml",
            "OWED.toml",
            "RULED.toml",
            "DEFAULTS.toml",
            "BOUNDARY.toml",
            "HOOK-PLAN.md",
            "kayo.toml",
        ] {
            assert!(dest.join(name).is_file(), "expected {name} in dest");
        }

        // Raw .kore controls are copied; sidecar TOMLs and legacy adapters/tools are absent.
        assert!(dest.join("controls/c1-sample/c1-sample.kore").is_file());
        assert!(dest.join("controls/c1-sample/start.kore").is_file());
        assert!(dest.join("controls/c2-ruled/c2-ruled.kore").is_file());
        assert!(!dest.join("controls/c1-sample/kore-k.toml").exists());
        assert!(!dest.join("controls/c1-sample/kore-k.alt.reading.toml").exists());
        assert!(!dest.join("controls/c1-sample/end.toml").exists());
        assert!(!dest.join("controls/c2-ruled/kore-k.toml").exists());
        assert!(!dest.join("adapters").exists());
        assert!(!dest.join("tools").exists());

        // Packed snapshot archive loads and passes BLAKE3 integrity verification.
        let archive = load_snapshot_archive(&dest.join(DEFAULT_SNAPSHOT_ARCHIVE_REL_PATH))
            .expect("packed archive loads cleanly");
        assert_eq!(archive.entry_count(), 5);

        // Generated kayo.toml loads cleanly, resolves OWED/RULED policies, and discovers controls.
        let manifest = CorpusManifest::load(&dest.join("kayo.toml")).expect("load kayo.toml");
        let discovered = manifest
            .discover_cases(&dest)
            .expect("discover migrated .kore controls");
        assert_eq!(discovered.len(), 3);

        let owed_policy = manifest
            .judge_policy_for(&CaseId("controls/c1-sample".to_owned()))
            .expect("owed policy resolves");
        assert_eq!(owed_policy.mode, JudgeMode::NonIncomplete);

        let ruled_policy = manifest
            .judge_policy_for(&CaseId("controls/c2-ruled".to_owned()))
            .expect("ruled policy resolves");
        assert_eq!(ruled_policy.waiver.as_deref(), Some("ruled (p3)"));
    }

    #[test]
    fn migrate_packed_archive_roundtrips_into_kayo_check_snapshot_oracle() {
        use kayo_check::{ProjectedValue, SnapshotOracle};

        let dir = TempDir::new().expect("tempdir");
        let corpus_dir = dir.path().join("legacy");
        fs::create_dir_all(&corpus_dir).expect("mkdir legacy");
        seed_four_lane_answers_and_pins(&corpus_dir);

        let archive_path = dir.path().join("snapshots/ref-k-7.1.337.zst");
        let pack_report =
            pack_snapshot_archive(&corpus_dir, &archive_path).expect("pack snapshot archive");

        let oracle =
            SnapshotOracle::load(&archive_path).expect("SnapshotOracle loads packed archive");
        assert_eq!(oracle.archive().checksum, pack_report.checksum);
        assert_eq!(oracle.archive().entry_count(), 5);
        assert_eq!(oracle.unique_request_count(), 3);

        let ref_entry = oracle
            .lookup_request_in_lane("req-001", AnswerLane::ReferenceKHaskell)
            .expect("lookup req-001 in ReferenceKHaskell");
        assert_eq!(
            SnapshotOracle::project_entry(
                ref_entry,
                &ProjectionKind::Cell {
                    name: "answer".to_owned(),
                },
            ),
            ProjectedValue::Text("done()".to_owned())
        );

        let l2_entry = oracle
            .lookup_request_in_lane("req-002", AnswerLane::ReferenceKL2)
            .expect("lookup req-002 prefers answer envelope over raw call");
        assert_eq!(l2_entry.file_stem, "l2b");
        assert_eq!(
            SnapshotOracle::project_entry(
                l2_entry,
                &ProjectionKind::Cell {
                    name: "answer".to_owned(),
                },
            ),
            ProjectedValue::Text("done(2)".to_owned())
        );
    }
}

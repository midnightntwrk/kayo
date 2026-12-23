//! Unified ruling catalogue validation, citation resolution, mutation premises, and staleness digests.
//!
//! This module provides four cohesive stages for specifications backed by a structured ruling
//! catalogue:
//!
//! 1. **Catalogue Loading & Validation** ([`load_and_validate_catalogue`]): loads every
//!    `cases/*/entry.toml` and `texts/*/entry.toml`, validates closed schemas, alias/cycle
//!    invariants, pinned external specs, numeric ID prefix uniqueness, and optional open-point
//!    parameter registry agreement.
//! 2. **Unified Citation & Label Resolution** ([`check_citations`]): resolves citations across K
//!    source modules, expected-end documents, default-choice tables (including compiled KORE
//!    sentence label verification), waivers, mutation suites, premise side-files, and review
//!    stamps, building a reverse [`CitationIndex`].
//! 3. **Canonical Meaning-Bearing Digests** ([`compute_ruling_digest`]): computes deterministic
//!    full and narrow SHA-256 and BLAKE3 digests over canonical JSON projections of catalogue
//!    entries, invariant to TOML formatting, comments, and key order.
//! 4. **Stale Evidence Detection** ([`detect_stale_evidence`]): compares two
//!    [`RulingDigestSnapshot`]s against a [`CitationIndex`] to identify the exact set of citing
//!    artefacts requiring review when any ruling's meaning changes or is removed.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use kayo_k_frontend::{CompileOptions, CompiledWorkspace};
use kayo_kore::{ContentDigest, Definition, Pattern};
use kayo_telemetry::NullTelemetrySink;
use serde::{Deserialize, Serialize};
use thiserror::Error;
use toml::Value;

// =============================================================================
// Shared Configuration, Errors, and Vocabulary
// =============================================================================

/// Maximum integer magnitude representable losslessly in IEEE-754 double-precision JSON (`2^53`).
const MAX_SAFE_JSON_INT: u64 = 1_u64 << 53;

const TOP_KEYS: &[&str] = &[
    "id",
    "kind",
    "family",
    "subject",
    "retro",
    "rests_on",
    "holds_under",
    "origin",
    "text",
    "ruling",
    "reading",
    "default",
    "disposition",
    "observe",
    "note",
    "rules",
];
const TEXT_KEYS: &[&str] = &[
    "files",
    "declaration",
    "kompile",
    "frontend",
    "frontend_difference",
];
const RULING_KEYS: &[&str] = &[
    "status",
    "reason",
    "basis",
    "kore",
    "finals",
    "finals_canonical",
    "statement",
    "form",
    "other",
    "sentences",
    "hook",
    "points",
    "interpreter",
    "unsupported_ticket",
    "separates",
    "refuses",
    "external_quote",
];
const KORE_KEYS: &[&str] = &[
    "statement",
    "basis",
    "end",
    "default_end",
    "open",
    "rests_on",
    "p3",
];
const READING_KEYS: &[&str] = &[
    "name",
    "statement",
    "finals",
    "finals_canonical",
    "answer",
    "consequence",
    "points",
    "kore",
    "value",
    "same_as",
];
const ALIAS_KEYS: &[&str] = &["name", "same_as"];
const CASE_ALIAS_KEYS: &[&str] = &["name", "same_as", "finals", "finals_canonical", "kore"];
const DEFAULT_KEYS: &[&str] = &[
    "parameter",
    "reading",
    "policy",
    "picks",
    "decided_by",
    "reason",
];
const POINT_DEFAULT_KEYS: &[&str] = &[
    "parameter",
    "reading",
    "policy",
    "picks",
    "decided_by",
    "reason",
    "point",
];
const EXTERNAL_QUOTE_KEYS: &[&str] = &["pin", "locator", "text", "verified"];
const NO_MODEL_PROOF_KEYS: &[&str] = &["nomodel", "under", "evidence", "certificate"];
const RULE_KIND_KEYS: &[&str] = &[
    "hook",
    "grammar",
    "validity",
    "attribute",
    "sort",
    "symbol",
];
const RULES_ALL_KEYS: &[&str] = &[
    "hook",
    "grammar",
    "validity",
    "attribute",
    "sort",
    "symbol",
    "undescribed",
];
const BASIS_KEYS: &[&str] = &["source", "locator", "quote"];
const DISPOSITION_KEYS: &[&str] = &["implementation", "is", "reason"];
const OBSERVE_KEYS: &[&str] = &["file", "contains", "absent"];
const NOTE_KEYS: &[&str] = &["implementation", "text"];
const END_KEYS: &[&str] = &[
    "finals",
    "open",
    "nomodel",
    "refused",
    "unsupported",
    "unwritable",
    "undetermined",
];
const STAMP_KEYS: &[&str] = &[
    "entry",
    "narrow",
    "kind",
    "dependent",
    "item",
    "encodes",
    "open",
];

const BASIS_SOURCES: &[&str] = &[
    "manual",
    "tutorial",
    "domains",
    "builtin-module",
    "kore-syntax",
    "kore-implicits",
    "prelude",
    "kompiled",
    "matching-logic",
];
const KOMPILE_STATUSES: &[&str] = &["accepts", "rejects", "not-run"];
const FRONTEND_STATUSES: &[&str] = &["as-ruled", "differs", "manual-silent"];
const FAMILIES: &[&str] = &[
    "steps",
    "priority",
    "equations",
    "connectives",
    "sorts",
    "attributes",
    "tokens",
    "frontend",
    "validity",
    "integers",
    "float",
    "strings",
    "collections",
    "kequal",
];
const IMPLEMENTATIONS: &[&str] = &["haskell", "llvm", "kcore", "kore.k"];
const INTERPRETER_STATES: &[&str] = &["outside", "refused", "unsupported", "not-run"];
const INTERPRETER_NAME: &str = "kore.k";
const OBSERVED_FILES: &[&str] = &["kore.txt", "kompile.txt"];
const READING_VALUES: &[&str] = &["some", "none", "some-or-none", "not-a-value", "nomodel"];
const NO_MODEL_PROOF_UNDER: &[&str] = &["strict", "default"];
const NO_MODEL_PROOF_EVIDENCE: &[&str] = &["argued", "certified", "proved", "unknown"];
const OPEN_POINT_STATUSES: &[&str] = &["decided", "undecided"];
const START_KORE_FILE: &str = "start.kore";

/// Configuration options controlling catalogue loading, schema checks, and citation resolution.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulingIndexOptions {
    /// Prefix introducing ruling citations (for example `"kk:"`).
    pub citation_prefix: String,
    /// Optional path to an open-point parameter registry file (for example `open-points.toml`).
    pub open_points_path: Option<PathBuf>,
    /// Optional path to a pinned external specifications file (defaults to `<root>/specs/SPECS.toml`).
    pub specs_path: Option<PathBuf>,
    /// Optional main module name used to qualify bare compiled rule labels.
    pub main_module: Option<String>,
    /// Optional expected `decided_by` authority string for default tables.
    pub expected_decided_by: Option<String>,
    /// Optional exact part-qualified entry citation required by `undetermined.entry`.
    pub expected_undetermined_entry: Option<String>,
    /// Require every catalogue entry to declare `family` whenever at least one entry declares it.
    pub enforce_family_if_present: bool,
    /// Optional repository root used to verify source-code stamp file paths and substrings.
    pub repo_root: Option<PathBuf>,
    /// Optional path to a mutation catalogue used to verify `ruling.separates` IDs on unsettled cases.
    pub separates_mutations_path: Option<PathBuf>,
}

impl Default for RulingIndexOptions {
    fn default() -> Self {
        Self {
            citation_prefix: "kk:".to_owned(),
            open_points_path: None,
            specs_path: None,
            main_module: None,
            expected_decided_by: None,
            expected_undetermined_entry: None,
            enforce_family_if_present: true,
            repo_root: None,
            separates_mutations_path: None,
        }
    }
}

impl RulingIndexOptions {
    /// Creates options configured with a custom citation prefix.
    #[must_use]
    pub fn with_citation_prefix(citation_prefix: impl Into<String>) -> Self {
        Self {
            citation_prefix: citation_prefix.into(),
            ..Self::default()
        }
    }
}

/// Errors returned when loading files, parsing TOML, hashing, or compiling specifications fails.
#[derive(Debug, Error)]
pub enum RulingIndexError {
    /// Filesystem I/O failure.
    #[error("ruling index I/O error at {path}: {source}")]
    Io {
        /// Path that failed to open or read.
        path: PathBuf,
        /// Underlying OS error.
        #[source]
        source: std::io::Error,
    },
    /// TOML syntax error.
    #[error("TOML parse error at {path}: {message}")]
    Toml {
        /// Path of the TOML file.
        path: PathBuf,
        /// Parser diagnostic message.
        message: String,
    },
    /// Value cannot be encoded in canonical JSON without loss of precision or type fidelity.
    #[error("canonical JSON refusal at {location}: {reason}")]
    CanonicalJsonRefusal {
        /// Field path inside the TOML document.
        location: String,
        /// Why the value was refused.
        reason: String,
    },
    /// Frontend compilation error while compiling a K specification for sentence label checks.
    #[error("frontend compilation failed for {path}: {message}")]
    FrontendCompile {
        /// Main `.k` entry file path.
        path: PathBuf,
        /// Frontend error message.
        message: String,
    },
}

// =============================================================================
// Part C — Pure-Rust SHA-256, Canonical JSON, and Ruling Digests
// =============================================================================

/// Pure-Rust FIPS 180-4 SHA-256 returning a 64-character lowercase hexadecimal string.
#[must_use]
pub fn sha256_hex(input: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4,
        0xab1c_5ed5, 0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe,
        0x9bdc_06a7, 0xc19b_f174, 0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f,
        0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da, 0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
        0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967, 0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc,
        0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85, 0xa2bf_e8a1, 0xa81a_664b,
        0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070, 0x19a4_c116,
        0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
        0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut state: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (input.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity((input.len() + 9).div_ceil(64) * 64);
    padded.extend_from_slice(input);
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    let mut schedule = [0_u32; 64];
    let (blocks, _) = padded.as_chunks::<64>();
    for chunk in blocks {
        for (idx, word) in schedule.iter_mut().take(16).enumerate() {
            let bytes = &chunk[idx * 4..idx * 4 + 4];
            *word = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        }
        for idx in 16..64 {
            let s0 = schedule[idx - 15].rotate_right(7)
                ^ schedule[idx - 15].rotate_right(18)
                ^ (schedule[idx - 15] >> 3);
            let s1 = schedule[idx - 2].rotate_right(17)
                ^ schedule[idx - 2].rotate_right(19)
                ^ (schedule[idx - 2] >> 10);
            schedule[idx] = schedule[idx - 16]
                .wrapping_add(s0)
                .wrapping_add(schedule[idx - 7])
                .wrapping_add(s1);
        }
        let [mut v0, mut v1, mut v2, mut v3, mut v4, mut v5, mut v6, mut v7] = state;
        for idx in 0..64 {
            let s1 = v4.rotate_right(6) ^ v4.rotate_right(11) ^ v4.rotate_right(25);
            let ch = (v4 & v5) ^ ((!v4) & v6);
            let t1 = v7
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[idx])
                .wrapping_add(schedule[idx]);
            let s0 = v0.rotate_right(2) ^ v0.rotate_right(13) ^ v0.rotate_right(22);
            let maj = (v0 & v1) ^ (v0 & v2) ^ (v1 & v2);
            let t2 = s0.wrapping_add(maj);
            v7 = v6;
            v6 = v5;
            v5 = v4;
            v4 = v3.wrapping_add(t1);
            v3 = v2;
            v2 = v1;
            v1 = v0;
            v0 = t1.wrapping_add(t2);
        }
        for (slot, delta) in state.iter_mut().zip([v0, v1, v2, v3, v4, v5, v6, v7]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut out = String::with_capacity(64);
    for word in state {
        let _ = write!(out, "{word:08x}");
    }
    out
}

/// BLAKE3 digest returning a 64-character lowercase hexadecimal string.
#[must_use]
pub fn blake3_hex(input: &[u8]) -> String {
    blake3::hash(input).to_hex().to_string()
}

/// Serializes a TOML value to canonical JSON matching `json.dumps(sort_keys=True,
/// separators=(",", ":"), ensure_ascii=False)`.
///
/// Object keys are sorted strictly by Unicode scalar code point, non-ASCII UTF-8 is emitted
/// verbatim, and floats, datetimes, and integers with `|n| > 2^53` are refused.
///
/// # Errors
/// Returns [`RulingIndexError::CanonicalJsonRefusal`] if the value contains a float, datetime,
/// or integer outside `[-2^53, 2^53]`.
pub fn canonical_json_from_toml(value: &Value) -> Result<String, RulingIndexError> {
    let mut out = String::new();
    write_canonical_json(value, "", &mut out)?;
    Ok(out)
}

fn write_canonical_json(
    value: &Value,
    location: &str,
    out: &mut String,
) -> Result<(), RulingIndexError> {
    match value {
        Value::Boolean(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Integer(n) => {
            if n.unsigned_abs() > MAX_SAFE_JSON_INT {
                return Err(RulingIndexError::CanonicalJsonRefusal {
                    location: location.to_owned(),
                    reason: format!("integer {n} exceeds safe JSON range 2^53"),
                });
            }
            let _ = write!(out, "{n}");
        }
        Value::Float(_) => {
            return Err(RulingIndexError::CanonicalJsonRefusal {
                location: location.to_owned(),
                reason: "floats are refused in canonical ruling JSON".to_owned(),
            });
        }
        Value::Datetime(_) => {
            return Err(RulingIndexError::CanonicalJsonRefusal {
                location: location.to_owned(),
                reason: "datetimes are refused in canonical ruling JSON".to_owned(),
            });
        }
        Value::String(s) => write_canonical_json_string(s, out),
        Value::Array(items) => {
            out.push('[');
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                let child_loc = format!("{location}[{idx}]");
                write_canonical_json(item, &child_loc, out)?;
            }
            out.push(']');
        }
        Value::Table(table) => {
            out.push('{');
            // UTF-8 byte order on valid Rust &str is identical to Unicode scalar code-point order.
            let mut keys: Vec<&String> = table.keys().collect();
            keys.sort_unstable();
            for (idx, key) in keys.into_iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_canonical_json_string(key, out);
                out.push(':');
                let child_loc = format!("{location}.{key}");
                if let Some(val) = table.get(key) {
                    write_canonical_json(val, &child_loc, out)?;
                }
            }
            out.push('}');
        }
    }
    Ok(())
}

fn write_canonical_json_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Full and narrow canonical digests (both SHA-256 and BLAKE3) for a single ruling entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RulingDigest {
    /// SHA-256 hex digest of the full canonical ruling JSON.
    pub full_sha256: String,
    /// BLAKE3 hex digest of the full canonical ruling JSON.
    pub full_blake3: String,
    /// SHA-256 hex digest of the narrow (meaning-bearing) canonical ruling JSON.
    pub narrow_sha256: String,
    /// BLAKE3 hex digest of the narrow (meaning-bearing) canonical ruling JSON.
    pub narrow_blake3: String,
}

fn build_full_ruling_value(entry: &toml::Table) -> Value {
    let mut ruling = entry
        .get("ruling")
        .cloned()
        .unwrap_or_else(|| Value::Table(toml::Table::new()));
    if let Value::Table(ref mut ruling_table) = ruling
        && let Some(Value::Array(quotes)) = ruling_table.get_mut("external_quote")
    {
        for quote in quotes.iter_mut() {
            if let Value::Table(q_table) = quote {
                q_table.remove("verified");
            }
        }
    }
    let reading = entry
        .get("reading")
        .cloned()
        .unwrap_or_else(|| Value::Array(Vec::new()));
    let mut root = toml::Table::new();
    root.insert("reading".to_owned(), reading);
    root.insert("ruling".to_owned(), ruling);
    Value::Table(root)
}

fn build_narrow_ruling_value(entry: &toml::Table) -> Value {
    let mut full = build_full_ruling_value(entry);
    if let Value::Table(ref mut root) = full
        && let Some(Value::Table(ruling_table)) = root.get_mut("ruling")
    {
        let is_settled = ruling_table
            .get("status")
            .and_then(Value::as_str)
            .is_some_and(|s| s == "settled");
        ruling_table.remove("basis");
        if is_settled {
            ruling_table.remove("reason");
        }
        if let Some(Value::Table(kore_table)) = ruling_table.get_mut("kore") {
            kore_table.remove("basis");
            kore_table.remove("p3");
        }
    }
    full
}

/// Computes canonical full and narrow SHA-256 and BLAKE3 digests for a parsed catalogue entry.
///
/// # Errors
/// Returns [`RulingIndexError::CanonicalJsonRefusal`] if any value inside `[ruling]` or
/// `[[reading]]` is a float, datetime, or integer beyond `2^53`.
pub fn compute_ruling_digest(entry: &toml::Table) -> Result<RulingDigest, RulingIndexError> {
    let full_json = canonical_json_from_toml(&build_full_ruling_value(entry))?;
    let narrow_json = canonical_json_from_toml(&build_narrow_ruling_value(entry))?;
    Ok(RulingDigest {
        full_sha256: sha256_hex(full_json.as_bytes()),
        full_blake3: blake3_hex(full_json.as_bytes()),
        narrow_sha256: sha256_hex(narrow_json.as_bytes()),
        narrow_blake3: blake3_hex(narrow_json.as_bytes()),
    })
}

/// Parses a TOML string representing a catalogue entry and computes its [`RulingDigest`].
///
/// # Errors
/// Returns [`RulingIndexError::Toml`] if parsing fails, or
/// [`RulingIndexError::CanonicalJsonRefusal`] if canonical JSON refuses a value.
pub fn compute_ruling_digest_from_toml_str(
    source: &str,
    path_label: &Path,
) -> Result<RulingDigest, RulingIndexError> {
    let table: toml::Table = toml::from_str(source).map_err(|err| RulingIndexError::Toml {
        path: path_label.to_path_buf(),
        message: err.to_string(),
    })?;
    compute_ruling_digest(&table)
}

/// Reads an `entry.toml` file from disk and computes its [`RulingDigest`].
///
/// # Errors
/// Returns [`RulingIndexError`] on I/O, TOML parse, or canonical JSON refusal errors.
pub fn compute_ruling_digest_from_file(path: &Path) -> Result<RulingDigest, RulingIndexError> {
    let text = fs::read_to_string(path).map_err(|source| RulingIndexError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    compute_ruling_digest_from_toml_str(&text, path)
}

// =============================================================================
// Part A — Ruling Catalogue Loader & Validator
// =============================================================================

/// Entry category in a ruling catalogue.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum EntryKind {
    /// Executable case entry (`cases/<id>/entry.toml`).
    Case,
    /// Specification text entry (`texts/<id>/entry.toml`).
    Text,
}

impl EntryKind {
    const fn dir_name(self) -> &'static str {
        match self {
            Self::Case => "cases",
            Self::Text => "texts",
        }
    }

    const fn as_str(self) -> &'static str {
        match self {
            Self::Case => "case",
            Self::Text => "text",
        }
    }

    const fn id_prefix_char(self) -> char {
        match self {
            Self::Case => 'c',
            Self::Text => 't',
        }
    }
}

/// Resolution status of a catalogue ruling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RulingStatus {
    /// Ruling is settled with a single answer or statement.
    Settled,
    /// Ruling is unsettled with two or more competing readings.
    Unsettled,
}

impl RulingStatus {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Settled => "settled",
            Self::Unsettled => "unsettled",
        }
    }
}

/// Cause category of a catalogue validation diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CatalogueFaultCause {
    /// Entry-level schema or structural fault.
    Schema,
    /// Open-point registry agreement fault.
    Registry,
    /// Package-wide invariant fault (cycles, numeric ID clashes, registry row errors).
    Package,
}

/// Single diagnostic produced while validating a ruling catalogue.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CatalogueFault {
    /// Relative entry directory or package scope label.
    pub scope: String,
    /// Broad fault category.
    pub cause: CatalogueFaultCause,
    /// Short machine-readable fault code.
    pub code: String,
    /// Human-readable explanation.
    pub message: String,
}

/// Indexed metadata for a single validated catalogue entry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CatalogueEntry {
    /// Bare directory identifier (for example `"rule-slug"`).
    pub id: String,
    /// Prefixed full ruling identifier (for example `"spec:rule-slug"`).
    pub full_id: String,
    /// Entry kind (`case` or `text`).
    pub kind: EntryKind,
    /// Ruling status (`settled` or `unsettled`), if validly declared.
    pub status: Option<RulingStatus>,
    /// Relative directory label (`cases/<id>` or `texts/<id>`).
    pub relative_dir: String,
    /// Path to `entry.toml` on disk.
    pub entry_path: PathBuf,
    /// Direct `rests_on` ruling citations.
    pub rests_on: Vec<String>,
    /// Direct `holds_under` ruling citations.
    pub holds_under: Vec<String>,
    /// All reading names declared by `[[reading]]` tables.
    pub reading_names: Vec<String>,
    /// All canonical reading IDs (`<prefix><id>#<reading>` or `<prefix><id>/<point>#<reading>`).
    pub reading_ids: Vec<String>,
    /// Canonical full and narrow digests (if computable).
    pub digest: Option<RulingDigest>,
}

/// Resolved citation target inside a [`RulingCatalogue`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ResolvedCitationKind {
    /// Direct entry citation (`<prefix><id>`).
    Entry,
    /// Part-qualified entry citation (`<prefix><id> (N)`).
    PartQualifiedEntry,
    /// Reading citation (`<prefix><id>#<reading>` or `<prefix><id>/<point>#<reading>`).
    Reading,
    /// Short numeric-prefix entry citation in prose (`<prefix>t100`).
    ShortNumericEntry,
}

/// Result of resolving a raw citation token against a [`RulingCatalogue`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ResolvedCitation {
    /// Canonical full entry ID owning the citation (always `<prefix><id>`).
    pub entry_id: String,
    /// Classification of the citation form.
    pub kind: ResolvedCitationKind,
}

/// Validated ruling catalogue index supporting fast entry, reading, and part-qualified resolution.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulingCatalogue {
    /// Configured citation prefix (for example `"kk:"`).
    pub citation_prefix: String,
    /// All loaded entries keyed by canonical full entry ID (`<prefix><id>`).
    pub entries: BTreeMap<String, CatalogueEntry>,
    /// Lookup from bare entry ID (`<id>`) to canonical full entry ID (`<prefix><id>`).
    pub bare_to_full: BTreeMap<String, String>,
    /// Lookup from unambiguous short numeric prefix (`cNN` / `tNN`) to canonical full entry ID.
    pub short_to_full: BTreeMap<String, String>,
    /// Lookup from reading ID (`<prefix><id>#<reading>` or `<prefix><id>/<point>#<reading>`)
    /// to owning canonical full entry ID.
    pub reading_to_entry: BTreeMap<String, String>,
    /// Number of entries under `cases/`.
    pub case_count: usize,
    /// Number of entries under `texts/`.
    pub text_count: usize,
    /// Number of settled entries.
    pub settled_count: usize,
    /// Number of unsettled entries.
    pub unsettled_count: usize,
    /// Number of open-point registry rows validated (0 if no registry was provided).
    pub registry_row_count: usize,
}

impl RulingCatalogue {
    /// Resolves a citation string against the catalogue.
    ///
    /// Supports exact entry IDs (`<prefix><id>`), reading IDs (`<prefix><id>#<reading>` and
    /// `<prefix><id>/<point>#<reading>`), optional part-qualified entry IDs (`<prefix><id> (N)`),
    /// and optional short numeric IDs (`<prefix>t100`) when `allow_short_numeric` is `true`.
    #[must_use]
    pub fn resolve_citation(
        &self,
        raw: &str,
        allow_part_qualified: bool,
        allow_reading: bool,
        allow_short_numeric: bool,
    ) -> Option<ResolvedCitation> {
        let body = raw.strip_prefix(&self.citation_prefix)?;
        if body.is_empty() {
            return None;
        }
        if allow_reading && self.reading_to_entry.contains_key(raw) {
            return self.reading_to_entry.get(raw).map(|owner| ResolvedCitation {
                entry_id: owner.clone(),
                kind: ResolvedCitationKind::Reading,
            });
        }
        if self.entries.contains_key(raw) {
            return Some(ResolvedCitation {
                entry_id: raw.to_owned(),
                kind: ResolvedCitationKind::Entry,
            });
        }
        if allow_part_qualified && let Some((head, tail)) = raw.split_once(" (") {
            let trimmed_tail = tail.trim_end();
            if trimmed_tail.ends_with(')') && self.entries.contains_key(head) {
                return Some(ResolvedCitation {
                    entry_id: head.to_owned(),
                    kind: ResolvedCitationKind::PartQualifiedEntry,
                });
            }
        }
        if allow_short_numeric {
            if let Some(full) = self.short_to_full.get(body) {
                return Some(ResolvedCitation {
                    entry_id: full.clone(),
                    kind: ResolvedCitationKind::ShortNumericEntry,
                });
            }
            if allow_reading && let Some((lhs, reading)) = body.split_once('#') {
                let (short_id, point_opt) = lhs.split_once('/').map_or((lhs, None), |(s, p)| (s, Some(p)));
                if let Some(full) = self.short_to_full.get(short_id) {
                    let expanded = match point_opt {
                        Some(pt) => format!("{full}/{pt}#{reading}"),
                        None => format!("{full}#{reading}"),
                    };
                    if let Some(owner) = self.reading_to_entry.get(&expanded) {
                        return Some(ResolvedCitation {
                            entry_id: owner.clone(),
                            kind: ResolvedCitationKind::Reading,
                        });
                    }
                }
            }
        }
        None
    }

    /// Returns whether `raw` is a known entry ID (`<prefix><id>`).
    #[must_use]
    pub fn contains_entry(&self, raw: &str) -> bool {
        self.entries.contains_key(raw)
    }

    /// Returns whether `raw` is a known reading ID (`<prefix><id>[/<point>]#<reading>`).
    #[must_use]
    pub fn contains_reading(&self, raw: &str) -> bool {
        self.reading_to_entry.contains_key(raw)
    }

    /// Returns whether a reading name belongs to the entry named by `full_entry_id`.
    #[must_use]
    pub fn entry_has_reading_name(&self, full_entry_id: &str, reading_name: &str) -> bool {
        self.entries
            .get(full_entry_id)
            .is_some_and(|e| e.reading_names.iter().any(|name| name == reading_name))
    }

    /// Builds a [`RulingDigestSnapshot`] from all entries in this catalogue.
    #[must_use]
    pub fn snapshot(&self) -> RulingDigestSnapshot {
        RulingDigestSnapshot::from_catalogue(self)
    }
}

/// Outcome of loading and validating a ruling catalogue.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CatalogueValidationReport {
    /// Loaded catalogue index (populated even when faults are present for further reporting).
    pub catalogue: RulingCatalogue,
    /// All schema, registry, and package validation faults discovered.
    pub faults: Vec<CatalogueFault>,
}

impl CatalogueValidationReport {
    /// Returns `true` when zero faults were found.
    #[must_use]
    pub fn is_valid(&self) -> bool {
        self.faults.is_empty()
    }
}

struct RawEntry {
    id: String,
    full_id: String,
    dir_kind: EntryKind,
    relative_dir: String,
    abs_dir: PathBuf,
    entry_path: PathBuf,
    table: Option<toml::Table>,
    parse_fault: Option<String>,
}

struct ValidationContext<'a> {
    prefix: &'a str,
    prefix_word: String,
    options: &'a RulingIndexOptions,
    entries_by_bare: BTreeMap<String, usize>,
    raw_entries: Vec<RawEntry>,
    statuses: BTreeMap<String, Option<RulingStatus>>,
    parameters: BTreeMap<String, Vec<String>>,
    family_required: bool,
    spec_names: Option<BTreeSet<String>>,
    spec_fault: Option<String>,
    mutation_ids: Option<BTreeSet<String>>,
    registry_rows: Option<Vec<toml::Table>>,
    registry_fault: Option<String>,
}

impl ValidationContext<'_> {
    fn entry_table(&self, bare_id: &str) -> Option<&toml::Table> {
        let &idx = self.entries_by_bare.get(bare_id)?;
        self.raw_entries[idx].table.as_ref()
    }

    fn named_bare<'b>(&self, value: &'b str) -> Option<&'b str> {
        let bare = value.strip_prefix(self.prefix)?;
        self.entries_by_bare.contains_key(bare).then_some(bare)
    }

    fn status_of_full(&self, full_id: &str) -> Option<RulingStatus> {
        let bare = full_id.strip_prefix(self.prefix)?;
        self.statuses.get(bare).copied().flatten()
    }

    fn has_bare(&self, bare_id: &str) -> bool {
        self.entries_by_bare.contains_key(bare_id)
    }
}

/// Loads and validates every entry in a ruling catalogue under `root`.
///
/// Auto-detects `cases/` and `texts/` directories under `root`, validates every `entry.toml`,
/// checks `rests_on` acyclicity and numeric ID uniqueness (including `controls/` and
/// `native/controls/` when present), validates external quote pins against `specs/SPECS.toml`,
/// and validates 1-to-1 registry agreement when `options.open_points_path` is provided.
///
/// # Errors
/// Returns [`RulingIndexError`] only on unexpected top-level I/O failures reading directories.
/// Entry-level parse/schema/registry violations are reported inside [`CatalogueValidationReport::faults`].
#[expect(
    clippy::too_many_lines,
    reason = "top-level catalogue loader coordinates entry discovery, package invariants, and validation"
)]
pub fn load_and_validate_catalogue(
    root: &Path,
    options: &RulingIndexOptions,
) -> Result<CatalogueValidationReport, RulingIndexError> {
    let prefix = options.citation_prefix.as_str();
    let prefix_word = prefix.trim_end_matches(':').to_ascii_lowercase();
    let mut raw_entries = Vec::new();
    let mut entries_by_bare = BTreeMap::new();
    let mut statuses = BTreeMap::new();
    let mut faults = Vec::new();

    for dir_kind in [EntryKind::Text, EntryKind::Case] {
        let sub_dir = root.join(dir_kind.dir_name());
        if !sub_dir.is_dir() {
            continue;
        }
        let mut names = list_child_dirs(&sub_dir)?;
        names.sort();
        for name in names {
            let abs_dir = sub_dir.join(&name);
            let entry_path = abs_dir.join("entry.toml");
            let relative_dir = format!("{}/{name}", dir_kind.dir_name());
            let full_id = format!("{prefix}{name}");
            let (table, parse_fault) = if entry_path.is_file() {
                match fs::read_to_string(&entry_path) {
                    Ok(content) => match toml::from_str::<toml::Table>(&content) {
                        Ok(tbl) => (Some(tbl), None),
                        Err(err) => (None, Some(format!("entry.toml does not parse: {err}"))),
                    },
                    Err(err) => (None, Some(format!("entry.toml could not be read: {err}"))),
                }
            } else {
                (None, Some("no entry.toml".to_owned()))
            };
            let status = table
                .as_ref()
                .and_then(|t| t.get("ruling"))
                .and_then(Value::as_table)
                .and_then(|r| r.get("status"))
                .and_then(Value::as_str)
                .and_then(parse_status);
            let idx = raw_entries.len();
            if entries_by_bare.contains_key(&name) {
                faults.push(CatalogueFault {
                    scope: relative_dir.clone(),
                    cause: CatalogueFaultCause::Package,
                    code: "duplicate-id".to_owned(),
                    message: format!("duplicate entry id {name} across cases/ and texts/"),
                });
            } else {
                entries_by_bare.insert(name.clone(), idx);
            }
            statuses.insert(name.clone(), status);
            raw_entries.push(RawEntry {
                id: name,
                full_id,
                dir_kind,
                relative_dir,
                abs_dir,
                entry_path,
                table,
                parse_fault,
            });
        }
    }

    let family_required = options.enforce_family_if_present
        && raw_entries
            .iter()
            .any(|e| e.table.as_ref().is_some_and(|t| t.contains_key("family")));

    let mut parameters: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for raw in &raw_entries {
        if let Some(table) = &raw.table {
            for d in defaults_of(table) {
                if let Some(param) = table_nonempty_str(d, "parameter") {
                    parameters
                        .entry(param.to_owned())
                        .or_default()
                        .push(raw.id.clone());
                }
            }
        }
    }

    // Load specs/SPECS.toml if present (or explicit options.specs_path).
    let specs_path = options
        .specs_path
        .clone()
        .unwrap_or_else(|| root.join("specs").join("SPECS.toml"));
    let (spec_names, spec_fault) = load_specs_file(&specs_path);

    // Load optional MUTATIONS.toml for ruling.separates check.
    let mutation_ids = load_optional_mutation_ids(root, options.separates_mutations_path.as_deref());

    // Load optional open-points registry.
    let (registry_rows, registry_fault) = match &options.open_points_path {
        Some(path) => load_open_points_registry(path),
        None => (None, None),
    };

    let ctx = ValidationContext {
        prefix,
        prefix_word,
        options,
        entries_by_bare,
        raw_entries,
        statuses,
        parameters,
        family_required,
        spec_names,
        spec_fault,
        mutation_ids,
        registry_rows,
        registry_fault,
    };

    if let Some(ref reg_fault) = ctx.registry_fault {
        faults.push(CatalogueFault {
            scope: "open-points".to_owned(),
            cause: CatalogueFaultCause::Package,
            code: "registry-parse".to_owned(),
            message: reg_fault.clone(),
        });
    }
    if let Some(ref rows) = ctx.registry_rows {
        for msg in validate_registry_rows(&ctx, rows) {
            faults.push(CatalogueFault {
                scope: "open-points".to_owned(),
                cause: CatalogueFaultCause::Package,
                code: "registry-rows".to_owned(),
                message: msg,
            });
        }
    }
    for cycle in detect_rests_on_cycles(&ctx) {
        let rendered = cycle
            .iter()
            .map(|id| format!("{prefix}{id}"))
            .collect::<Vec<_>>()
            .join(" -> ");
        faults.push(CatalogueFault {
            scope: "rests_on".to_owned(),
            cause: CatalogueFaultCause::Package,
            code: "rests-on-cycle".to_owned(),
            message: format!("cycle in rests_on graph: {rendered}"),
        });
    }
    for clash in detect_numeric_id_clashes(root)? {
        faults.push(CatalogueFault {
            scope: "ids".to_owned(),
            cause: CatalogueFaultCause::Package,
            code: "id-number-clash".to_owned(),
            message: clash,
        });
    }

    for raw in &ctx.raw_entries {
        if let Some(ref table) = raw.table {
            validate_entry_schema(&ctx, raw, table, &mut faults);
            if let Some(ref rows) = ctx.registry_rows {
                validate_entry_registry(&ctx, raw, table, rows, &mut faults);
            }
        } else {
            faults.push(CatalogueFault {
                scope: raw.relative_dir.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "parse".to_owned(),
                message: raw
                    .parse_fault
                    .clone()
                    .unwrap_or_else(|| "no entry.toml".to_owned()),
            });
        }
    }

    let catalogue = build_catalogue_index(&ctx, &mut faults);
    Ok(CatalogueValidationReport { catalogue, faults })
}

fn build_catalogue_index(
    ctx: &ValidationContext<'_>,
    faults: &mut Vec<CatalogueFault>,
) -> RulingCatalogue {
    let mut catalogue = RulingCatalogue {
        citation_prefix: ctx.prefix.to_owned(),
        registry_row_count: ctx.registry_rows.as_ref().map_or(0, Vec::len),
        ..RulingCatalogue::default()
    };
    let mut short_candidates: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for raw in &ctx.raw_entries {
        match raw.dir_kind {
            EntryKind::Case => catalogue.case_count += 1,
            EntryKind::Text => catalogue.text_count += 1,
        }
        let status = ctx.statuses.get(&raw.id).copied().flatten();
        match status {
            Some(RulingStatus::Settled) => catalogue.settled_count += 1,
            Some(RulingStatus::Unsettled) => catalogue.unsettled_count += 1,
            None => {}
        }
        let (rests_on, holds_under, reading_names, reading_ids, digest) =
            if let Some(ref table) = raw.table {
                let rests = string_list(table.get("rests_on")).unwrap_or_default();
                let holds = string_list(table.get("holds_under")).unwrap_or_default();
                let rnames = readings_of(table)
                    .into_iter()
                    .filter_map(|r| table_nonempty_str(r, "name").map(str::to_owned))
                    .collect::<Vec<_>>();
                let rids = reading_ids_of(ctx.prefix, &raw.id, table)
                    .into_iter()
                    .map(|(hyp, _)| hyp)
                    .collect::<Vec<_>>();
                let digest = match compute_ruling_digest(table) {
                    Ok(d) => Some(d),
                    Err(err) => {
                        faults.push(CatalogueFault {
                            scope: raw.relative_dir.clone(),
                            cause: CatalogueFaultCause::Schema,
                            code: "digest-refusal".to_owned(),
                            message: err.to_string(),
                        });
                        None
                    }
                };
                (rests, holds, rnames, rids, digest)
            } else {
                (Vec::new(), Vec::new(), Vec::new(), Vec::new(), None)
            };

        for rid in &reading_ids {
            catalogue
                .reading_to_entry
                .insert(rid.clone(), raw.full_id.clone());
        }
        if let Some((short_prefix, _)) = raw.id.split_once('-')
            && is_numeric_short_id(short_prefix)
        {
            short_candidates
                .entry(short_prefix.to_owned())
                .or_default()
                .push(raw.full_id.clone());
        }
        catalogue
            .bare_to_full
            .insert(raw.id.clone(), raw.full_id.clone());
        catalogue.entries.insert(
            raw.full_id.clone(),
            CatalogueEntry {
                id: raw.id.clone(),
                full_id: raw.full_id.clone(),
                kind: raw.dir_kind,
                status,
                relative_dir: raw.relative_dir.clone(),
                entry_path: raw.entry_path.clone(),
                rests_on,
                holds_under,
                reading_names,
                reading_ids,
                digest,
            },
        );
    }

    for (short, owners) in short_candidates {
        if owners.len() == 1 {
            catalogue.short_to_full.insert(short, owners[0].clone());
        }
    }
    catalogue
}

fn load_specs_file(path: &Path) -> (Option<BTreeSet<String>>, Option<String>) {
    if !path.is_file() {
        return (
            None,
            Some(
                "no specs/SPECS.toml in the package, whose [[spec]] rows ruling.external_quote pins name"
                    .to_owned(),
            ),
        );
    }
    match fs::read_to_string(path) {
        Ok(text) => match toml::from_str::<toml::Table>(&text) {
            Ok(doc) => match doc.get("spec") {
                None => (Some(BTreeSet::new()), None),
                Some(Value::Array(arr)) => {
                    let names = arr
                        .iter()
                        .filter_map(Value::as_table)
                        .filter_map(|t| table_nonempty_str(t, "name").map(str::to_owned))
                        .collect();
                    (Some(names), None)
                }
                Some(_) => (
                    None,
                    Some("specs/SPECS.toml: spec is not an array of tables".to_owned()),
                ),
            },
            Err(err) => (None, Some(format!("specs/SPECS.toml does not parse: {err}"))),
        },
        Err(err) => (None, Some(format!("specs/SPECS.toml could not be read: {err}"))),
    }
}

fn load_optional_mutation_ids(
    root: &Path,
    explicit_path: Option<&Path>,
) -> Option<BTreeSet<String>> {
    let path = if let Some(p) = explicit_path {
        p.to_path_buf()
    } else if root.join("MUTATIONS.toml").is_file() && !root.join("PREMISES.toml").is_file() {
        root.join("MUTATIONS.toml")
    } else {
        return None;
    };
    if !path.is_file() {
        return None;
    }
    let text = fs::read_to_string(&path).ok()?;
    let doc = toml::from_str::<toml::Table>(&text).ok()?;
    let arr = doc.get("mutation")?.as_array()?;
    let ids = arr
        .iter()
        .filter_map(Value::as_table)
        .filter_map(|m| table_nonempty_str(m, "id").map(str::to_owned))
        .collect();
    Some(ids)
}

fn load_open_points_registry(path: &Path) -> (Option<Vec<toml::Table>>, Option<String>) {
    if !path.is_file() {
        return (
            None,
            Some(format!("registry file not found: {}", path.display())),
        );
    }
    match fs::read_to_string(path) {
        Ok(text) => match toml::from_str::<toml::Table>(&text) {
            Ok(doc) => match doc.get("parameter") {
                None => (Some(Vec::new()), None),
                Some(Value::Array(arr)) if arr.iter().all(Value::is_table) => {
                    let rows = arr
                        .iter()
                        .filter_map(Value::as_table)
                        .cloned()
                        .collect::<Vec<_>>();
                    (Some(rows), None)
                }
                Some(_) => (
                    None,
                    Some(format!(
                        "{}: parameter is not an array of tables",
                        path.display()
                    )),
                ),
            },
            Err(err) => (None, Some(format!("{}: does not parse: {err}", path.display()))),
        },
        Err(err) => (
            None,
            Some(format!("{}: could not be read: {err}", path.display())),
        ),
    }
}

fn detect_rests_on_cycles(ctx: &ValidationContext<'_>) -> Vec<Vec<String>> {
    let mut edges: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for raw in &ctx.raw_entries {
        let mut deps = Vec::new();
        if let Some(ref table) = raw.table
            && let Some(Value::Array(arr)) = table.get("rests_on")
        {
            for item in arr {
                if let Some(s) = item.as_str()
                    && let Some(bare) = ctx.named_bare(s)
                {
                    deps.push(bare);
                }
            }
        }
        edges.insert(raw.id.as_str(), deps);
    }

    let mut cycles = Vec::new();
    let mut done: BTreeSet<&str> = BTreeSet::new();
    let mut stack: Vec<&str> = Vec::new();
    let mut on_path: BTreeMap<&str, usize> = BTreeMap::new();

    for &node in edges.keys() {
        if !done.contains(node) {
            dfs_rests_on(node, &edges, &mut done, &mut stack, &mut on_path, &mut cycles);
        }
    }
    cycles
}

fn dfs_rests_on<'a>(
    node: &'a str,
    edges: &BTreeMap<&'a str, Vec<&'a str>>,
    done: &mut BTreeSet<&'a str>,
    stack: &mut Vec<&'a str>,
    on_path: &mut BTreeMap<&'a str, usize>,
    cycles: &mut Vec<Vec<String>>,
) {
    on_path.insert(node, stack.len());
    stack.push(node);
    if let Some(neighbors) = edges.get(node) {
        for &next in neighbors {
            if let Some(&start) = on_path.get(next) {
                let mut cycle: Vec<String> = stack[start..].iter().map(|s| (*s).to_owned()).collect();
                cycle.push(next.to_owned());
                cycles.push(cycle);
            } else if !done.contains(next) {
                dfs_rests_on(next, edges, done, stack, on_path, cycles);
            }
        }
    }
    let _ = stack.pop();
    let _ = on_path.remove(node);
    done.insert(node);
}

fn detect_numeric_id_clashes(root: &Path) -> Result<Vec<String>, RulingIndexError> {
    let mut out = Vec::new();
    let spaces = [
        ("cases", 'c'),
        ("texts", 't'),
        ("controls", 'c'),
        ("native/controls", 'c'),
    ];
    for (space, letter) in spaces {
        let dir = root.join(space);
        if !dir.is_dir() {
            continue;
        }
        let mut by_num: BTreeMap<u64, Vec<String>> = BTreeMap::new();
        for name in list_child_dirs(&dir)? {
            let head = name.split('-').next().unwrap_or("");
            if let Some(digits) = head.strip_prefix(letter)
                && !digits.is_empty()
                && digits.bytes().all(|b| b.is_ascii_digit())
                && let Ok(num) = digits.parse::<u64>()
            {
                by_num.entry(num).or_default().push(name);
            }
        }
        for (num, mut names) in by_num {
            if names.len() > 1 {
                names.sort();
                out.push(format!(
                    "{space}: {letter}{num} is the number of {} directories: {}",
                    names.len(),
                    names.join(", ")
                ));
            }
        }
    }
    Ok(out)
}

fn push_schema_fault(faults: &mut Vec<CatalogueFault>, scope: &str, code: &str, msg: String) {
    faults.push(CatalogueFault {
        scope: scope.to_owned(),
        cause: CatalogueFaultCause::Schema,
        code: code.to_owned(),
        message: msg,
    });
}

#[expect(
    clippy::too_many_lines,
    reason = "top-level entry schema orchestrator coordinating all catalogue section validators"
)]
fn validate_entry_schema(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    for k in extra_keys(entry, TOP_KEYS) {
        push_schema_fault(faults, scope, "unknown-field", format!("unknown field {k}"));
    }

    let kind = match entry.get("kind").and_then(Value::as_str) {
        Some("case") => EntryKind::Case,
        Some("text") => EntryKind::Text,
        _ => {
            push_schema_fault(faults, scope, "kind", "kind is not case or text".to_owned());
            return;
        }
    };

    if entry.get("id").and_then(Value::as_str) != Some(raw.id.as_str()) {
        push_schema_fault(
            faults,
            scope,
            "id",
            format!("id is not the directory name {}", raw.id),
        );
    }
    if !valid_entry_id_form(kind, &raw.id) {
        push_schema_fault(
            faults,
            scope,
            "id-form",
            format!(
                "the id of a {} has the form {}NN-name",
                kind.as_str(),
                kind.id_prefix_char()
            ),
        );
    }
    if raw.dir_kind != kind {
        push_schema_fault(
            faults,
            scope,
            "kind-directory",
            format!("a {} entry stands under {}/", kind.as_str(), kind.dir_name()),
        );
    }
    if let Some(fam) = entry.get("family") {
        if fam.as_str().is_none_or(|s| !FAMILIES.contains(&s)) {
            push_schema_fault(
                faults,
                scope,
                "family",
                format!("family is not one of {}", FAMILIES.join(", ")),
            );
        }
    } else if ctx.family_required {
        push_schema_fault(faults, scope, "family", "no family".to_owned());
    }
    if table_nonempty_str(entry, "subject").is_none() {
        push_schema_fault(faults, scope, "subject", "no subject".to_owned());
    }
    if let Some(retro) = entry.get("retro")
        && string_list(Some(retro)).is_none()
    {
        push_schema_fault(
            faults,
            scope,
            "retro",
            "retro is not a list of strings".to_owned(),
        );
    }
    if entry.contains_key("origin") && table_nonempty_str(entry, "origin").is_none() {
        push_schema_fault(
            faults,
            scope,
            "origin",
            "origin is not a non-empty text".to_owned(),
        );
    }

    if !validate_text_section(raw, kind, entry, faults) {
        return;
    }

    let Some(ruling) = entry.get("ruling").and_then(Value::as_table) else {
        push_schema_fault(faults, scope, "ruling", "no [ruling]".to_owned());
        return;
    };
    for k in extra_keys(ruling, RULING_KEYS) {
        push_schema_fault(
            faults,
            scope,
            "unknown-field",
            format!("unknown field ruling.{k}"),
        );
    }
    let Some(status) = ruling
        .get("status")
        .and_then(Value::as_str)
        .and_then(parse_status)
    else {
        push_schema_fault(
            faults,
            scope,
            "status",
            "ruling.status is not settled or unsettled".to_owned(),
        );
        return;
    };

    if let Some(refuses) = ruling.get("refuses") {
        if refuses.as_bool() != Some(true) {
            push_schema_fault(
                faults,
                scope,
                "refuses",
                "ruling.refuses is true where it stands, and is otherwise left out".to_owned(),
            );
        }
        if kind != EntryKind::Text
            || status != RulingStatus::Settled
            || ruling.get("form").and_then(Value::as_str) != Some("means")
        {
            push_schema_fault(
                faults,
                scope,
                "refuses",
                "ruling.refuses stands at a settled text entry of form means only".to_owned(),
            );
        }
    }

    if (entry.contains_key("reading") && !is_array_of_tables(entry.get("reading")))
        || (entry.contains_key("disposition") && !is_array_of_tables(entry.get("disposition")))
    {
        push_schema_fault(
            faults,
            scope,
            "arrays",
            "reading and disposition are arrays of tables".to_owned(),
        );
        return;
    }

    let readings = readings_of(entry);
    let reading_names: Vec<&str> = readings
        .iter()
        .filter_map(|r| table_nonempty_str(r, "name"))
        .collect();

    if let Some(default_val) = entry.get("default") {
        validate_defaults(ctx, scope, default_val, &reading_names, status, faults);
        for d in defaults_of(entry) {
            if let Some(p) = table_nonempty_str(d, "parameter")
                && let Some(owners) = ctx.parameters.get(p)
            {
                let mut others: Vec<String> = owners
                    .iter()
                    .filter(|id| id.as_str() != raw.id.as_str())
                    .map(|id| format!("{}{id}", ctx.prefix))
                    .collect();
                others.sort();
                others.dedup();
                if !others.is_empty() {
                    push_schema_fault(
                        faults,
                        scope,
                        "parameter-shared",
                        format!(
                            "default.parameter {p} is also the parameter of {}: a parameter names one entry",
                            others.join(", ")
                        ),
                    );
                }
            }
        }
    }
    validate_points(ctx, scope, entry, faults);

    let seen_dispositions =
        validate_dispositions_observe_notes(scope, entry, &reading_names, status, faults);
    let rests = validate_rests_and_holds(ctx, scope, entry, ruling, status, faults);

    if table_nonempty_str(ruling, "reason").is_none() {
        push_schema_fault(faults, scope, "reason", "ruling: no reason".to_owned());
    }
    validate_basis(scope, ruling.get("basis"), "ruling", faults);
    validate_ruling_kore_section(ctx, raw, entry, ruling, &rests, faults);
    validate_reading_ends(ctx, raw, entry, faults);
    validate_external_quotes(ctx, scope, entry, ruling, faults);
    validate_rules_table(scope, entry, faults);

    if kind == EntryKind::Text
        && raw.abs_dir.join(START_KORE_FILE).exists()
        && !is_hand_written_kore(entry)
    {
        push_schema_fault(
            faults,
            scope,
            "start",
            format!("{START_KORE_FILE} stands beside a hand-written KORE text only"),
        );
    }

    if status == RulingStatus::Settled {
        validate_settled_ruling(ctx, scope, kind, entry, ruling, &readings, faults);
    } else {
        validate_unsettled_ruling(
            ctx,
            raw,
            kind,
            entry,
            ruling,
            &readings,
            &reading_names,
            &rests,
            &seen_dispositions,
            faults,
        );
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "validates all [text] table fields, file/declaration XOR, and frontend metadata"
)]
fn validate_text_section(
    raw: &RawEntry,
    kind: EntryKind,
    entry: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) -> bool {
    let scope = &raw.relative_dir;
    let Some(text) = entry.get("text").and_then(Value::as_table) else {
        push_schema_fault(faults, scope, "text", "no [text]".to_owned());
        return false;
    };
    for k in extra_keys(text, TEXT_KEYS) {
        push_schema_fault(
            faults,
            scope,
            "unknown-field",
            format!("unknown field text.{k}"),
        );
    }
    let kompile = text.get("kompile").and_then(Value::as_str);
    if kompile.is_none_or(|k| !KOMPILE_STATUSES.contains(&k)) {
        push_schema_fault(
            faults,
            scope,
            "text-kompile",
            format!("text.kompile is not one of {}", KOMPILE_STATUSES.join(", ")),
        );
    }
    let has_files = text.contains_key("files");
    let has_decl = text.contains_key("declaration");
    if has_files == has_decl {
        push_schema_fault(
            faults,
            scope,
            "text-files",
            "[text] has exactly one of files and declaration".to_owned(),
        );
    } else if let Some(decl) = text.get("declaration") {
        if kind != EntryKind::Text {
            push_schema_fault(
                faults,
                scope,
                "text-declaration",
                "only a text entry quotes a declaration".to_owned(),
            );
        }
        let decl_ok = decl.as_table().is_some_and(|d| {
            d.get("source")
                .and_then(Value::as_str)
                .is_some_and(|s| BASIS_SOURCES.contains(&s))
                && table_nonempty_str(d, "locator").is_some()
                && table_nonempty_str(d, "quote").is_some()
        });
        if !decl_ok {
            push_schema_fault(
                faults,
                scope,
                "text-declaration",
                "text.declaration needs source, locator and quote".to_owned(),
            );
        }
        if matches!(kompile, Some("accepts" | "rejects")) {
            push_schema_fault(
                faults,
                scope,
                "text-declaration",
                "a declaration quoted alone is not kompiled: text.kompile is not-run".to_owned(),
            );
        }
    } else if let Some(files) = string_list(text.get("files"))
        && !files.is_empty()
    {
        if kind == EntryKind::Case && !(files.len() == 2 && files[0] == "def.k" && files[1] == "pgm")
        {
            push_schema_fault(
                faults,
                scope,
                "text-files",
                "the files of a case are def.k and pgm".to_owned(),
            );
        }
        if kind == EntryKind::Text && files.len() != 1 {
            push_schema_fault(
                faults,
                scope,
                "text-files",
                "a text entry has one K or KORE file".to_owned(),
            );
        }
        for name in &files {
            let p = Path::new(name);
            let is_plain_name = p.file_name().and_then(|n| n.to_str()) == Some(name.as_str());
            if !is_plain_name || !raw.abs_dir.join(name).is_file() {
                push_schema_fault(
                    faults,
                    scope,
                    "text-files",
                    format!("text.files: no file {name} in the entry"),
                );
            }
        }
    } else {
        push_schema_fault(
            faults,
            scope,
            "text-files",
            "text.files is not a non-empty list of file names".to_owned(),
        );
    }
    if let Some(frontend) = text.get("frontend")
        && frontend
            .as_str()
            .is_none_or(|f| !FRONTEND_STATUSES.contains(&f))
    {
        push_schema_fault(
            faults,
            scope,
            "text-frontend",
            format!(
                "text.frontend is not one of {}",
                FRONTEND_STATUSES.join(", ")
            ),
        );
    }
    if text.get("frontend").and_then(Value::as_str) == Some("differs")
        && table_nonempty_str(text, "frontend_difference").is_none()
    {
        push_schema_fault(
            faults,
            scope,
            "text-frontend",
            "text.frontend = \"differs\" needs frontend_difference".to_owned(),
        );
    }
    true
}

#[expect(
    clippy::too_many_lines,
    reason = "validates disposition, observe, and note array tables in one cohesive pass"
)]
fn validate_dispositions_observe_notes(
    scope: &str,
    entry: &toml::Table,
    reading_names: &[&str],
    status: RulingStatus,
    faults: &mut Vec<CatalogueFault>,
) -> BTreeSet<String> {
    let mut seen_dispositions = BTreeSet::new();
    for (idx, d) in tables_of(entry.get("disposition")).into_iter().enumerate() {
        let Some(impl_name) = table_nonempty_str(d, "implementation") else {
            push_schema_fault(
                faults,
                scope,
                "disposition",
                format!("disposition[{idx}] needs implementation, is and reason"),
            );
            continue;
        };
        let Some(how) = table_nonempty_str(d, "is") else {
            push_schema_fault(
                faults,
                scope,
                "disposition",
                format!("disposition[{idx}] needs implementation, is and reason"),
            );
            continue;
        };
        if table_nonempty_str(d, "reason").is_none() {
            push_schema_fault(
                faults,
                scope,
                "disposition",
                format!("disposition[{idx}] needs implementation, is and reason"),
            );
            continue;
        }
        for k in extra_keys(d, DISPOSITION_KEYS) {
            push_schema_fault(
                faults,
                scope,
                "unknown-field",
                format!("unknown field disposition[{idx}].{k}"),
            );
        }
        if !IMPLEMENTATIONS.contains(&impl_name) {
            push_schema_fault(
                faults,
                scope,
                "disposition",
                format!(
                    "disposition[{idx}].implementation {impl_name} is not one of {}",
                    IMPLEMENTATIONS.join(", ")
                ),
            );
        }
        if !seen_dispositions.insert(impl_name.to_owned()) {
            push_schema_fault(
                faults,
                scope,
                "disposition",
                format!("two dispositions name {impl_name}"),
            );
        }
        let (form, name) = how.split_once(':').unwrap_or((how, ""));
        if status == RulingStatus::Unsettled && matches!(form, "reading" | "coincides") {
            if !reading_names.contains(&name) {
                push_schema_fault(
                    faults,
                    scope,
                    "disposition",
                    format!("disposition[{idx}]: is = \"{how}\" names no reading"),
                );
            }
        } else if how != "difference" {
            push_schema_fault(
                faults,
                scope,
                "disposition",
                format!(
                    "disposition[{idx}]: invalid is = \"{how}\" for {} entry",
                    status.as_str()
                ),
            );
        }
    }

    if entry.contains_key("observe") && !is_array_of_tables(entry.get("observe")) {
        push_schema_fault(
            faults,
            scope,
            "observe",
            "observe is an array of tables".to_owned(),
        );
    }
    for (idx, o) in tables_of(entry.get("observe")).into_iter().enumerate() {
        let file_ok = o
            .get("file")
            .and_then(Value::as_str)
            .is_some_and(|f| OBSERVED_FILES.contains(&f));
        let has_c = o.contains_key("contains");
        let has_a = o.contains_key("absent");
        let text_ok = table_nonempty_str(o, "contains")
            .or_else(|| table_nonempty_str(o, "absent"))
            .is_some();
        if !file_ok || has_c == has_a || !text_ok {
            push_schema_fault(
                faults,
                scope,
                "observe",
                format!(
                    "observe[{idx}] needs file ({}) and exactly one of contains and absent",
                    OBSERVED_FILES.join(" or ")
                ),
            );
        }
        for k in extra_keys(o, OBSERVE_KEYS) {
            push_schema_fault(
                faults,
                scope,
                "unknown-field",
                format!("unknown field observe[{idx}].{k}"),
            );
        }
    }

    if entry.contains_key("note") && !is_array_of_tables(entry.get("note")) {
        push_schema_fault(
            faults,
            scope,
            "note",
            "note is an array of tables".to_owned(),
        );
    }
    for (idx, n) in tables_of(entry.get("note")).into_iter().enumerate() {
        if table_nonempty_str(n, "implementation").is_none()
            || table_nonempty_str(n, "text").is_none()
        {
            push_schema_fault(
                faults,
                scope,
                "note",
                format!("note[{idx}] needs implementation and text"),
            );
        }
        for k in extra_keys(n, NOTE_KEYS) {
            push_schema_fault(
                faults,
                scope,
                "unknown-field",
                format!("unknown field note[{idx}].{k}"),
            );
        }
    }
    seen_dispositions
}

fn validate_rests_and_holds(
    ctx: &ValidationContext<'_>,
    scope: &str,
    entry: &toml::Table,
    ruling: &toml::Table,
    status: RulingStatus,
    faults: &mut Vec<CatalogueFault>,
) -> Vec<String> {
    let rests = if let Some(val) = entry.get("rests_on") {
        if let Some(list) = string_list(Some(val)) {
            list
        } else {
            push_schema_fault(
                faults,
                scope,
                "rests-on",
                "rests_on is not a list of entries".to_owned(),
            );
            Vec::new()
        }
    } else {
        Vec::new()
    };
    let kore = ruling.get("kore");
    let mut kore_only_open = open_ids_of(kore);
    kore_only_open.extend(kore_open_ids(kore));
    for r in &rests {
        if ctx.named_bare(r).is_none() {
            push_schema_fault(
                faults,
                scope,
                "rests-on-none",
                format!("rests_on: {r} names no entry"),
            );
        } else if status == RulingStatus::Settled
            && ctx.status_of_full(r) != Some(RulingStatus::Settled)
            && !kore_only_open.contains(r)
        {
            push_schema_fault(
                faults,
                scope,
                "rests-on-unsettled",
                format!(
                    "a settled entry rests on {r}, which is unsettled, and its open set does not name it"
                ),
            );
        }
    }

    if let Some(holds_val) = entry.get("holds_under") {
        if status != RulingStatus::Settled {
            push_schema_fault(
                faults,
                scope,
                "holds-under",
                "holds_under stands at an entry that is not settled".to_owned(),
            );
        }
        match string_list(Some(holds_val)) {
            Some(holds) if !holds.is_empty() && all_distinct(&holds) => {
                for h in &holds {
                    if ctx.named_bare(h).is_none() {
                        push_schema_fault(
                            faults,
                            scope,
                            "holds-under",
                            format!("holds_under: {h} names no entry"),
                        );
                    } else if ctx.status_of_full(h) == Some(RulingStatus::Settled) {
                        push_schema_fault(
                            faults,
                            scope,
                            "holds-under",
                            format!("holds_under: {h} is settled"),
                        );
                    } else if rests.contains(h) {
                        push_schema_fault(
                            faults,
                            scope,
                            "holds-under",
                            format!("holds_under: {h} is also in rests_on"),
                        );
                    }
                }
            }
            _ => push_schema_fault(
                faults,
                scope,
                "holds-under",
                "holds_under is not a non-empty list of distinct entries".to_owned(),
            ),
        }
    }
    rests
}

fn validate_ruling_kore_section(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    ruling: &toml::Table,
    rests: &[String],
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    let Some(kore_val) = ruling.get("kore") else {
        return;
    };
    let Some(kore_tbl) = kore_val.as_table() else {
        push_schema_fault(faults, scope, "kore", "ruling.kore is not a table".to_owned());
        return;
    };
    for k in extra_keys(kore_tbl, KORE_KEYS) {
        push_schema_fault(
            faults,
            scope,
            "unknown-field",
            format!("unknown field ruling.kore.{k}"),
        );
    }
    if kore_tbl.contains_key("statement") || !kore_tbl.contains_key("end") {
        if table_nonempty_str(kore_tbl, "statement").is_none() {
            push_schema_fault(
                faults,
                scope,
                "kore-statement",
                "ruling.kore: no statement".to_owned(),
            );
        } else {
            validate_basis(scope, kore_tbl.get("basis"), "ruling.kore", faults);
        }
    } else if kore_tbl.contains_key("basis") || !is_hand_written_kore(entry) {
        push_schema_fault(
            faults,
            scope,
            "kore-statement",
            "ruling.kore holds end alone only at a hand-written KORE text, with no basis"
                .to_owned(),
        );
    }
    if let Some(end_val) = kore_tbl.get("end") {
        validate_end_form(
            ctx,
            raw,
            entry,
            end_val,
            "ruling.kore.end",
            &EndCheckOptions::default(),
            faults,
        );
    }
    if kore_tbl.contains_key("default_end") {
        validate_default_end(ctx, raw, entry, kore_tbl, faults);
    }
    if kore_tbl.contains_key("open") {
        validate_kore_open(ctx, raw, entry, kore_tbl, faults);
    }
    if let Some(kore_rests_val) = kore_tbl.get("rests_on") {
        match string_list(Some(kore_rests_val)) {
            Some(used) if all_distinct(&used) => {
                for r in &used {
                    if ctx.named_bare(r).is_none() {
                        push_schema_fault(
                            faults,
                            scope,
                            "kore-rests-on",
                            format!("ruling.kore.rests_on: {r} names no entry"),
                        );
                    } else if !rests.contains(r) {
                        push_schema_fault(
                            faults,
                            scope,
                            "kore-rests-on",
                            format!("ruling.kore.rests_on: {r} is not one of rests_on"),
                        );
                    }
                }
            }
            _ => push_schema_fault(
                faults,
                scope,
                "kore-rests-on",
                "ruling.kore.rests_on is a list of distinct ids".to_owned(),
            ),
        }
    }
    validate_no_model_proof_records(ctx, scope, kore_tbl, faults);
}

fn validate_settled_ruling(
    ctx: &ValidationContext<'_>,
    scope: &str,
    kind: EntryKind,
    entry: &toml::Table,
    ruling: &toml::Table,
    readings: &[&toml::Table],
    faults: &mut Vec<CatalogueFault>,
) {
    for k in ["interpreter", "unsupported_ticket", "separates"] {
        if ruling.contains_key(k) {
            push_schema_fault(
                faults,
                scope,
                "settled-field",
                format!("ruling.{k} belongs to an unsettled case"),
            );
        }
    }
    if !readings.is_empty() {
        push_schema_fault(
            faults,
            scope,
            "settled-reading",
            "a settled entry has no reading".to_owned(),
        );
    }
    if kind == EntryKind::Case {
        if ruling.contains_key("statement") || ruling.contains_key("form") {
            push_schema_fault(
                faults,
                scope,
                "case-statement",
                "the ruling of a case is its finals, not a statement".to_owned(),
            );
        }
        if string_list(ruling.get("finals")).is_none()
            && string_list(ruling.get("finals_canonical")).is_none()
        {
            push_schema_fault(
                faults,
                scope,
                "case-finals",
                "a settled case needs finals (a list of terms)".to_owned(),
            );
        }
        return;
    }
    if ruling.contains_key("finals") || ruling.contains_key("finals_canonical") {
        push_schema_fault(
            faults,
            scope,
            "text-finals",
            "the ruling of a text entry is a statement, not finals".to_owned(),
        );
    }
    if table_nonempty_str(ruling, "statement").is_none() {
        push_schema_fault(
            faults,
            scope,
            "text-statement",
            "a settled text entry needs a statement".to_owned(),
        );
    }
    match ruling
        .get("form")
        .and_then(Value::as_str)
        .and_then(form_required_fields)
    {
        None => push_schema_fault(
            faults,
            scope,
            "form",
            "ruling.form is not a recognized settled text form".to_owned(),
        ),
        Some((form, req_fields)) => {
            for k in req_fields {
                if !ruling.contains_key(*k) {
                    push_schema_fault(
                        faults,
                        scope,
                        "form-field",
                        format!("form = \"{form}\" needs {k}"),
                    );
                }
            }
            if form == "invalid" && !is_hand_written_kore(entry) {
                push_schema_fault(
                    faults,
                    scope,
                    "form-invalid",
                    "form = \"invalid\" is of a hand-written KORE text only".to_owned(),
                );
            }
            if req_fields.contains(&"other")
                && let Some(other) = table_nonempty_str(ruling, "other")
                && ctx.named_bare(other).is_none()
            {
                push_schema_fault(
                    faults,
                    scope,
                    "form-other",
                    format!("ruling.other: {other} names no entry"),
                );
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "validates unsettled entry readings, aliases, interpreter state, and separates together"
)]
fn validate_unsettled_ruling(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    kind: EntryKind,
    entry: &toml::Table,
    ruling: &toml::Table,
    readings: &[&toml::Table],
    reading_names: &[&str],
    rests: &[String],
    seen_dispositions: &BTreeSet<String>,
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    let has_answer_keys: Vec<&str> = ["finals", "finals_canonical", "statement"]
        .into_iter()
        .filter(|k| ruling.contains_key(*k))
        .collect();
    if !has_answer_keys.is_empty() {
        push_schema_fault(
            faults,
            scope,
            "unsettled-answer",
            format!(
                "an unsettled entry has no answer of its own ({})",
                has_answer_keys.join(", ")
            ),
        );
    }
    let own_count = readings.iter().filter(|r| !is_alias(r)).count();
    let alias_targets: BTreeSet<&str> = readings
        .iter()
        .filter(|r| is_alias(r))
        .filter_map(|r| r.get("same_as").and_then(Value::as_str))
        .collect();
    if own_count + alias_targets.len() < 2 {
        push_schema_fault(
            faults,
            scope,
            "readings-two",
            "an unsettled entry needs at least two readings".to_owned(),
        );
    }
    let raw_name_strings: Vec<String> = readings
        .iter()
        .filter_map(|r| r.get("name").and_then(Value::as_str).map(str::to_owned))
        .collect();
    if !all_distinct(&raw_name_strings) {
        push_schema_fault(
            faults,
            scope,
            "reading-names",
            "two readings have one name".to_owned(),
        );
    }
    validate_aliases(ctx, raw, entry, faults);
    for (idx, r) in readings.iter().enumerate() {
        if is_alias(r) {
            continue;
        }
        for k in extra_keys(r, READING_KEYS) {
            push_schema_fault(
                faults,
                scope,
                "unknown-field",
                format!("unknown field reading[{idx}].{k}"),
            );
        }
        if table_nonempty_str(r, "name").is_none() || table_nonempty_str(r, "statement").is_none()
        {
            push_schema_fault(
                faults,
                scope,
                "reading-fields",
                format!("reading[{idx}] needs name and statement"),
            );
        }
        let has_finals = string_list(r.get("finals")).is_some()
            || string_list(r.get("finals_canonical")).is_some();
        let has_prose_answer = table_nonempty_str(r, "answer").is_some();
        if has_finals == has_prose_answer {
            push_schema_fault(
                faults,
                scope,
                "reading-answer",
                format!("reading[{idx}] needs exactly one answer: finals or answer in prose"),
            );
        }
        if table_nonempty_str(r, "consequence").is_none() {
            push_schema_fault(
                faults,
                scope,
                "reading-fields",
                format!("reading[{idx}] needs a consequence"),
            );
        }
        validate_reading_value_form(scope, entry, idx, r, faults);
    }
    if kind == EntryKind::Case {
        let interp = ruling.get("interpreter").and_then(Value::as_str);
        let interp_valid =
            interp.is_some_and(|i| INTERPRETER_STATES.contains(&i) || reading_names.contains(&i));
        if !interp_valid {
            push_schema_fault(
                faults,
                scope,
                "interpreter",
                "an unsettled case needs interpreter: a reading's name, outside, refused, unsupported or not-run".to_owned(),
            );
        } else if interp == Some("unsupported")
            && table_nonempty_str(ruling, "unsupported_ticket").is_none()
        {
            push_schema_fault(
                faults,
                scope,
                "interpreter",
                "interpreter = \"unsupported\" needs unsupported_ticket".to_owned(),
            );
        } else if interp == Some("refused")
            && !rests
                .iter()
                .any(|r| ctx.status_of_full(r) == Some(RulingStatus::Unsettled))
        {
            push_schema_fault(
                faults,
                scope,
                "interpreter",
                "interpreter = \"refused\" needs an unsettled entry in rests_on".to_owned(),
            );
        } else if interp == Some("outside") && !seen_dispositions.contains(INTERPRETER_NAME) {
            push_schema_fault(
                faults,
                scope,
                "interpreter",
                format!("interpreter = \"outside\" needs a disposition for {INTERPRETER_NAME}"),
            );
        } else if interp != Some("outside") && seen_dispositions.contains(INTERPRETER_NAME) {
            push_schema_fault(
                faults,
                scope,
                "interpreter",
                format!(
                    "a disposition names {INTERPRETER_NAME}, valid only for interpreter = \"outside\""
                ),
            );
        }
        if interp != Some("unsupported") && ruling.contains_key("unsupported_ticket") {
            push_schema_fault(
                faults,
                scope,
                "interpreter",
                "ruling.unsupported_ticket belongs to interpreter = \"unsupported\"".to_owned(),
            );
        }
        if interp == Some("not-run")
            && !tables_of(entry.get("note"))
                .iter()
                .any(|n| table_nonempty_str(n, "implementation") == Some(INTERPRETER_NAME))
        {
            push_schema_fault(
                faults,
                scope,
                "interpreter",
                format!("interpreter = \"not-run\" needs a [[note]] for {INTERPRETER_NAME}"),
            );
        }
        if let Some(sep_val) = ruling.get("separates") {
            match string_list(Some(sep_val)) {
                None => push_schema_fault(
                    faults,
                    scope,
                    "separates",
                    "ruling.separates is not a list of mutation ids".to_owned(),
                ),
                Some(seps) => {
                    if let Some(ref mut_ids) = ctx.mutation_ids {
                        for m in seps {
                            if !mut_ids.contains(&m) {
                                push_schema_fault(
                                    faults,
                                    scope,
                                    "separates",
                                    format!("ruling.separates: no mutation {m} in MUTATIONS.toml"),
                                );
                            }
                        }
                    }
                }
            }
        }
    } else {
        for k in ["interpreter", "unsupported_ticket", "separates"] {
            if ruling.contains_key(k) {
                push_schema_fault(
                    faults,
                    scope,
                    "settled-field",
                    format!("ruling.{k} belongs to an unsettled case"),
                );
            }
        }
    }
}

fn validate_basis(
    scope: &str,
    value: Option<&Value>,
    where_label: &str,
    faults: &mut Vec<CatalogueFault>,
) {
    let Some(Value::Array(arr)) = value else {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "no-basis".to_owned(),
            message: format!("{where_label}: no basis"),
        });
        return;
    };
    if arr.is_empty() {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "no-basis".to_owned(),
            message: format!("{where_label}: no basis"),
        });
        return;
    }
    for (idx, item) in arr.iter().enumerate() {
        let Some(tbl) = item.as_table() else {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "basis-source".to_owned(),
                message: format!("{where_label}.basis[{idx}]: not a table"),
            });
            continue;
        };
        if tbl
            .get("source")
            .and_then(Value::as_str)
            .is_none_or(|s| !BASIS_SOURCES.contains(&s))
        {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "basis-source".to_owned(),
                message: format!(
                    "{where_label}.basis[{idx}]: source is not one of {}",
                    BASIS_SOURCES.join(", ")
                ),
            });
        } else if table_nonempty_str(tbl, "locator").is_none()
            || table_nonempty_str(tbl, "quote").is_none()
        {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "basis-fields".to_owned(),
                message: format!("{where_label}.basis[{idx}]: no locator or no quote"),
            });
        } else {
            let more = extra_keys(tbl, BASIS_KEYS);
            if !more.is_empty() {
                faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "unknown-field".to_owned(),
                    message: format!(
                        "{where_label}.basis[{idx}] has unknown fields {}",
                        more.join(", ")
                    ),
                });
            }
        }
    }
}

fn validate_defaults(
    ctx: &ValidationContext<'_>,
    scope: &str,
    value: &Value,
    reading_names: &[&str],
    status: RulingStatus,
    faults: &mut Vec<CatalogueFault>,
) {
    if let Some(tbl) = value.as_table() {
        validate_single_default(ctx, scope, tbl, reading_names, status, "default", DEFAULT_KEYS, faults);
        return;
    }
    let Some(arr) = value.as_array() else {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "default-form".to_owned(),
            message: "default must be [default] table or non-empty [[default]] array".to_owned(),
        });
        return;
    };
    if arr.is_empty() {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "default-form".to_owned(),
            message: "default must be a non-empty array of tables".to_owned(),
        });
        return;
    }
    let mut points: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut params: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, item) in arr.iter().enumerate() {
        let where_label = format!("default[{idx}]");
        let Some(tbl) = item.as_table() else {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "default-form".to_owned(),
                message: format!("{where_label} is not a table"),
            });
            continue;
        };
        validate_single_default(
            ctx,
            scope,
            tbl,
            reading_names,
            status,
            &where_label,
            POINT_DEFAULT_KEYS,
            faults,
        );
        if let Some(pt) = table_nonempty_str(tbl, "point")
            && is_descriptive_name(pt, &ctx.prefix_word)
        {
            points.entry(pt.to_owned()).or_default().push(idx);
        } else {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "default-point".to_owned(),
                message: format!("{where_label}.point must be a descriptive name"),
            });
        }
        if let Some(param) = table_nonempty_str(tbl, "parameter") {
            params.entry(param.to_owned()).or_default().push(idx);
        }
    }
    for (pt, indices) in points {
        if indices.len() > 1 {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "default-point".to_owned(),
                message: format!("duplicate [[default]] point {pt}"),
            });
        }
    }
    for (param, indices) in params {
        if indices.len() > 1 {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "default-parameter".to_owned(),
                message: format!("duplicate [[default]] parameter {param}"),
            });
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "shared validator for both [default] and [[default]] table rows"
)]
fn validate_single_default(
    ctx: &ValidationContext<'_>,
    scope: &str,
    tbl: &toml::Table,
    reading_names: &[&str],
    status: RulingStatus,
    where_label: &str,
    allowed_keys: &[&str],
    faults: &mut Vec<CatalogueFault>,
) {
    let push = |faults: &mut Vec<CatalogueFault>, code: &str, msg: String| {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: code.to_owned(),
            message: msg,
        });
    };
    for k in extra_keys(tbl, allowed_keys) {
        push(
            faults,
            "unknown-field",
            format!("unknown field {where_label}.{k}"),
        );
    }
    if status != RulingStatus::Unsettled {
        push(
            faults,
            "default-settled",
            format!("{where_label} stands at an unsettled entry only"),
        );
    }
    if table_nonempty_str(tbl, "parameter")
        .is_none_or(|p| !is_descriptive_name(p, &ctx.prefix_word))
    {
        push(
            faults,
            "default-parameter",
            format!("{where_label}.parameter must be a descriptive name"),
        );
    }
    let has_reading = tbl.contains_key("reading");
    let has_policy = tbl.contains_key("policy");
    if has_reading == has_policy {
        push(
            faults,
            "default-form",
            format!("{where_label} has exactly one of reading and policy"),
        );
    }
    if has_reading {
        if table_nonempty_str(tbl, "reading").is_none_or(|r| !reading_names.contains(&r)) {
            push(
                faults,
                "default-reading",
                format!("{where_label}.reading names no [[reading]] of the entry"),
            );
        }
        if tbl.contains_key("picks") {
            push(
                faults,
                "default-form",
                format!("{where_label}.picks stands with policy only"),
            );
        }
    }
    if has_policy {
        if table_nonempty_str(tbl, "policy").is_none() {
            push(
                faults,
                "default-form",
                format!("{where_label}.policy is not a non-empty text"),
            );
        }
        match string_list(tbl.get("picks")) {
            Some(picks) if picks.len() >= 2 && all_distinct(&picks) => {
                for p in &picks {
                    if !reading_names.contains(&p.as_str()) {
                        push(
                            faults,
                            "default-reading",
                            format!("{where_label}.picks: {p} is no [[reading]] of the entry"),
                        );
                    }
                }
            }
            _ => push(
                faults,
                "default-picks",
                format!("{where_label}: a policy needs at least two distinct picks"),
            ),
        }
    }
    match &ctx.options.expected_decided_by {
        Some(expected) => {
            if table_nonempty_str(tbl, "decided_by") != Some(expected.as_str()) {
                push(
                    faults,
                    "default-decided-by",
                    format!("{where_label}.decided_by must be \"{expected}\""),
                );
            }
        }
        None => {
            if table_nonempty_str(tbl, "decided_by").is_none() {
                push(
                    faults,
                    "default-decided-by",
                    format!("{where_label}.decided_by must be a non-empty string"),
                );
            }
        }
    }
    if table_nonempty_str(tbl, "reason").is_none() {
        push(
            faults,
            "default-reason",
            format!("{where_label}: no reason"),
        );
    }
}

fn validate_points(
    ctx: &ValidationContext<'_>,
    scope: &str,
    entry: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let readings = readings_of(entry);
    let several = has_several_points(entry);
    let mut pointed = false;
    for (idx, r) in readings.iter().enumerate() {
        let Some(p_val) = r.get("points") else {
            if several {
                faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "reading-points".to_owned(),
                    message: format!("reading[{idx}] has no points at an entry of several points"),
                });
            }
            continue;
        };
        pointed = true;
        let ok = string_list(Some(p_val)).is_some_and(|pts| {
            !pts.is_empty()
                && all_distinct(&pts)
                && pts
                    .iter()
                    .all(|p| is_descriptive_name(p, &ctx.prefix_word))
        });
        if !ok {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "reading-points".to_owned(),
                message: format!(
                    "reading[{idx}].points must be a non-empty list of distinct descriptive names"
                ),
            });
        }
    }
    if pointed && entry.get("default").is_some_and(Value::is_table) {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "reading-points".to_owned(),
            message: "[[reading]] has points beside single [default]".to_owned(),
        });
    }
    if let Some(Value::Array(arr)) = entry.get("default") {
        for (idx, item) in arr.iter().enumerate() {
            let Some(d) = item.as_table() else {
                continue;
            };
            let Some(pt) = table_nonempty_str(d, "point") else {
                continue;
            };
            let own = readings_of_point(entry, pt);
            let named: Vec<String> = if let Some(r) = table_nonempty_str(d, "reading") {
                vec![r.to_owned()]
            } else {
                string_list(d.get("picks")).unwrap_or_default()
            };
            for n in named {
                if !own.contains(&n) {
                    faults.push(CatalogueFault {
                        scope: scope.to_owned(),
                        cause: CatalogueFaultCause::Schema,
                        code: "default-reading".to_owned(),
                        message: format!("default[{idx}]: {n} is no reading of point {pt}"),
                    });
                }
            }
        }
    }
}

fn validate_reading_value_form(
    scope: &str,
    entry: &toml::Table,
    idx: usize,
    reading: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let Some(val) = reading.get("value") else {
        return;
    };
    let where_label = format!("reading[{idx}].value");
    if !has_several_points(entry) {
        if val.as_str().is_none_or(|s| !READING_VALUES.contains(&s)) {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "value-form".to_owned(),
                message: format!(
                    "{where_label} is not one of {}",
                    READING_VALUES.join(", ")
                ),
            });
        }
        return;
    }
    let Some(points) = string_list(reading.get("points")) else {
        return;
    };
    if points.is_empty() {
        return;
    }
    let Some(val_tbl) = val.as_table() else {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "value-form".to_owned(),
            message: format!("{where_label} must be a table keyed by the reading's points"),
        });
        return;
    };
    for p in &points {
        match val_tbl.get(p) {
            None => faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "value-form".to_owned(),
                message: format!("{where_label} is missing key {p}"),
            }),
            Some(v) if v.as_str().is_none_or(|s| !READING_VALUES.contains(&s)) => {
                faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "value-form".to_owned(),
                    message: format!(
                        "{where_label}.{p} is not one of {}",
                        READING_VALUES.join(", ")
                    ),
                });
            }
            Some(_) => {}
        }
    }
    for k in val_tbl.keys() {
        if !points.contains(k) {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "value-form".to_owned(),
                message: format!("{where_label} has unexpected point key {k}"),
            });
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "validates all alias form, targeting, cycle, and chain invariants together"
)]
fn validate_aliases(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    let readings = readings_of(entry);
    let aliases: Vec<(usize, &toml::Table)> = readings
        .iter()
        .enumerate()
        .filter(|(_, r)| is_alias(r))
        .map(|(i, r)| (i, *r))
        .collect();
    if aliases.is_empty() {
        return;
    }
    let several = has_several_points(entry);
    if several {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "alias-points".to_owned(),
            message: "an alias (same_as) stands at an entry of one point only".to_owned(),
        });
    } else if readings.iter().any(|r| !is_alias(r)) {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "alias-mixed".to_owned(),
            message: "an entry of one point holds own readings or aliases, not both".to_owned(),
        });
    }
    if entry.get("default").is_some_and(Value::is_table) {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "alias-default".to_owned(),
            message: "an entry whose readings are aliases carries no [default]".to_owned(),
        });
    }
    let is_case = raw.dir_kind == EntryKind::Case;
    for (idx, r) in aliases {
        let where_label = format!("reading[{idx}]");
        let allowed = if is_case { CASE_ALIAS_KEYS } else { ALIAS_KEYS };
        let more = extra_keys(r, allowed);
        if !more.is_empty() || table_nonempty_str(r, "name").is_none() {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "alias-fields".to_owned(),
                message: format!(
                    "{where_label}: invalid alias fields (extra: {})",
                    more.join(", ")
                ),
            });
        }
        if is_case {
            let held_finals: Vec<&str> = ["finals", "finals_canonical"]
                .into_iter()
                .filter(|k| r.contains_key(*k))
                .collect();
            if r.contains_key("kore") {
                if !is_alias_nomodel_end(r) {
                    faults.push(CatalogueFault {
                        scope: scope.clone(),
                        cause: CatalogueFaultCause::Schema,
                        code: "alias-fields".to_owned(),
                        message: format!(
                            "{where_label}.kore: a case alias kore holds end.nomodel alone"
                        ),
                    });
                }
                if !held_finals.is_empty() {
                    faults.push(CatalogueFault {
                        scope: scope.clone(),
                        cause: CatalogueFaultCause::Schema,
                        code: "alias-fields".to_owned(),
                        message: format!(
                            "{where_label}: case alias with nomodel end holds no finals"
                        ),
                    });
                }
            } else if held_finals.is_empty() {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "alias-fields".to_owned(),
                    message: format!(
                        "{where_label}: case alias needs finals or kore.end.nomodel"
                    ),
                });
            }
            for k in held_finals {
                if string_list(r.get(k)).is_none() {
                    faults.push(CatalogueFault {
                        scope: scope.clone(),
                        cause: CatalogueFaultCause::Schema,
                        code: "alias-fields".to_owned(),
                        message: format!("{where_label}.{k} must be a list of strings"),
                    });
                }
            }
        }
        let Some(target) = r.get("same_as").and_then(Value::as_str) else {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "alias-target".to_owned(),
                message: format!("{where_label}.same_as is not a reading id"),
            });
            continue;
        };
        if parse_reading_id(ctx.prefix, target).is_none() {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "alias-target".to_owned(),
                message: format!("{where_label}.same_as {target} is not a valid reading id"),
            });
            continue;
        }
        let Some((_, target_reading)) = resolve_alias_target(ctx, target, raw, entry) else {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "alias-target".to_owned(),
                message: format!("{where_label}.same_as: {target} is no reading id of the catalogue"),
            });
            continue;
        };
        if !is_alias(target_reading) {
            continue;
        }
        let mine = if several {
            None
        } else {
            table_nonempty_str(r, "name").map(|n| format!("{}{}#{n}", ctx.prefix, raw.id))
        };
        let mut cycle = mine.as_deref() == Some(target);
        let mut cur = target_reading;
        let mut visited = BTreeSet::new();
        visited.insert(target.to_owned());
        while !cycle && is_alias(cur) {
            let Some(next) = cur.get("same_as").and_then(Value::as_str) else {
                break;
            };
            if mine.as_deref() == Some(next) {
                cycle = true;
            } else if !visited.insert(next.to_owned()) {
                break;
            } else if let Some((_, step)) = resolve_alias_target(ctx, next, raw, entry) {
                cur = step;
            } else {
                break;
            }
        }
        if cycle {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "alias-cycle".to_owned(),
                message: format!("{where_label}.same_as: {target} forms an alias cycle"),
            });
        } else {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "alias-chain".to_owned(),
                message: format!("{where_label}.same_as: {target} is itself an alias (chain)"),
            });
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "validates external quote tables, spec pins, and prose citation bounds together"
)]
fn validate_external_quotes(
    ctx: &ValidationContext<'_>,
    scope: &str,
    entry: &toml::Table,
    ruling: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let quotes = match ruling.get("external_quote") {
        None => return,
        Some(Value::Array(arr)) if arr.iter().all(Value::is_table) => arr,
        Some(_) => {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "external-quote".to_owned(),
                message: "ruling.external_quote is not an array of tables".to_owned(),
            });
            return;
        }
    };
    if !quotes.is_empty()
        && let Some(ref spec_fault) = ctx.spec_fault
    {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "external-quote".to_owned(),
            message: spec_fault.clone(),
        });
    }
    for (idx, q) in quotes.iter().enumerate() {
        let Some(tbl) = q.as_table() else {
            continue;
        };
        let where_label = format!("ruling.external_quote[{idx}]");
        for k in extra_keys(tbl, EXTERNAL_QUOTE_KEYS) {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "unknown-field".to_owned(),
                message: format!("unknown field {where_label}.{k}"),
            });
        }
        for &k in EXTERNAL_QUOTE_KEYS {
            match tbl.get(k) {
                None => faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "external-quote".to_owned(),
                    message: format!("{where_label} needs {k}"),
                }),
                Some(v) if k == "verified" => {
                    if !v.is_bool() {
                        faults.push(CatalogueFault {
                            scope: scope.to_owned(),
                            cause: CatalogueFaultCause::Schema,
                            code: "external-quote".to_owned(),
                            message: format!("{where_label}.verified is not a boolean"),
                        });
                    }
                }
                Some(v) => {
                    if v.as_str().is_none_or(|s| s.trim().is_empty()) {
                        faults.push(CatalogueFault {
                            scope: scope.to_owned(),
                            cause: CatalogueFaultCause::Schema,
                            code: "external-quote".to_owned(),
                            message: format!("{where_label}.{k} is not a non-empty text"),
                        });
                    }
                }
            }
        }
        if let Some(ref spec_names) = ctx.spec_names
            && let Some(pin) = table_nonempty_str(tbl, "pin")
            && !spec_names.contains(pin)
        {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "external-quote".to_owned(),
                message: format!("{where_label}.pin {pin} names no [[spec]] of specs/SPECS.toml"),
            });
        }
    }

    let mut cited_fields: Vec<(String, Option<&str>)> = vec![
        ("ruling.reason".to_owned(), ruling.get("reason").and_then(Value::as_str)),
        (
            "ruling.statement".to_owned(),
            ruling.get("statement").and_then(Value::as_str),
        ),
        (
            "ruling.kore.statement".to_owned(),
            ruling
                .get("kore")
                .and_then(Value::as_table)
                .and_then(|k| k.get("statement"))
                .and_then(Value::as_str),
        ),
    ];
    for (idx, r) in readings_of(entry).into_iter().enumerate() {
        for field in ["statement", "answer", "consequence"] {
            cited_fields.push((
                format!("reading[{idx}].{field}"),
                r.get(field).and_then(Value::as_str),
            ));
        }
    }
    for (where_label, prose_opt) in cited_fields {
        let Some(prose) = prose_opt else {
            continue;
        };
        let mut missing = BTreeSet::new();
        for index in find_external_quote_indices(prose) {
            if index >= quotes.len() {
                missing.insert(index);
            }
        }
        for n in missing {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "external-quote-cite".to_owned(),
                message: format!(
                    "{where_label} cites external_quote[{n}], but only {} quotes exist",
                    quotes.len()
                ),
            });
        }
    }
}

fn validate_rules_table(
    scope: &str,
    entry: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let Some(rules_val) = entry.get("rules") else {
        return;
    };
    let Some(rules) = rules_val.as_table() else {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "rules".to_owned(),
            message: "rules is not a table".to_owned(),
        });
        return;
    };
    for k in extra_keys(rules, RULES_ALL_KEYS) {
        faults.push(CatalogueFault {
            scope: scope.to_owned(),
            cause: CatalogueFaultCause::Schema,
            code: "unknown-field".to_owned(),
            message: format!("unknown field rules.{k}"),
        });
    }
    for &k in RULES_ALL_KEYS {
        if let Some(val) = rules.get(k) {
            let valid = string_list(Some(val))
                .is_some_and(|xs| !xs.is_empty() && xs.iter().all(|s| !s.trim().is_empty()));
            if !valid {
                faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "rules".to_owned(),
                    message: format!("rules.{k} must be a non-empty list of non-empty names"),
                });
            }
        }
    }
    let ruling = entry.get("ruling").and_then(Value::as_table);
    let ruling_hooks: Vec<String> = match ruling.and_then(|r| r.get("hook")) {
        Some(Value::String(s)) if !s.trim().is_empty() => vec![s.clone()],
        Some(v) => string_list(Some(v)).unwrap_or_default(),
        None => Vec::new(),
    };
    let rules_hooks = string_list(rules.get("hook")).unwrap_or_default();
    let mut all_hooks: BTreeSet<&str> = BTreeSet::new();
    for h in &rules_hooks {
        all_hooks.insert(h.as_str());
    }
    for h in &ruling_hooks {
        all_hooks.insert(h.as_str());
    }
    if let Some(undescribed) = string_list(rules.get("undescribed")) {
        for h in undescribed {
            if !all_hooks.contains(h.as_str()) {
                faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "rules-undescribed".to_owned(),
                    message: format!(
                        "rules.undescribed: {h} is not in [rules].hook or [ruling].hook"
                    ),
                });
            }
        }
    }
    if ruling
        .and_then(|r| r.get("form"))
        .and_then(Value::as_str)
        == Some("hook-value")
    {
        for h in &rules_hooks {
            if ruling_hooks.contains(h) {
                faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "rules-hook-repeated".to_owned(),
                    message: format!("rules.hook repeats {h} already named in [ruling].hook"),
                });
            }
        }
    }
    let _ = RULE_KIND_KEYS;
}

fn validate_kore_open(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    kore: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    if raw.dir_kind != EntryKind::Text {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "kore-open".to_owned(),
            message: "ruling.kore.open stands at a text entry only".to_owned(),
        });
    }
    if kore.contains_key("end") {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "kore-open".to_owned(),
            message: "ruling.kore.open stands at a text with no ruling.kore.end".to_owned(),
        });
    }
    let Some(ids) = string_list(kore.get("open")) else {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "kore-open".to_owned(),
            message: "ruling.kore.open is not a non-empty list of distinct ids".to_owned(),
        });
        return;
    };
    if ids.is_empty() || !all_distinct(&ids) {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "kore-open".to_owned(),
            message: "ruling.kore.open is not a non-empty list of distinct ids".to_owned(),
        });
        return;
    }
    let rests = string_list(entry.get("rests_on")).unwrap_or_default();
    let ruling = entry.get("ruling").and_then(Value::as_table);
    let mut prose = String::new();
    if let Some(s) = table_nonempty_str(kore, "statement") {
        prose.push_str(s);
        prose.push(' ');
    }
    if let Some(s) = ruling.and_then(|r| table_nonempty_str(r, "reason")) {
        prose.push_str(s);
    }
    for one in &ids {
        if ctx.named_bare(one).is_none() {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "kore-open".to_owned(),
                message: format!("ruling.kore.open: {one} names no entry"),
            });
            continue;
        }
        if ctx.status_of_full(one) != Some(RulingStatus::Unsettled) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "kore-open".to_owned(),
                message: format!("ruling.kore.open: {one} is settled"),
            });
        }
        if one != &raw.full_id && !rests.contains(one) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "kore-open".to_owned(),
                message: format!("ruling.kore.open: {one} is neither this entry nor in rests_on"),
            });
        }
        if !prose_mentions_id(&prose, one) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "kore-open-unnamed".to_owned(),
                message: format!(
                    "ruling.kore.open: {one} is named neither in ruling.kore.statement nor ruling.reason"
                ),
            });
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "validates all no-model proof record fields and strict/default alignment together"
)]
fn validate_no_model_proof_records(
    ctx: &ValidationContext<'_>,
    scope: &str,
    kore: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let mut sets: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(val) = kore.get("p3") {
        if let Some(arr) = val.as_array()
            && arr.iter().all(Value::is_table)
        {
            for (idx, item) in arr.iter().enumerate() {
                let Some(tbl) = item.as_table() else {
                    continue;
                };
                let where_label = format!("ruling.kore.p3[{idx}]");
                for k in extra_keys(tbl, NO_MODEL_PROOF_KEYS) {
                    faults.push(CatalogueFault {
                        scope: scope.to_owned(),
                        cause: CatalogueFaultCause::Schema,
                        code: "unknown-field".to_owned(),
                        message: format!("unknown field {where_label}.{k}"),
                    });
                }
                let ids_opt = string_list(tbl.get("nomodel"));
                if let Some(ref ids) = ids_opt
                    && !ids.is_empty()
                    && all_distinct(ids)
                {
                    for id in ids {
                        if ctx.named_bare(id).is_none() {
                            faults.push(CatalogueFault {
                                scope: scope.to_owned(),
                                cause: CatalogueFaultCause::Schema,
                                code: "nomodel-record".to_owned(),
                                message: format!("{where_label}.nomodel: {id} names no entry"),
                            });
                        }
                    }
                } else {
                    faults.push(CatalogueFault {
                        scope: scope.to_owned(),
                        cause: CatalogueFaultCause::Schema,
                        code: "nomodel-record".to_owned(),
                        message: format!(
                            "{where_label}.nomodel is not a non-empty list of distinct full ids"
                        ),
                    });
                }
                match tbl.get("under").and_then(Value::as_str) {
                    Some(u) if NO_MODEL_PROOF_UNDER.contains(&u) => {
                        if sets.contains_key(u) {
                            faults.push(CatalogueFault {
                                scope: scope.to_owned(),
                                cause: CatalogueFaultCause::Schema,
                                code: "nomodel-record".to_owned(),
                                message: format!("{where_label}: duplicate record under {u}"),
                            });
                        } else if let Some(ids) = ids_opt {
                            sets.insert(u.to_owned(), ids);
                        }
                    }
                    _ => faults.push(CatalogueFault {
                        scope: scope.to_owned(),
                        cause: CatalogueFaultCause::Schema,
                        code: "nomodel-record".to_owned(),
                        message: format!(
                            "{where_label}.under must be one of {}",
                            NO_MODEL_PROOF_UNDER.join(", ")
                        ),
                    }),
                }
                let ev = tbl.get("evidence").and_then(Value::as_str);
                if ev.is_none_or(|e| !NO_MODEL_PROOF_EVIDENCE.contains(&e)) {
                    faults.push(CatalogueFault {
                        scope: scope.to_owned(),
                        cause: CatalogueFaultCause::Schema,
                        code: "nomodel-record".to_owned(),
                        message: format!(
                            "{where_label}.evidence must be one of {}",
                            NO_MODEL_PROOF_EVIDENCE.join(", ")
                        ),
                    });
                }
                if (ev == Some("certified")) != table_nonempty_str(tbl, "certificate").is_some() {
                    faults.push(CatalogueFault {
                        scope: scope.to_owned(),
                        cause: CatalogueFaultCause::Schema,
                        code: "nomodel-record".to_owned(),
                        message: format!(
                            "{where_label}: certificate is written exactly when evidence is certified"
                        ),
                    });
                }
            }
        } else {
            faults.push(CatalogueFault {
                scope: scope.to_owned(),
                cause: CatalogueFaultCause::Schema,
                code: "nomodel-record".to_owned(),
                message: "ruling.kore.p3 must be an array of tables".to_owned(),
            });
        }
    }

    let strict_nm = kore
        .get("end")
        .and_then(Value::as_table)
        .and_then(|e| string_list(e.get("nomodel")));
    let default_nm = kore
        .get("default_end")
        .and_then(Value::as_table)
        .and_then(|e| string_list(e.get("nomodel")));
    for (under, needed) in [("strict", strict_nm), ("default", default_nm)] {
        if let Some(ids) = needed {
            let matches = sets.get(under).is_some_and(|rec| same_string_set(rec, &ids));
            if !matches {
                faults.push(CatalogueFault {
                    scope: scope.to_owned(),
                    cause: CatalogueFaultCause::Schema,
                    code: "nomodel-record-missing".to_owned(),
                    message: format!(
                        "nomodel end under {under} has no matching [[ruling.kore.p3]] record"
                    ),
                });
            }
        }
    }
}

#[derive(Default)]
struct EndCheckOptions {
    open_at: Option<BTreeSet<String>>,
    refuse_at: Option<BTreeSet<String>>,
    alias_nomodel: Option<String>,
    taken: Option<BTreeSet<String>>,
}

#[expect(
    clippy::too_many_lines,
    reason = "validates all seven mutually exclusive expected-end variants in one coherent dispatch"
)]
fn validate_end_form(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    end_val: &Value,
    where_label: &str,
    opts: &EndCheckOptions,
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    let Some(end_tbl) = end_val.as_table() else {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-form".to_owned(),
            message: format!("{where_label} has exactly one of {}", END_KEYS.join(", ")),
        });
        return;
    };
    if end_tbl.len() != 1 {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-form".to_owned(),
            message: format!("{where_label} has exactly one of {}", END_KEYS.join(", ")),
        });
        return;
    }
    let Some((key, value)) = end_tbl.iter().next() else {
        return;
    };
    if !END_KEYS.contains(&key.as_str()) {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-form".to_owned(),
            message: format!("{where_label} has unknown end key {key}"),
        });
        return;
    }

    let Some(ruling) = entry.get("ruling").and_then(Value::as_table) else {
        return;
    };
    let effective_status = if opts.open_at.is_some() {
        Some(RulingStatus::Settled)
    } else {
        ruling
            .get("status")
            .and_then(Value::as_str)
            .and_then(parse_status)
    };
    let rests = string_list(entry.get("rests_on")).unwrap_or_default();

    if matches!(key.as_str(), "finals" | "nomodel" | "undetermined")
        && effective_status != Some(RulingStatus::Settled)
    {
        let kore_rests = ruling
            .get("kore")
            .and_then(Value::as_table)
            .and_then(|k| string_list(k.get("rests_on")));
        let used = kore_rests.as_deref().unwrap_or(&rests);
        for r in used {
            if ctx.named_bare(r).is_some() && ctx.status_of_full(r) == Some(RulingStatus::Unsettled)
            {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-settled-at-kore".to_owned(),
                    message: format!(
                        "{where_label}.{key} is settled at KORE level, but rests on unsettled {r}"
                    ),
                });
            }
        }
    }

    match key.as_str() {
        "finals" => {
            let ok = value.as_array().is_some_and(|arr| {
                arr.iter()
                    .all(|v| v.as_str().is_some_and(|s| !s.trim().is_empty()))
            });
            if !ok {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-finals".to_owned(),
                    message: format!("{where_label}.finals must be a list of non-empty pattern strings"),
                });
            }
        }
        "open" => {
            let ids = match value {
                Value::String(s) if !s.trim().is_empty() => Some(vec![s.clone()]),
                _ => string_list(Some(value)),
            };
            match ids {
                Some(list) if !list.is_empty() && all_distinct(&list) => {
                    for one in &list {
                        if ctx.named_bare(one).is_none() {
                            faults.push(CatalogueFault {
                                scope: scope.clone(),
                                cause: CatalogueFaultCause::Schema,
                                code: "end-open".to_owned(),
                                message: format!("{where_label}.open: {one} names no entry"),
                            });
                        } else if ctx.status_of_full(one) != Some(RulingStatus::Unsettled) {
                            faults.push(CatalogueFault {
                                scope: scope.clone(),
                                cause: CatalogueFaultCause::Schema,
                                code: "end-open".to_owned(),
                                message: format!("{where_label}.open: {one} is settled"),
                            });
                        } else if let Some(ref allowed) = opts.open_at
                            && !allowed.contains(one)
                        {
                            faults.push(CatalogueFault {
                                scope: scope.clone(),
                                cause: CatalogueFaultCause::Schema,
                                code: "end-open".to_owned(),
                                message: format!(
                                    "{where_label}.open: {one} is not permitted in this mode"
                                ),
                            });
                        } else if one != &raw.full_id && !rests.contains(one) {
                            faults.push(CatalogueFault {
                                scope: scope.clone(),
                                cause: CatalogueFaultCause::Schema,
                                code: "end-open".to_owned(),
                                message: format!(
                                    "{where_label}.open: {one} is neither this entry nor in rests_on"
                                ),
                            });
                        }
                    }
                }
                _ => faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-open".to_owned(),
                    message: format!("{where_label}.open must be an id or non-empty list of distinct ids"),
                }),
            }
        }
        "nomodel" => match string_list(Some(value)) {
            Some(list) if !list.is_empty() && all_distinct(&list) => {
                for id in &list {
                    validate_nomodel_id(ctx, raw, id, where_label, opts, &rests, faults);
                }
            }
            _ => faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "end-nomodel".to_owned(),
                message: format!(
                    "{where_label}.nomodel must be a non-empty array of distinct ids"
                ),
            }),
        },
        "refused" => {
            let Some(id) = value.as_str() else {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-refused".to_owned(),
                    message: format!("{where_label}.refused is not an entry id"),
                });
                return;
            };
            if ctx.named_bare(id).is_none() {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-refused".to_owned(),
                    message: format!("{where_label}.refused: {id} names no entry"),
                });
            } else if opts.refuse_at.as_ref().is_some_and(|s| s.contains(id))
                && ctx.status_of_full(id) == Some(RulingStatus::Unsettled)
            {
                // Permitted in default mode for open entries with decided defaults.
            } else if ctx.status_of_full(id) != Some(RulingStatus::Settled) {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-refused".to_owned(),
                    message: format!("{where_label}.refused: {id} is not settled"),
                });
            } else if id == raw.full_id && !refuses_itself(ruling) {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-refused".to_owned(),
                    message: format!(
                        "{where_label}.refused names this entry without form invalid or refuses = true"
                    ),
                });
            }
        }
        "unwritable" => {
            let ok = value.as_table().is_some_and(|t| {
                t.len() == 2
                    && table_nonempty_str(t, "sort").is_some()
                    && table_nonempty_str(t, "entry").is_some()
            });
            if !ok {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-unwritable".to_owned(),
                    message: format!(
                        "{where_label}.unwritable must be a table of exactly sort and entry"
                    ),
                });
            } else if let Some(ent) = value
                .as_table()
                .and_then(|t| table_nonempty_str(t, "entry"))
            {
                let base = ent.split(" (").next().unwrap_or(ent);
                if ctx.named_bare(base).is_none() {
                    faults.push(CatalogueFault {
                        scope: scope.clone(),
                        cause: CatalogueFaultCause::Schema,
                        code: "end-unwritable".to_owned(),
                        message: format!("{where_label}.unwritable.entry: {ent} names no entry"),
                    });
                }
            }
        }
        "undetermined" => {
            let ent = value
                .as_table()
                .filter(|t| t.len() == 1)
                .and_then(|t| table_nonempty_str(t, "entry"));
            match ent {
                None => faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "end-undetermined".to_owned(),
                    message: format!(
                        "{where_label}.undetermined must be a table with the single key entry"
                    ),
                }),
                Some(e_str) => {
                    if let Some(ref expected) = ctx.options.expected_undetermined_entry {
                        if e_str != expected {
                            faults.push(CatalogueFault {
                                scope: scope.clone(),
                                cause: CatalogueFaultCause::Schema,
                                code: "end-undetermined".to_owned(),
                                message: format!(
                                    "{where_label}.undetermined.entry is {e_str}, expected {expected}"
                                ),
                            });
                        }
                    } else {
                        let base = e_str.split(" (").next().unwrap_or(e_str);
                        if ctx.named_bare(base).is_none() {
                            faults.push(CatalogueFault {
                                scope: scope.clone(),
                                cause: CatalogueFaultCause::Schema,
                                code: "end-undetermined".to_owned(),
                                message: format!(
                                    "{where_label}.undetermined.entry: {e_str} names no entry"
                                ),
                            });
                        }
                    }
                }
            }
        }
        "unsupported"
            if value
                .as_str()
                .is_none_or(|s| s.trim().is_empty() || s.starts_with(ctx.prefix)) =>
        {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "end-unsupported".to_owned(),
                message: format!("{where_label}.unsupported is not a valid ticket name"),
            });
        }
        _ => {}
    }

    if ruling.get("form").and_then(Value::as_str) == Some("invalid") && key != "refused" {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-refused".to_owned(),
            message: "the end of a text of form invalid must be refused".to_owned(),
        });
    }
    if ruling.get("refuses").and_then(Value::as_bool) == Some(true) && key != "refused" {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-refused".to_owned(),
            message: "the end of an entry with refuses = true must be refused".to_owned(),
        });
    }
    if raw.dir_kind == EntryKind::Text {
        if !is_hand_written_kore(entry) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "end-text".to_owned(),
                message: "an end at a text entry is of a hand-written KORE text only".to_owned(),
            });
        } else if matches!(key.as_str(), "finals" | "open" | "nomodel")
            && !raw.abs_dir.join(START_KORE_FILE).is_file()
        {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "end-start".to_owned(),
                message: format!("an end of {key} needs {START_KORE_FILE} in the entry directory"),
            });
        }
    }
}

fn validate_nomodel_id(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    value: &str,
    where_label: &str,
    opts: &EndCheckOptions,
    rests: &[String],
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    if let Some((bare, _, _)) = parse_reading_id(ctx.prefix, value) {
        if !ctx.has_bare(bare) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "end-nomodel".to_owned(),
                message: format!("{where_label}.nomodel: {value} names no entry"),
            });
        } else if !opts.taken.as_ref().is_some_and(|t| t.contains(value)) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "end-nomodel".to_owned(),
                message: format!(
                    "{where_label}.nomodel: {value} is a reading id not active at this end"
                ),
            });
        }
        return;
    }
    if ctx.named_bare(value).is_none() {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-nomodel".to_owned(),
            message: format!("{where_label}.nomodel: {value} names no entry"),
        });
    } else if let Some(ref alias_target_entry) = opts.alias_nomodel {
        if value != alias_target_entry {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "end-nomodel".to_owned(),
                message: format!(
                    "{where_label}.nomodel: {value} is not the alias target entry {alias_target_entry}"
                ),
            });
        }
    } else if ctx.status_of_full(value) != Some(RulingStatus::Settled) {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-nomodel".to_owned(),
            message: format!("{where_label}.nomodel: {value} is not settled"),
        });
    } else if value != raw.full_id && !rests.iter().any(|r| r == value) {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "end-nomodel".to_owned(),
            message: format!(
                "{where_label}.nomodel: {value} is neither this entry nor in rests_on"
            ),
        });
    }
}

fn validate_default_end(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    kore: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let Some(val_tbl) = kore.get("default_end").and_then(Value::as_table) else {
        faults.push(CatalogueFault {
            scope: raw.relative_dir.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "default-end".to_owned(),
            message: "ruling.kore.default_end is not a table".to_owned(),
        });
        return;
    };
    let strict = open_ids_of(Some(&Value::Table(kore.clone())));
    if strict.is_empty() {
        faults.push(CatalogueFault {
            scope: raw.relative_dir.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "default-end".to_owned(),
            message: "ruling.kore.default_end stands beside an open ruling.kore.end only".to_owned(),
        });
        return;
    }
    validate_default_end_table(
        ctx,
        raw,
        entry,
        val_tbl,
        "ruling.kore.default_end",
        &strict,
        true,
        faults,
    );
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "shared default-end validator for both top-level and per-reading default_end tables"
)]
fn validate_default_end_table(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    value: &toml::Table,
    where_label: &str,
    strict: &BTreeSet<String>,
    own_admitted: bool,
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    let rests = string_list(entry.get("rests_on")).unwrap_or_default();
    let mut over: BTreeSet<String> = strict.clone();
    over.extend(rests);
    if own_admitted {
        over.insert(raw.full_id.clone());
    } else {
        over.remove(&raw.full_id);
    }

    let mut defaults_map: BTreeMap<String, (String, &toml::Table)> = BTreeMap::new();
    for id in &over {
        let other = if id == &raw.full_id {
            Some(entry)
        } else {
            ctx.named_bare(id).and_then(|b| ctx.entry_table(b))
        };
        if let Some(other_tbl) = other {
            for d in defaults_of(other_tbl) {
                if let Some(param) = table_nonempty_str(d, "parameter") {
                    defaults_map.insert(param.to_owned(), (id.clone(), d));
                }
            }
        }
    }

    let mine: BTreeSet<String> = if own_admitted {
        BTreeSet::new()
    } else {
        defaults_of(entry)
            .into_iter()
            .filter_map(|d| table_nonempty_str(d, "parameter").map(str::to_owned))
            .collect()
    };

    let readings_tbl = value.get("readings").and_then(Value::as_table).filter(|t| {
        !t.is_empty()
            && t.values()
                .all(|v| v.as_str().is_some_and(|s| !s.trim().is_empty()))
    });
    if readings_tbl.is_none() {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "default-end-readings".to_owned(),
            message: format!("{where_label}.readings must be a non-empty table of parameter = reading"),
        });
    }
    let mut read_entries = BTreeSet::new();
    if let Some(rtbl) = readings_tbl {
        for (param, rval) in rtbl {
            let reading = rval.as_str().unwrap_or("");
            if mine.contains(param) {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "default-end-readings".to_owned(),
                    message: format!("{where_label}.readings: {param} is this entry's own default"),
                });
                continue;
            }
            let Some((owner, def_tbl)) = defaults_map.get(param) else {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "default-end-readings".to_owned(),
                    message: format!(
                        "{where_label}.readings: {param} is not a [default] parameter of any relevant entry"
                    ),
                });
                continue;
            };
            read_entries.insert(owner.clone());
            let allowed: Vec<String> = if let Some(r) = table_nonempty_str(def_tbl, "reading") {
                vec![r.to_owned()]
            } else {
                string_list(def_tbl.get("picks")).unwrap_or_default()
            };
            let policy = if def_tbl.contains_key("reading") {
                None
            } else {
                table_nonempty_str(def_tbl, "policy")
            };
            if !allowed.iter().any(|a| a == reading) && policy != Some(reading) {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "default-end-readings".to_owned(),
                    message: format!(
                        "{where_label}.readings: {param} = \"{reading}\" disagrees with {owner}'s default"
                    ),
                });
            }
        }
    }

    let with_default: BTreeSet<String> = defaults_map
        .values()
        .map(|(owner, _)| owner.clone())
        .collect();
    for one in strict {
        if with_default.contains(one) && !read_entries.contains(one) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "default-end-readings".to_owned(),
                message: format!(
                    "{where_label}.readings names no reading for {one}, which has a [default]"
                ),
            });
        }
    }

    let mut end_only = toml::Table::new();
    for (k, v) in value {
        if k != "readings" {
            end_only.insert(k.clone(), v.clone());
        }
    }
    let open_at = strict
        .iter()
        .filter(|id| !with_default.contains(*id))
        .cloned()
        .collect();
    let refuse_at = strict
        .iter()
        .filter(|id| with_default.contains(*id))
        .cloned()
        .collect();
    validate_end_form(
        ctx,
        raw,
        entry,
        &Value::Table(end_only),
        where_label,
        &EndCheckOptions {
            open_at: Some(open_at),
            refuse_at: Some(refuse_at),
            ..EndCheckOptions::default()
        },
        faults,
    );
}

#[expect(
    clippy::too_many_lines,
    reason = "validates reading-scoped ends, alias nomodel ends, default ends, and restatements"
)]
fn validate_reading_ends(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    let readings = readings_of(entry);
    let kore = entry.get("ruling").and_then(Value::as_table).and_then(|r| r.get("kore"));
    let strict = open_ids_of(kore);
    let all_rids = reading_ids_of(ctx.prefix, &raw.id, entry);

    for (idx, r) in readings.iter().enumerate() {
        let Some(rkore_val) = r.get("kore") else {
            continue;
        };
        let where_label = format!("reading[{idx}].kore");
        if is_alias(r) {
            if raw.dir_kind != EntryKind::Case || !is_alias_nomodel_end(r) {
                continue;
            }
            let Some(same_as) = r.get("same_as").and_then(Value::as_str) else {
                continue;
            };
            let Some((target_bare, _, _)) = parse_reading_id(ctx.prefix, same_as) else {
                continue;
            };
            let target_full = format!("{}{target_bare}", ctx.prefix);
            if !strict.contains(&target_full) {
                faults.push(CatalogueFault {
                    scope: scope.clone(),
                    cause: CatalogueFaultCause::Schema,
                    code: "reading-end".to_owned(),
                    message: format!(
                        "{where_label}.end stands beside an open ruling.kore.end naming {target_full}"
                    ),
                });
                continue;
            }
            if let Some(end_val) = rkore_val.as_table().and_then(|t| t.get("end")) {
                let open_at = strict
                    .iter()
                    .filter(|id| *id != &target_full)
                    .cloned()
                    .collect();
                let mut taken = BTreeSet::new();
                taken.insert(same_as.to_owned());
                validate_end_form(
                    ctx,
                    raw,
                    entry,
                    end_val,
                    &format!("{where_label}.end"),
                    &EndCheckOptions {
                        open_at: Some(open_at),
                        alias_nomodel: Some(target_full),
                        taken: Some(taken),
                        ..EndCheckOptions::default()
                    },
                    faults,
                );
            }
            continue;
        }
        let Some(rkore) = rkore_val.as_table() else {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "reading-end".to_owned(),
                message: format!("{where_label} must hold end alone or end and default_end"),
            });
            continue;
        };
        let keys_ok = (rkore.len() == 1 && rkore.contains_key("end"))
            || (rkore.len() == 2 && rkore.contains_key("end") && rkore.contains_key("default_end"));
        if !keys_ok {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "reading-end".to_owned(),
                message: format!("{where_label} must hold end alone or end and default_end"),
            });
            continue;
        }
        if !strict.contains(&raw.full_id) {
            faults.push(CatalogueFault {
                scope: scope.clone(),
                cause: CatalogueFaultCause::Schema,
                code: "reading-end".to_owned(),
                message: format!(
                    "{where_label}.end stands beside an open ruling.kore.end naming this entry"
                ),
            });
            continue;
        }
        let rname = r.get("name").and_then(Value::as_str).unwrap_or("");
        let taken: BTreeSet<String> = all_rids
            .iter()
            .filter(|(_, n)| n == rname)
            .map(|(h, _)| h.clone())
            .collect();
        let open_at = strict
            .iter()
            .filter(|id| *id != &raw.full_id)
            .cloned()
            .collect();
        if let Some(end_val) = rkore.get("end") {
            validate_end_form(
                ctx,
                raw,
                entry,
                end_val,
                &format!("{where_label}.end"),
                &EndCheckOptions {
                    open_at: Some(open_at),
                    taken: Some(taken),
                    ..EndCheckOptions::default()
                },
                faults,
            );
            if let Some(de_val) = rkore.get("default_end") {
                let dw = format!("{where_label}.default_end");
                if let Some(de_tbl) = de_val.as_table() {
                    let mut synth = toml::Table::new();
                    synth.insert("end".to_owned(), end_val.clone());
                    let ids = open_ids_of(Some(&Value::Table(synth)));
                    if ids.is_empty() {
                        faults.push(CatalogueFault {
                            scope: scope.clone(),
                            cause: CatalogueFaultCause::Schema,
                            code: "default-end".to_owned(),
                            message: format!(
                                "{dw} stands beside an open [reading.kore.end] only"
                            ),
                        });
                    } else {
                        validate_default_end_table(
                            ctx, raw, entry, de_tbl, &dw, &ids, false, faults,
                        );
                    }
                } else {
                    faults.push(CatalogueFault {
                        scope: scope.clone(),
                        cause: CatalogueFaultCause::Schema,
                        code: "default-end".to_owned(),
                        message: format!("{dw} is not a table"),
                    });
                }
            }
        }
    }

    // Restated reading check
    if let Some(restated) = restated_reading(entry)
        && let Some(found) = readings
            .iter()
            .find(|r| r.get("name").and_then(Value::as_str) == Some(restated.as_str()))
        && !found.contains_key("kore")
    {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Schema,
            code: "reading-end-missing".to_owned(),
            message: format!(
                "reading {restated}, restated by ruling.kore.default_end, has no [reading.kore.end]"
            ),
        });
    }
}

fn validate_registry_rows(ctx: &ValidationContext<'_>, rows: &[toml::Table]) -> Vec<String> {
    let mut out = Vec::new();
    let mut names: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut entries: BTreeMap<String, Vec<usize>> = BTreeMap::new();

    for (idx, row) in rows.iter().enumerate() {
        let where_label = table_nonempty_str(row, "name")
            .map_or_else(|| format!("parameter[{idx}]"), |n| format!("parameter[{idx}] ({n})"));
        if let Some(n) = table_nonempty_str(row, "name")
            && is_descriptive_name(n, &ctx.prefix_word)
        {
            names.entry(n.to_owned()).or_default().push(idx);
        } else {
            out.push(format!("{where_label}: name is not a descriptive name"));
        }
        if row.contains_key("point")
            && table_nonempty_str(row, "point")
                .is_none_or(|p| !is_descriptive_name(p, &ctx.prefix_word))
        {
            out.push(format!("{where_label}: point is not a descriptive name"));
        }
        if let Some(ent) = table_nonempty_str(row, "entry")
            && ctx.named_bare(ent).is_some()
        {
            entries.entry(ent.to_owned()).or_default().push(idx);
        } else {
            out.push(format!(
                "{where_label}: entry names no entry of the catalogue by its full id"
            ));
        }
        let dflt = table_nonempty_str(row, "default");
        let policy = table_nonempty_str(row, "policy");
        match row.get("status").and_then(Value::as_str) {
            Some(s) if OPEN_POINT_STATUSES.contains(&s) => {
                if s == "decided" && dflt.is_some() == policy.is_some() {
                    out.push(format!(
                        "{where_label}: a decided parameter has exactly one of default and policy"
                    ));
                }
                if s == "undecided"
                    && (dflt.is_some() || policy.is_some() || row.contains_key("picks"))
                {
                    out.push(format!(
                        "{where_label}: an undecided parameter has no default, policy or picks"
                    ));
                }
            }
            _ => out.push(format!(
                "{where_label}: status is not one of {}",
                OPEN_POINT_STATUSES.join(", ")
            )),
        }
        if policy.is_some() && string_list(row.get("picks")).is_none() {
            out.push(format!("{where_label}: a policy needs picks"));
        }
        if policy.is_none() && row.contains_key("picks") {
            out.push(format!("{where_label}: picks stands with policy only"));
        }
    }

    for (name, at) in names {
        if at.len() > 1 {
            out.push(format!("duplicate registry parameter name {name}"));
        }
    }
    for (ent, at) in entries {
        if at.len() < 2 {
            continue;
        }
        let mut pts: BTreeMap<&str, usize> = BTreeMap::new();
        let mut all_have_points = true;
        for &i in &at {
            if let Some(p) = table_nonempty_str(&rows[i], "point") {
                *pts.entry(p).or_insert(0) += 1;
            } else {
                all_have_points = false;
            }
        }
        if !all_have_points {
            out.push(format!(
                "multiple registry parameters name {ent} without distinct points"
            ));
            continue;
        }
        for (p, count) in pts {
            if count > 1 {
                out.push(format!("multiple registry parameters name point {p} of {ent}"));
            }
        }
    }
    out
}

#[expect(
    clippy::too_many_lines,
    reason = "validates full 1-to-1 registry agreement across defaults, points, aliases, and values"
)]
fn validate_entry_registry(
    ctx: &ValidationContext<'_>,
    raw: &RawEntry,
    entry: &toml::Table,
    rows: &[toml::Table],
    faults: &mut Vec<CatalogueFault>,
) {
    let scope = &raw.relative_dir;
    let push = |faults: &mut Vec<CatalogueFault>, code: &str, msg: String| {
        faults.push(CatalogueFault {
            scope: scope.clone(),
            cause: CatalogueFaultCause::Registry,
            code: code.to_owned(),
            message: msg,
        });
    };

    let mine: Vec<&toml::Table> = rows
        .iter()
        .filter(|r| table_nonempty_str(r, "entry") == Some(raw.full_id.as_str()))
        .collect();
    let several = entry.get("default").is_some_and(Value::is_array);
    let tables = defaults_of(entry);

    let mut rows_by_point: BTreeMap<Option<&str>, Vec<&toml::Table>> = BTreeMap::new();
    for &r in &mine {
        let key = table_nonempty_str(r, "point");
        rows_by_point.entry(key).or_default().push(r);
    }

    let mut paired = true;
    for (pt, at) in &rows_by_point {
        if at.len() > 1 {
            push(
                faults,
                "registry-rows",
                format!(
                    "{} registry parameters name this entry{}",
                    at.len(),
                    pt.map_or_else(String::new, |p| format!(" at point {p}"))
                ),
            );
            paired = false;
        }
    }

    if paired {
        let mut keys_of_tables: Vec<Option<&str>> = Vec::new();
        for (idx, d) in tables.iter().enumerate() {
            let k = if several {
                table_nonempty_str(d, "point")
            } else {
                None
            };
            keys_of_tables.push(k);
            let where_label = if several {
                format!("default[{idx}]")
            } else {
                "default".to_owned()
            };
            let Some(row) = rows_by_point.get(&k).and_then(|v| v.first().copied()) else {
                push(
                    faults,
                    "registry-unpaired",
                    format!("{where_label} has no matching registry row"),
                );
                continue;
            };
            if row.get("status").and_then(Value::as_str) != Some("decided") {
                push(
                    faults,
                    "registry-undecided",
                    format!("{where_label} stands where registry parameter is undecided"),
                );
                continue;
            }
            for (mine_k, theirs_k) in [
                ("parameter", "name"),
                ("reading", "default"),
                ("policy", "policy"),
            ] {
                let a = table_nonempty_str(d, mine_k);
                let b = table_nonempty_str(row, theirs_k);
                if a != b {
                    push(
                        faults,
                        "registry-disagrees",
                        format!("{where_label}.{mine_k} disagrees with registry {theirs_k}"),
                    );
                }
            }
            let a_picks = string_list(d.get("picks")).unwrap_or_default();
            let b_picks = string_list(row.get("picks")).unwrap_or_default();
            if !same_string_set(&a_picks, &b_picks) {
                push(
                    faults,
                    "registry-disagrees",
                    format!("{where_label}.picks disagrees with registry picks"),
                );
            }
        }

        for (&k, at) in &rows_by_point {
            let row = at[0];
            if row.get("status").and_then(Value::as_str) != Some("decided")
                || keys_of_tables.contains(&k)
            {
                continue;
            }
            push(
                faults,
                "registry-no-default",
                format!(
                    "registry decides parameter {} of this entry without matching default table",
                    table_nonempty_str(row, "name").unwrap_or("<unnamed>")
                ),
            );
        }

        let mut declared: BTreeSet<&str> = BTreeSet::new();
        for pt in keys_of_tables.into_iter().flatten() {
            declared.insert(pt);
        }
        for pt in rows_by_point.keys().copied().flatten() {
            declared.insert(pt);
        }
        for (idx, r) in readings_of(entry).into_iter().enumerate() {
            if let Some(pts) = string_list(r.get("points")) {
                for p in pts {
                    if !declared.contains(p.as_str()) {
                        push(
                            faults,
                            "registry-point",
                            format!(
                                "reading[{idx}].points names {p}, declared in neither [[default]] nor registry"
                            ),
                        );
                    }
                }
            }
        }
    }

    // default_end.readings against registry
    let named_rows: BTreeMap<&str, &toml::Table> = rows
        .iter()
        .filter_map(|r| table_nonempty_str(r, "name").map(|n| (n, r)))
        .collect();
    let mut ends: Vec<(String, &toml::Table)> = Vec::new();
    if let Some(de) = entry
        .get("ruling")
        .and_then(Value::as_table)
        .and_then(|r| r.get("kore"))
        .and_then(Value::as_table)
        .and_then(|k| k.get("default_end"))
        .and_then(Value::as_table)
    {
        ends.push(("ruling.kore.default_end".to_owned(), de));
    }
    for r in readings_of(entry) {
        if let Some(de) = r
            .get("kore")
            .and_then(Value::as_table)
            .and_then(|k| k.get("default_end"))
            .and_then(Value::as_table)
        {
            let rname = table_nonempty_str(r, "name").unwrap_or("?");
            ends.push((format!("reading {rname}.kore.default_end"), de));
        }
    }
    for (where_label, de) in ends {
        let Some(rtbl) = de.get("readings").and_then(Value::as_table) else {
            continue;
        };
        for (param, rval) in rtbl {
            let Some(reading) = rval.as_str() else {
                continue;
            };
            let Some(&row) = named_rows.get(param.as_str()) else {
                push(
                    faults,
                    "registry-default-end",
                    format!("{where_label}.readings: {param} is not in the registry"),
                );
                continue;
            };
            if row.get("status").and_then(Value::as_str) != Some("decided") {
                push(
                    faults,
                    "registry-default-end",
                    format!("{where_label}.readings: registry parameter {param} is not decided"),
                );
                continue;
            }
            let theirs = table_nonempty_str(row, "default");
            let allowed: Vec<String> = if let Some(d) = theirs {
                vec![d.to_owned()]
            } else {
                string_list(row.get("picks")).unwrap_or_default()
            };
            let policy = if theirs.is_none() && !allowed.is_empty() {
                table_nonempty_str(row, "policy")
            } else {
                None
            };
            if !allowed.iter().any(|a| a == reading) && policy != Some(reading) {
                push(
                    faults,
                    "registry-default-end",
                    format!(
                        "{where_label}.readings: {param} = \"{reading}\" disagrees with registry"
                    ),
                );
            }
        }
    }

    // Aliases target registered parameter
    for (idx, r) in readings_of(entry).into_iter().enumerate() {
        let Some(same_as) = r.get("same_as").and_then(Value::as_str) else {
            continue;
        };
        let Some((bare, pt, _)) = parse_reading_id(ctx.prefix, same_as) else {
            continue;
        };
        let target_entry = format!("{}{bare}", ctx.prefix);
        let found = rows.iter().any(|row| {
            table_nonempty_str(row, "entry") == Some(target_entry.as_str())
                && table_nonempty_str(row, "point") == pt
        });
        if !found {
            push(
                faults,
                "registry-alias",
                format!(
                    "reading[{idx}].same_as: {same_as} is a reading of no parameter with a registry row"
                ),
            );
        }
    }

    // Registered entry readings carry value
    if !mine.is_empty() {
        for (idx, r) in readings_of(entry).into_iter().enumerate() {
            if !r.contains_key("value") && !is_alias(r) {
                push(
                    faults,
                    "registry-value",
                    format!(
                        "reading[{idx}] has no value, required for entries named in the registry"
                    ),
                );
            }
        }
    }

    // Registry default/picks exist among entry readings (for their point)
    let all_names: BTreeSet<String> = readings_of(entry)
        .into_iter()
        .filter_map(|r| table_nonempty_str(r, "name").map(str::to_owned))
        .collect();
    let several_e = has_several_points(entry);
    for row in mine {
        let pt = if several_e {
            table_nonempty_str(row, "point")
        } else {
            None
        };
        let own_names: BTreeSet<String> = pt.map_or_else(
            || all_names.clone(),
            |p| readings_of_point(entry, p).into_iter().collect(),
        );
        if let Some(d) = table_nonempty_str(row, "default")
            && !own_names.contains(d)
        {
            push(
                faults,
                "registry-reading",
                format!("registry default {d} is no [[reading]] of this entry"),
            );
        }
        if let Some(picks) = string_list(row.get("picks")) {
            for p in picks {
                if !own_names.contains(&p) {
                    push(
                        faults,
                        "registry-reading",
                        format!("registry pick {p} is no [[reading]] of this entry"),
                    );
                }
            }
        }
    }
}

// =============================================================================
// Part B — Unified Citation, Label, Mutation, Premise, and Stamp Resolution
// =============================================================================

/// Category of artefact that cites a catalogue ruling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CitationSiteKind {
    /// Citation found in a K source file (`*.k`).
    RuleSource,
    /// Citation found in an expected-end document (`end.toml` or catalogue `entry.toml` ends).
    EndDocument,
    /// Citation found in a `DEFAULTS.toml` row.
    DefaultRow,
    /// Citation found in a `FLOW.toml` or `kayo.toml` `[[waiver]]` row.
    Waiver,
    /// Citation found in a `MUTATIONS.toml` row.
    Mutation,
    /// Citation found in a `STAMPS.toml` row.
    Stamp,
}

/// One resolved citation linking an artefact back to its canonical ruling entry ID.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CitationSite {
    /// Kind of artefact containing the citation.
    pub kind: CitationSiteKind,
    /// Path of the artefact file (relative to workspace root when inside root).
    pub path: PathBuf,
    /// Location inside the file (for example `"line 42"`, `"end[0].open"`, `"mutation[3] (id)"`).
    pub location: String,
    /// Canonical full ruling entry ID (for example `"spec:rule-slug"`).
    pub ruling_id: String,
    /// Exact raw citation token written at this site.
    pub cited_token: String,
}

/// Reverse index mapping every canonical ruling ID to all citing artefacts.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CitationIndex {
    /// Sorted, deduplicated citation sites per canonical full ruling entry ID.
    pub by_ruling: BTreeMap<String, Vec<CitationSite>>,
    /// Total number of citation sites indexed.
    pub total_citations: usize,
}

impl CitationIndex {
    fn record(&mut self, site: CitationSite) {
        self.by_ruling
            .entry(site.ruling_id.clone())
            .or_default()
            .push(site);
    }

    fn finalize(&mut self) {
        let mut total = 0_usize;
        for sites in self.by_ruling.values_mut() {
            sites.sort();
            sites.dedup();
            total += sites.len();
        }
        self.total_citations = total;
    }

    /// Returns all sorted citation sites for `ruling_id`.
    #[must_use]
    pub fn sites_for(&self, ruling_id: &str) -> &[CitationSite] {
        self.by_ruling.get(ruling_id).map_or(&[], Vec::as_slice)
    }
}

/// Category of violation detected during citation, label, mutation, premise, or stamp checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CitationViolationKind {
    /// Citation token does not resolve in the ruling catalogue.
    DanglingCitation,
    /// Malformed or missing required field in a checked artefact.
    SchemaViolation,
    /// Declared KORE rule label does not appear on any sentence of the compiled definition.
    UnknownRuleLabel,
    /// Mutation marked `expect = "survive"` lacks a non-empty rationale.
    MissingSurviveRationale,
    /// Violation of `PREMISES.toml` / `MUTATIONS.toml` bijection or coverage invariants.
    PremiseInvariant,
    /// Violation of `STAMPS.toml` schema or dependent existence checks.
    StampViolation,
}

/// Single diagnostic reported by [`check_citations`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CitationViolation {
    /// Classification of the violation.
    pub kind: CitationViolationKind,
    /// Artefact file where the violation occurred.
    pub path: PathBuf,
    /// Structured location within the file.
    pub location: String,
    /// Human-readable diagnostic message.
    pub message: String,
}

/// Summary statistics recorded during [`check_citations`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CitationCheckStats {
    /// Number of K source files scanned.
    pub k_source_files: usize,
    /// Number of resolved citations found in K source files.
    pub k_source_citations: usize,
    /// Number of end documents scanned (`end.toml` and catalogue `entry.toml` files).
    pub end_documents: usize,
    /// Number of resolved citations found in end documents.
    pub end_document_citations: usize,
    /// Number of `DEFAULTS.toml` rows checked.
    pub default_rows: usize,
    /// Number of `DEFAULTS.toml` labels checked.
    pub default_labels: usize,
    /// Whether compiled definition sentence labels were verified.
    pub labels_verified_against_definition: bool,
    /// Number of waiver rows checked across waiver files.
    pub waiver_rows: usize,
    /// Number of `MUTATIONS.toml` rows checked.
    pub mutation_rows: usize,
    /// Number of `PREMISES.toml` premises checked.
    pub premise_count: usize,
    /// Number of `STAMPS.toml` rows checked.
    pub stamp_rows: usize,
}

/// Complete result returned by [`check_citations`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CitationCheckReport {
    /// Reverse citation index across all checked artefacts.
    pub index: CitationIndex,
    /// All violations detected across citations, labels, mutations, premises, and stamps.
    pub violations: Vec<CitationViolation>,
    /// Counts of scanned artefacts and citations.
    pub stats: CitationCheckStats,
}

impl CitationCheckReport {
    /// Returns `true` when zero violations were found.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.violations.is_empty()
    }
}

/// Specification target for on-demand frontend compilation when checking `DEFAULTS.toml` labels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecCompileTarget {
    /// Main `.k` entry file (for example `kore.k`).
    pub main_file: PathBuf,
    /// Main semantic module name (for example `"KORE-NATIVE"`).
    pub main_module: String,
    /// Optional syntax module name.
    pub syntax_module: Option<String>,
    /// Extra include directories for `requires` resolution.
    pub include_dirs: Vec<PathBuf>,
}

/// Explicit set of artefacts to inspect during [`check_citations`].
///
/// Use [`CitationCheckInputs::discover`] to populate this automatically from either a flat
/// layout (`<root>/kore*.k`, `<root>/controls/`, `<root>/DEFAULTS.toml`, ...) or a nested
/// layout (`<root>/native/...`).
#[derive(Clone, Debug, Default)]
pub struct CitationCheckInputs<'a> {
    /// Workspace root used to make recorded [`CitationSite::path`] entries clean and relative.
    pub root: Option<PathBuf>,
    /// K source files to scan for ruling citations.
    pub k_source_files: Vec<PathBuf>,
    /// End documents (`end.toml` and catalogue `entry.toml` files) to check.
    pub end_documents: Vec<PathBuf>,
    /// Optional path to `DEFAULTS.toml`.
    pub defaults_path: Option<PathBuf>,
    /// Waiver-carrying manifests (`FLOW.toml`, `kayo.toml`, etc.).
    pub waiver_files: Vec<PathBuf>,
    /// Optional path to `MUTATIONS.toml`.
    pub mutations_path: Option<PathBuf>,
    /// Optional path to `PREMISES.toml`.
    pub premises_path: Option<PathBuf>,
    /// Optional path to `STAMPS.toml`.
    pub stamps_path: Option<PathBuf>,
    /// Optional pre-compiled KORE definition used to verify sentence `label` attributes.
    pub compiled_definition: Option<&'a Definition>,
    /// Optional K spec entry target compiled on demand when `compiled_definition` is `None`.
    pub compile_target: Option<SpecCompileTarget>,
}

impl CitationCheckInputs<'_> {
    /// Auto-discovers standard specification artefacts under `root`.
    ///
    /// Supports both flat layouts (where `kore*.k`, `controls/`, `DEFAULTS.toml`, `FLOW.toml`,
    /// `MUTATIONS.toml`, `PREMISES.toml`, `STAMPS.toml` sit directly under `root`) and nested
    /// layouts (where they sit under `root/native/`).
    ///
    /// # Errors
    /// Returns [`RulingIndexError::Io`] if reading a discovered directory fails.
    pub fn discover(root: &Path) -> Result<Self, RulingIndexError> {
        let native_dir = root.join("native");
        let spec_dir = if root.join("DEFAULTS.toml").is_file() || root.join("kayo.toml").is_file()
        {
            root.to_path_buf()
        } else if native_dir.is_dir() {
            native_dir
        } else {
            root.to_path_buf()
        };

        let mut k_source_files = collect_matching_files(&spec_dir, |name| {
            name.starts_with("kore")
                && Path::new(name)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("k"))
        })?;
        k_source_files.sort();

        let mut end_documents = Vec::new();
        for sub in ["controls", "native/controls", "malformed"] {
            let dir = root.join(sub);
            if dir.is_dir() {
                for child in list_child_dirs(&dir)? {
                    let p = dir.join(child).join("end.toml");
                    if p.is_file() {
                        end_documents.push(p);
                    }
                }
            }
        }
        for sub in ["cases", "texts"] {
            let dir = root.join(sub);
            if dir.is_dir() {
                for child in list_child_dirs(&dir)? {
                    let p = dir.join(child).join("entry.toml");
                    if p.is_file() {
                        end_documents.push(p);
                    }
                }
            }
        }
        end_documents.sort();
        end_documents.dedup();

        let defaults_path = first_existing(&[spec_dir.join("DEFAULTS.toml")]);
        let mut waiver_files = Vec::new();
        for candidate in [
            spec_dir.join("FLOW.toml"),
            spec_dir.join("kayo.toml"),
            root.join("FLOW.toml"),
            root.join("kayo.toml"),
        ] {
            if candidate.is_file() && !waiver_files.contains(&candidate) {
                waiver_files.push(candidate);
            }
        }
        let mutations_path = first_existing(&[
            spec_dir.join("MUTATIONS.toml"),
            root.join("MUTATIONS.toml"),
        ]);
        let premises_path = first_existing(&[
            spec_dir.join("PREMISES.toml"),
            root.join("PREMISES.toml"),
        ]);
        let stamps_path = first_existing(&[spec_dir.join("STAMPS.toml"), root.join("STAMPS.toml")]);

        Ok(Self {
            root: Some(root.to_path_buf()),
            k_source_files,
            end_documents,
            defaults_path,
            waiver_files,
            mutations_path,
            premises_path,
            stamps_path,
            compiled_definition: None,
            compile_target: None,
        })
    }
}

/// Extracts all sentence `label` attributes from a compiled KORE [`Definition`].
///
/// Includes exact attribute strings as well as `<MODULE>.<label>` and `<main_module>.<label>`
/// qualifications for bare labels so both `kompile`-qualified and frontend-bare labels match.
#[must_use]
pub fn collect_definition_labels(
    definition: &Definition,
    main_module: Option<&str>,
) -> BTreeSet<String> {
    let mut labels = BTreeSet::new();
    for module in &definition.modules {
        let mod_name = module.name.as_str();
        for sentence in &module.sentences {
            for attr in sentence.attributes() {
                let Pattern::Application { symbol, args, .. } = attr else {
                    continue;
                };
                if symbol.as_str() != "label" {
                    continue;
                }
                if let [Pattern::StringLiteral(lbl)] = args.as_ref() {
                    let s = lbl.as_str();
                    labels.insert(s.to_owned());
                    if !s.contains('.') {
                        labels.insert(format!("{mod_name}.{s}"));
                        if let Some(main) = main_module {
                            labels.insert(format!("{main}.{s}"));
                        }
                    }
                }
            }
        }
    }
    labels
}

/// Resolves citations, rule labels, mutation rationales, premise bijections, and stamps across
/// all configured specification artefacts, returning violations and a complete [`CitationIndex`].
///
/// # Errors
/// Returns [`RulingIndexError`] on filesystem I/O, TOML syntax, or on-demand frontend
/// compilation failures.
pub fn check_citations(
    catalogue: &RulingCatalogue,
    inputs: &CitationCheckInputs<'_>,
    options: &RulingIndexOptions,
) -> Result<CitationCheckReport, RulingIndexError> {
    let mut report = CitationCheckReport::default();
    let root = inputs.root.as_deref();

    // Compile definition on demand if requested and no pre-compiled definition was passed.
    let compiled_ws = if inputs.compiled_definition.is_none()
        && let Some(ref target) = inputs.compile_target
    {
        let compile_opts = CompileOptions {
            main_file: target.main_file.clone(),
            main_module: target.main_module.clone(),
            syntax_module: target.syntax_module.clone(),
            include_dirs: target.include_dirs.clone(),
            emit_standard_kore: false,
        };
        let ws = CompiledWorkspace::compile_from_disk(&compile_opts, &NullTelemetrySink).map_err(
            |err| RulingIndexError::FrontendCompile {
                path: target.main_file.clone(),
                message: err.to_string(),
            },
        )?;
        Some(ws)
    } else {
        None
    };

    let main_module_name = options
        .main_module
        .as_deref()
        .or_else(|| inputs.compile_target.as_ref().map(|t| t.main_module.as_str()));
    let compiled_labels = inputs
        .compiled_definition
        .or_else(|| compiled_ws.as_ref().map(CompiledWorkspace::definition))
        .map(|def| collect_definition_labels(def, main_module_name));
    report.stats.labels_verified_against_definition = compiled_labels.is_some();

    // 1. K source files
    for path in &inputs.k_source_files {
        check_k_source_file(catalogue, path, root, &mut report)?;
    }

    // 2. End documents
    for path in &inputs.end_documents {
        check_end_document_file(catalogue, path, root, &mut report)?;
    }

    // 3. DEFAULTS.toml
    if let Some(ref defaults_path) = inputs.defaults_path {
        check_defaults_file(
            catalogue,
            defaults_path,
            root,
            compiled_labels.as_ref(),
            &mut report,
        )?;
    }

    // 4. Waivers
    for path in &inputs.waiver_files {
        check_waiver_file(catalogue, path, root, &mut report)?;
    }

    // 5. MUTATIONS.toml & PREMISES.toml
    let mutation_ids = if let Some(ref mutations_path) = inputs.mutations_path {
        Some(check_mutations_file(
            catalogue,
            mutations_path,
            root,
            &mut report,
        )?)
    } else {
        None
    };

    if let Some(ref premises_path) = inputs.premises_path {
        check_premises_file(
            premises_path,
            root,
            mutation_ids.as_ref(),
            &mut report,
        )?;
    }

    // 6. STAMPS.toml (index + structural validation)
    if let Some(ref stamps_path) = inputs.stamps_path {
        check_stamps_into_report(
            catalogue,
            stamps_path,
            root,
            options,
            mutation_ids.as_ref(),
            compiled_labels.as_ref(),
            &mut report,
        )?;
    }

    report.index.finalize();
    report.violations.sort();
    report.violations.dedup();
    Ok(report)
}

fn check_k_source_file(
    catalogue: &RulingCatalogue,
    path: &Path,
    root: Option<&Path>,
    report: &mut CitationCheckReport,
) -> Result<(), RulingIndexError> {
    let text = read_text(path)?;
    report.stats.k_source_files += 1;
    let rel_path = display_rel_path(path, root);
    let prefix = &catalogue.citation_prefix;
    let lines: Vec<&str> = text.lines().collect();

    for (line_idx, line) in lines.iter().enumerate() {
        let lineno = line_idx + 1;
        for token in extract_prefixed_tokens_from_line(line, lines.get(line_idx + 1).copied(), prefix)
        {
            if let Some(resolved) = catalogue.resolve_citation(&token, false, true, true) {
                report.stats.k_source_citations += 1;
                report.index.record(CitationSite {
                    kind: CitationSiteKind::RuleSource,
                    path: rel_path.clone(),
                    location: format!("line {lineno}"),
                    ruling_id: resolved.entry_id,
                    cited_token: token,
                });
            } else {
                report.violations.push(CitationViolation {
                    kind: CitationViolationKind::DanglingCitation,
                    path: rel_path.clone(),
                    location: format!("line {lineno}"),
                    message: format!("unresolved citation {token}"),
                });
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "checks all end-document shapes (control, malformed, and catalogue entry ends)"
)]
fn check_end_document_file(
    catalogue: &RulingCatalogue,
    path: &Path,
    root: Option<&Path>,
    report: &mut CitationCheckReport,
) -> Result<(), RulingIndexError> {
    let doc = read_toml_table(path)?;
    report.stats.end_documents += 1;
    let rel_path = display_rel_path(path, root);

    // Control / malformed end.toml forms
    match doc.get("end") {
        Some(Value::Array(arr)) => {
            for (idx, item) in arr.iter().enumerate() {
                if let Some(tbl) = item.as_table() {
                    check_end_table_citations(
                        catalogue,
                        tbl,
                        &rel_path,
                        &format!("end[{idx}]"),
                        report,
                    );
                }
            }
        }
        Some(Value::Table(tbl)) => {
            check_end_table_citations(catalogue, tbl, &rel_path, "end", report);
        }
        _ => {}
    }
    if let Some(de) = doc.get("default_end").and_then(Value::as_table) {
        check_end_table_citations(catalogue, de, &rel_path, "default_end", report);
    }
    if let Some(Value::Array(p3)) = doc.get("p3") {
        for (idx, item) in p3.iter().enumerate() {
            if let Some(tbl) = item.as_table() {
                check_p3_nomodel_citations(
                    catalogue,
                    tbl,
                    &rel_path,
                    &format!("p3[{idx}].nomodel"),
                    report,
                );
            }
        }
    }

    // Catalogue entry.toml forms: [ruling.kore.end], [ruling.kore.default_end], [[ruling.kore.p3]], [[reading]][i].kore.*
    if let Some(kore) = doc
        .get("ruling")
        .and_then(Value::as_table)
        .and_then(|r| r.get("kore"))
        .and_then(Value::as_table)
    {
        if let Some(end_tbl) = kore.get("end").and_then(Value::as_table) {
            check_end_table_citations(catalogue, end_tbl, &rel_path, "ruling.kore.end", report);
        }
        if let Some(de_tbl) = kore.get("default_end").and_then(Value::as_table) {
            check_end_table_citations(
                catalogue,
                de_tbl,
                &rel_path,
                "ruling.kore.default_end",
                report,
            );
        }
        if let Some(Value::Array(open_arr)) = kore.get("open") {
            for item in open_arr {
                if let Some(s) = item.as_str() {
                    record_or_violate_end_citation(
                        catalogue,
                        s,
                        false,
                        false,
                        &rel_path,
                        "ruling.kore.open",
                        report,
                    );
                }
            }
        }
        if let Some(Value::Array(p3)) = kore.get("p3") {
            for (idx, item) in p3.iter().enumerate() {
                if let Some(tbl) = item.as_table() {
                    check_p3_nomodel_citations(
                        catalogue,
                        tbl,
                        &rel_path,
                        &format!("ruling.kore.p3[{idx}].nomodel"),
                        report,
                    );
                }
            }
        }
    }
    if let Some(Value::Array(readings)) = doc.get("reading") {
        for (idx, r) in readings.iter().enumerate() {
            if let Some(rkore) = r
                .as_table()
                .and_then(|t| t.get("kore"))
                .and_then(Value::as_table)
            {
                if let Some(end_tbl) = rkore.get("end").and_then(Value::as_table) {
                    check_end_table_citations(
                        catalogue,
                        end_tbl,
                        &rel_path,
                        &format!("reading[{idx}].kore.end"),
                        report,
                    );
                }
                if let Some(de_tbl) = rkore.get("default_end").and_then(Value::as_table) {
                    check_end_table_citations(
                        catalogue,
                        de_tbl,
                        &rel_path,
                        &format!("reading[{idx}].kore.default_end"),
                        report,
                    );
                }
            }
        }
    }
    Ok(())
}

fn check_end_table_citations(
    catalogue: &RulingCatalogue,
    tbl: &toml::Table,
    rel_path: &Path,
    where_label: &str,
    report: &mut CitationCheckReport,
) {
    if let Some(open_val) = tbl.get("open") {
        for s in string_or_string_list(open_val) {
            record_or_violate_end_citation(
                catalogue,
                s,
                false,
                false,
                rel_path,
                &format!("{where_label}.open"),
                report,
            );
        }
    }
    if let Some(nm_val) = tbl.get("nomodel") {
        for s in string_or_string_list(nm_val) {
            record_or_violate_end_citation(
                catalogue,
                s,
                false,
                true,
                rel_path,
                &format!("{where_label}.nomodel"),
                report,
            );
        }
    }
    if let Some(refused) = tbl.get("refused").and_then(Value::as_str) {
        record_or_violate_end_citation(
            catalogue,
            refused,
            false,
            false,
            rel_path,
            &format!("{where_label}.refused"),
            report,
        );
    }
    if let Some(unw) = tbl
        .get("unwritable")
        .and_then(Value::as_table)
        .and_then(|t| t.get("entry"))
        .and_then(Value::as_str)
    {
        record_or_violate_end_citation(
            catalogue,
            unw,
            true,
            false,
            rel_path,
            &format!("{where_label}.unwritable.entry"),
            report,
        );
    }
    if let Some(und) = tbl
        .get("undetermined")
        .and_then(Value::as_table)
        .and_then(|t| t.get("entry"))
        .and_then(Value::as_str)
    {
        record_or_violate_end_citation(
            catalogue,
            und,
            true,
            false,
            rel_path,
            &format!("{where_label}.undetermined.entry"),
            report,
        );
    }
    if let Some(Value::Array(readings_arr)) = tbl.get("readings") {
        for item in readings_arr {
            if let Some(s) = item.as_str() {
                record_or_violate_end_citation(
                    catalogue,
                    s,
                    false,
                    true,
                    rel_path,
                    &format!("{where_label}.readings"),
                    report,
                );
            }
        }
    }
}

fn check_p3_nomodel_citations(
    catalogue: &RulingCatalogue,
    tbl: &toml::Table,
    rel_path: &Path,
    where_label: &str,
    report: &mut CitationCheckReport,
) {
    if let Some(nm_val) = tbl.get("nomodel") {
        for s in string_or_string_list(nm_val) {
            record_or_violate_end_citation(
                catalogue,
                s,
                false,
                true,
                rel_path,
                where_label,
                report,
            );
        }
    }
}

fn record_or_violate_end_citation(
    catalogue: &RulingCatalogue,
    token: &str,
    allow_part_qualified: bool,
    allow_reading: bool,
    rel_path: &Path,
    location: &str,
    report: &mut CitationCheckReport,
) {
    if let Some(resolved) =
        catalogue.resolve_citation(token, allow_part_qualified, allow_reading, false)
    {
        report.stats.end_document_citations += 1;
        report.index.record(CitationSite {
            kind: CitationSiteKind::EndDocument,
            path: rel_path.to_path_buf(),
            location: location.to_owned(),
            ruling_id: resolved.entry_id,
            cited_token: token.to_owned(),
        });
    } else {
        report.violations.push(CitationViolation {
            kind: CitationViolationKind::DanglingCitation,
            path: rel_path.to_path_buf(),
            location: location.to_owned(),
            message: format!("unresolved citation {token}"),
        });
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "checks DEFAULTS.toml entry, reading/policy, picks, and compiled sentence labels"
)]
fn check_defaults_file(
    catalogue: &RulingCatalogue,
    path: &Path,
    root: Option<&Path>,
    compiled_labels: Option<&BTreeSet<String>>,
    report: &mut CitationCheckReport,
) -> Result<(), RulingIndexError> {
    let doc = read_toml_table(path)?;
    let rel_path = display_rel_path(path, root);
    let Some(Value::Array(rows)) = doc.get("default") else {
        report.violations.push(CitationViolation {
            kind: CitationViolationKind::SchemaViolation,
            path: rel_path,
            location: "default".to_owned(),
            message: "DEFAULTS.toml: `default` is not an array of tables".to_owned(),
        });
        return Ok(());
    };

    for (idx, item) in rows.iter().enumerate() {
        report.stats.default_rows += 1;
        let where_label = format!("default[{idx}]");
        let Some(row) = item.as_table() else {
            report.violations.push(CitationViolation {
                kind: CitationViolationKind::SchemaViolation,
                path: rel_path.clone(),
                location: where_label,
                message: "row is not a table".to_owned(),
            });
            continue;
        };

        // Entry citation
        let entry_id = if let Some(ent) = table_nonempty_str(row, "entry") {
            if let Some(resolved) = catalogue.resolve_citation(ent, false, false, false) {
                report.index.record(CitationSite {
                    kind: CitationSiteKind::DefaultRow,
                    path: rel_path.clone(),
                    location: format!("{where_label}.entry"),
                    ruling_id: resolved.entry_id.clone(),
                    cited_token: ent.to_owned(),
                });
                Some(resolved.entry_id)
            } else {
                report.violations.push(CitationViolation {
                    kind: CitationViolationKind::DanglingCitation,
                    path: rel_path.clone(),
                    location: format!("{where_label}.entry"),
                    message: format!("unresolved entry citation {ent}"),
                });
                None
            }
        } else {
            report.violations.push(CitationViolation {
                kind: CitationViolationKind::SchemaViolation,
                path: rel_path.clone(),
                location: format!("{where_label}.entry"),
                message: "missing non-empty entry field".to_owned(),
            });
            None
        };

        // Reading or policy/picks
        if let Some(reading_val) = row.get("reading") {
            match reading_val.as_str() {
                Some(rid) => {
                    if let Some(resolved) = catalogue.resolve_citation(rid, false, true, false) {
                        if resolved.kind != ResolvedCitationKind::Reading {
                            report.violations.push(CitationViolation {
                                kind: CitationViolationKind::DanglingCitation,
                                path: rel_path.clone(),
                                location: format!("{where_label}.reading"),
                                message: format!("{rid} is not a reading id"),
                            });
                        } else if entry_id
                            .as_deref()
                            .is_some_and(|e| e != resolved.entry_id.as_str())
                        {
                            report.violations.push(CitationViolation {
                                kind: CitationViolationKind::SchemaViolation,
                                path: rel_path.clone(),
                                location: format!("{where_label}.reading"),
                                message: format!(
                                    "reading {rid} belongs to {}, not row entry",
                                    resolved.entry_id
                                ),
                            });
                        } else {
                            report.index.record(CitationSite {
                                kind: CitationSiteKind::DefaultRow,
                                path: rel_path.clone(),
                                location: format!("{where_label}.reading"),
                                ruling_id: resolved.entry_id,
                                cited_token: rid.to_owned(),
                            });
                        }
                    } else {
                        report.violations.push(CitationViolation {
                            kind: CitationViolationKind::DanglingCitation,
                            path: rel_path.clone(),
                            location: format!("{where_label}.reading"),
                            message: format!("unresolved reading citation {rid}"),
                        });
                    }
                }
                None => report.violations.push(CitationViolation {
                    kind: CitationViolationKind::SchemaViolation,
                    path: rel_path.clone(),
                    location: format!("{where_label}.reading"),
                    message: "reading must be a string".to_owned(),
                }),
            }
        } else if let Some(policy) = table_nonempty_str(row, "policy") {
            let _ = policy;
            match string_list(row.get("picks")) {
                Some(picks) if !picks.is_empty() => {
                    if let Some(ref eid) = entry_id {
                        for pick in picks {
                            if !catalogue.entry_has_reading_name(eid, &pick) {
                                report.violations.push(CitationViolation {
                                    kind: CitationViolationKind::DanglingCitation,
                                    path: rel_path.clone(),
                                    location: format!("{where_label}.picks"),
                                    message: format!("pick {pick} is no reading of {eid}"),
                                });
                            }
                        }
                    }
                }
                _ => report.violations.push(CitationViolation {
                    kind: CitationViolationKind::SchemaViolation,
                    path: rel_path.clone(),
                    location: format!("{where_label}.picks"),
                    message: "policy row requires a non-empty picks list".to_owned(),
                }),
            }
        } else {
            report.violations.push(CitationViolation {
                kind: CitationViolationKind::SchemaViolation,
                path: rel_path.clone(),
                location: where_label.clone(),
                message: "default row needs either reading or policy".to_owned(),
            });
        }

        // Labels
        match string_list(row.get("labels")) {
            Some(labels) if !labels.is_empty() => {
                for label in labels {
                    if label.trim().is_empty() {
                        report.violations.push(CitationViolation {
                            kind: CitationViolationKind::SchemaViolation,
                            path: rel_path.clone(),
                            location: format!("{where_label}.labels"),
                            message: "label must be a non-empty string".to_owned(),
                        });
                        continue;
                    }
                    report.stats.default_labels += 1;
                    if let Some(known_labels) = compiled_labels
                        && !known_labels.contains(&label)
                    {
                        report.violations.push(CitationViolation {
                            kind: CitationViolationKind::UnknownRuleLabel,
                            path: rel_path.clone(),
                            location: format!("{where_label}.labels"),
                            message: format!(
                                "no sentence in the compiled definition carries label {label}"
                            ),
                        });
                    }
                }
            }
            _ => report.violations.push(CitationViolation {
                kind: CitationViolationKind::SchemaViolation,
                path: rel_path.clone(),
                location: format!("{where_label}.labels"),
                message: "labels must be a non-empty list of strings".to_owned(),
            }),
        }
    }
    Ok(())
}

fn check_waiver_file(
    catalogue: &RulingCatalogue,
    path: &Path,
    root: Option<&Path>,
    report: &mut CitationCheckReport,
) -> Result<(), RulingIndexError> {
    let doc = read_toml_table(path)?;
    let rel_path = display_rel_path(path, root);
    let Some(Value::Array(waivers)) = doc.get("waiver") else {
        return Ok(());
    };
    let prefix = &catalogue.citation_prefix;
    for (idx, item) in waivers.iter().enumerate() {
        report.stats.waiver_rows += 1;
        let Some(tbl) = item.as_table() else {
            continue;
        };
        let Some(cites_val) = tbl.get("cites") else {
            continue;
        };
        for cite in string_or_string_list(cites_val) {
            if !cite.starts_with(prefix) {
                continue;
            }
            if let Some(resolved) = catalogue.resolve_citation(cite, true, true, false) {
                report.index.record(CitationSite {
                    kind: CitationSiteKind::Waiver,
                    path: rel_path.clone(),
                    location: format!("waiver[{idx}].cites"),
                    ruling_id: resolved.entry_id,
                    cited_token: cite.to_owned(),
                });
            } else {
                report.violations.push(CitationViolation {
                    kind: CitationViolationKind::DanglingCitation,
                    path: rel_path.clone(),
                    location: format!("waiver[{idx}].cites"),
                    message: format!("unresolved waiver citation {cite}"),
                });
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "checks mutation IDs, explicit and prose citations, and survive rationales"
)]
fn check_mutations_file(
    catalogue: &RulingCatalogue,
    path: &Path,
    root: Option<&Path>,
    report: &mut CitationCheckReport,
) -> Result<BTreeSet<String>, RulingIndexError> {
    let doc = read_toml_table(path)?;
    let rel_path = display_rel_path(path, root);
    let mut ids = BTreeSet::new();
    let Some(Value::Array(rows)) = doc.get("mutation") else {
        report.violations.push(CitationViolation {
            kind: CitationViolationKind::SchemaViolation,
            path: rel_path,
            location: "mutation".to_owned(),
            message: "MUTATIONS.toml: missing [[mutation]] array".to_owned(),
        });
        return Ok(ids);
    };
    let prefix = &catalogue.citation_prefix;

    for (idx, item) in rows.iter().enumerate() {
        report.stats.mutation_rows += 1;
        let Some(tbl) = item.as_table() else {
            report.violations.push(CitationViolation {
                kind: CitationViolationKind::SchemaViolation,
                path: rel_path.clone(),
                location: format!("mutation[{idx}]"),
                message: "mutation entry is not a table".to_owned(),
            });
            continue;
        };
        let id = if let Some(s) = table_nonempty_str(tbl, "id") {
            if !ids.insert(s.to_owned()) {
                report.violations.push(CitationViolation {
                    kind: CitationViolationKind::SchemaViolation,
                    path: rel_path.clone(),
                    location: format!("mutation[{idx}] ({s})"),
                    message: format!("duplicate mutation id {s}"),
                });
            }
            s.to_owned()
        } else {
            report.violations.push(CitationViolation {
                kind: CitationViolationKind::SchemaViolation,
                path: rel_path.clone(),
                location: format!("mutation[{idx}]"),
                message: "mutation entry has no non-empty id".to_owned(),
            });
            format!("#{idx}")
        };
        let loc = format!("mutation[{idx}] ({id})");

        // Explicit `cites` and `ruling` fields if present.
        for field in ["cites", "ruling"] {
            if let Some(val) = tbl.get(field) {
                for cite in string_or_string_list(val) {
                    if let Some(resolved) = catalogue.resolve_citation(cite, true, true, false) {
                        report.index.record(CitationSite {
                            kind: CitationSiteKind::Mutation,
                            path: rel_path.clone(),
                            location: format!("{loc}.{field}"),
                            ruling_id: resolved.entry_id,
                            cited_token: cite.to_owned(),
                        });
                    } else {
                        report.violations.push(CitationViolation {
                            kind: CitationViolationKind::DanglingCitation,
                            path: rel_path.clone(),
                            location: format!("{loc}.{field}"),
                            message: format!("unresolved mutation citation {cite}"),
                        });
                    }
                }
            }
        }

        // Prefixed citation tokens inside `misunderstanding`.
        if let Some(prose) = tbl.get("misunderstanding").and_then(Value::as_str) {
            let prose_lines: Vec<&str> = prose.lines().collect();
            for (li, line) in prose_lines.iter().enumerate() {
                for token in
                    extract_prefixed_tokens_from_line(line, prose_lines.get(li + 1).copied(), prefix)
                {
                    if let Some(resolved) = catalogue.resolve_citation(&token, false, true, true) {
                        report.index.record(CitationSite {
                            kind: CitationSiteKind::Mutation,
                            path: rel_path.clone(),
                            location: loc.clone(),
                            ruling_id: resolved.entry_id,
                            cited_token: token,
                        });
                    } else {
                        report.violations.push(CitationViolation {
                            kind: CitationViolationKind::DanglingCitation,
                            path: rel_path.clone(),
                            location: format!("{loc}.misunderstanding"),
                            message: format!("unresolved citation {token}"),
                        });
                    }
                }
            }
        }

        // `expect = "survive"` requires a non-empty rationale.
        if tbl.get("expect").and_then(Value::as_str) == Some("survive") {
            let has_rationale = table_nonempty_str(tbl, "misunderstanding").is_some()
                || table_nonempty_str(tbl, "note").is_some()
                || table_nonempty_str(tbl, "reason").is_some();
            if !has_rationale {
                report.violations.push(CitationViolation {
                    kind: CitationViolationKind::MissingSurviveRationale,
                    path: rel_path.clone(),
                    location: loc,
                    message: "mutation with expect = \"survive\" must carry a non-empty misunderstanding, note, or reason".to_owned(),
                });
            }
        }
    }
    Ok(ids)
}

#[expect(
    clippy::too_many_lines,
    reason = "verifies declared premises, mutation bijection, exemptions, and total coverage"
)]
fn check_premises_file(
    path: &Path,
    root: Option<&Path>,
    mutation_ids: Option<&BTreeSet<String>>,
    report: &mut CitationCheckReport,
) -> Result<(), RulingIndexError> {
    let doc = read_toml_table(path)?;
    let rel_path = display_rel_path(path, root);
    let push = |report: &mut CitationCheckReport, loc: &str, msg: String| {
        report.violations.push(CitationViolation {
            kind: CitationViolationKind::PremiseInvariant,
            path: rel_path.clone(),
            location: loc.to_owned(),
            message: msg,
        });
    };

    for key in doc.keys() {
        if !matches!(key.as_str(), "premises" | "exempt" | "mutations") {
            push(
                report,
                key,
                format!("unknown key {key}: allowed top-level keys are premises, exempt, mutations"),
            );
        }
    }

    // (i) declared premises
    let mut premises = BTreeSet::new();
    match doc.get("premises").and_then(Value::as_array) {
        Some(arr) if !arr.is_empty() => {
            for (idx, item) in arr.iter().enumerate() {
                match item.as_str() {
                    Some(p) if !p.is_empty() => {
                        if !premises.insert(p.to_owned()) {
                            push(report, "premises", format!("premise {p} listed twice"));
                        }
                    }
                    _ => push(
                        report,
                        &format!("premises[{idx}]"),
                        "premise must be a non-empty string".to_owned(),
                    ),
                }
            }
        }
        _ => push(report, "premises", "premises must be a non-empty list".to_owned()),
    }
    report.stats.premise_count = premises.len();

    // (ii) [mutations] bijection and premise subset
    let mut broken = BTreeSet::new();
    let empty_table = toml::Table::new();
    let entries_opt = match doc.get("mutations") {
        None => Some(&empty_table),
        Some(Value::Table(t)) => Some(t),
        Some(_) => {
            push(report, "mutations", "mutations must be a table".to_owned());
            None
        }
    };
    if let Some(entries) = entries_opt {
        for (mut_id, val) in entries {
            if let Some(listed) = mutation_ids
                && !listed.contains(mut_id)
            {
                push(
                    report,
                    &format!("mutations.{mut_id}"),
                    format!("no mutation of MUTATIONS.toml has id {mut_id}"),
                );
            }
            match val.as_array() {
                Some(arr) if !arr.is_empty() => {
                    let mut seen = BTreeSet::new();
                    for (idx, item) in arr.iter().enumerate() {
                        match item.as_str() {
                            Some(p) if !p.is_empty() => {
                                if !seen.insert(p) {
                                    push(
                                        report,
                                        &format!("mutations.{mut_id}"),
                                        format!("premise {p} named twice"),
                                    );
                                } else if !premises.contains(p) {
                                    push(
                                        report,
                                        &format!("mutations.{mut_id}"),
                                        format!("premise {p} is not in declared premises"),
                                    );
                                } else {
                                    broken.insert(p.to_owned());
                                }
                            }
                            _ => push(
                                report,
                                &format!("mutations.{mut_id}[{idx}]"),
                                "premise name must be a non-empty string".to_owned(),
                            ),
                        }
                    }
                }
                _ => push(
                    report,
                    &format!("mutations.{mut_id}"),
                    "must be a non-empty list of premises".to_owned(),
                ),
            }
        }
        if let Some(listed) = mutation_ids {
            for id in listed {
                if !entries.contains_key(id) {
                    push(
                        report,
                        &format!("mutations.{id}"),
                        format!("mutation {id} has no entry in PREMISES.toml [mutations]"),
                    );
                }
            }
        }
    }

    // (iii) [exempt] and coverage of every premise
    let mut exempted = BTreeSet::new();
    match doc.get("exempt") {
        None => {}
        Some(Value::Table(exempt_tbl)) => {
            for (name, reason_val) in exempt_tbl {
                if !premises.contains(name) {
                    push(
                        report,
                        &format!("exempt.{name}"),
                        format!("{name} is not a declared premise"),
                    );
                } else if reason_val.as_str().is_none_or(|s| s.trim().is_empty()) {
                    push(
                        report,
                        &format!("exempt.{name}"),
                        "exempt premise must have a non-blank reason".to_owned(),
                    );
                } else if broken.contains(name) {
                    push(
                        report,
                        &format!("exempt.{name}"),
                        format!("premise {name} is exempted, but a mutation breaks it"),
                    );
                }
                exempted.insert(name.clone());
            }
        }
        Some(_) => push(report, "exempt", "exempt must be a table".to_owned()),
    }

    for p in &premises {
        if !broken.contains(p) && !exempted.contains(p) {
            push(
                report,
                &format!("premises.{p}"),
                format!("premise {p} is neither broken by any mutation nor exempted"),
            );
        }
    }
    Ok(())
}

/// Record of one stale stamp whose recorded narrow hash differs from the current catalogue.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct StaleStamp {
    /// Canonical full ruling entry ID.
    pub entry: String,
    /// Narrow SHA-256 hash recorded in `STAMPS.toml`.
    pub stamped_narrow_sha256: String,
    /// Current narrow SHA-256 hash in the catalogue.
    pub current_narrow_sha256: String,
    /// Stamp kind (`"rust"`, `"label"`, or `"mutation"`).
    pub kind: String,
    /// Dependent identifier (path, rule label, or mutation id).
    pub dependent: String,
    /// Optional item substring for source-code stamps.
    pub item: Option<String>,
    /// Description of what the dependent encodes.
    pub encodes: String,
}

/// Result of verifying a `STAMPS.toml` file against a [`RulingCatalogue`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct StampVerificationReport {
    /// Total number of well-formed stamp rows checked.
    pub stamp_count: usize,
    /// Number of distinct ruling entries covered by stamps.
    pub distinct_entries: usize,
    /// Stamps whose recorded narrow SHA-256 no longer matches the catalogue.
    pub stale_stamps: Vec<StaleStamp>,
    /// Open review findings recorded on stamps (informational, non-failing).
    pub open_findings: Vec<String>,
    /// Structural or reference violations in `STAMPS.toml`.
    pub violations: Vec<CitationViolation>,
}

/// Verifies a `STAMPS.toml` file against current catalogue narrow SHA-256 digests and optional
/// mutation IDs, compiled rule labels, and repository source files.
///
/// # Errors
/// Returns [`RulingIndexError`] if `stamps_path` cannot be read or parsed as TOML.
pub fn verify_stamps_against_catalogue(
    stamps_path: &Path,
    catalogue: &RulingCatalogue,
    options: &RulingIndexOptions,
    mutation_ids: Option<&BTreeSet<String>>,
    compiled_labels: Option<&BTreeSet<String>>,
) -> Result<StampVerificationReport, RulingIndexError> {
    let mut temp = CitationCheckReport::default();
    let out = verify_stamps_impl(
        catalogue,
        stamps_path,
        None,
        options,
        mutation_ids,
        compiled_labels,
        &mut temp,
    )?;
    Ok(out)
}

fn check_stamps_into_report(
    catalogue: &RulingCatalogue,
    stamps_path: &Path,
    root: Option<&Path>,
    options: &RulingIndexOptions,
    mutation_ids: Option<&BTreeSet<String>>,
    compiled_labels: Option<&BTreeSet<String>>,
    report: &mut CitationCheckReport,
) -> Result<(), RulingIndexError> {
    let stamp_report = verify_stamps_impl(
        catalogue,
        stamps_path,
        root,
        options,
        mutation_ids,
        compiled_labels,
        report,
    )?;
    report.violations.extend(stamp_report.violations);
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "verifies all stamp row invariants, cross-references, and narrow-hash freshness together"
)]
fn verify_stamps_impl(
    catalogue: &RulingCatalogue,
    stamps_path: &Path,
    root: Option<&Path>,
    options: &RulingIndexOptions,
    mutation_ids: Option<&BTreeSet<String>>,
    compiled_labels: Option<&BTreeSet<String>>,
    report: &mut CitationCheckReport,
) -> Result<StampVerificationReport, RulingIndexError> {
    let doc = read_toml_table(stamps_path)?;
    let rel_path = display_rel_path(stamps_path, root);
    let mut out = StampVerificationReport::default();

    for key in doc.keys() {
        if key != "stamp" {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: key.clone(),
                message: format!("unknown top-level key {key}: file holds [[stamp]] rows only"),
            });
        }
    }
    let Some(Value::Array(rows)) = doc.get("stamp") else {
        out.violations.push(CitationViolation {
            kind: CitationViolationKind::StampViolation,
            path: rel_path,
            location: "stamp".to_owned(),
            message: "stamp is not a non-empty array of tables".to_owned(),
        });
        return Ok(out);
    };
    if rows.is_empty() {
        out.violations.push(CitationViolation {
            kind: CitationViolationKind::StampViolation,
            path: rel_path,
            location: "stamp".to_owned(),
            message: "stamp is empty".to_owned(),
        });
        return Ok(out);
    }

    let mut seen_keys = BTreeSet::new();
    let mut distinct_entries = BTreeSet::new();

    for (idx, item) in rows.iter().enumerate() {
        report.stats.stamp_rows += 1;
        let loc = format!("stamp[{}]", idx + 1);
        let Some(tbl) = item.as_table() else {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc,
                message: "not a table".to_owned(),
            });
            continue;
        };
        let mut ok = true;
        for k in extra_keys(tbl, STAMP_KEYS) {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: format!("unknown key {k}"),
            });
            ok = false;
        }
        let entry = table_nonempty_str(tbl, "entry");
        let narrow = table_nonempty_str(tbl, "narrow");
        let kind = table_nonempty_str(tbl, "kind");
        let dependent = table_nonempty_str(tbl, "dependent");
        let item_str = table_nonempty_str(tbl, "item");
        let encodes = table_nonempty_str(tbl, "encodes");
        let open_str = table_nonempty_str(tbl, "open");

        if let Some(ent) = entry {
            if let Some(resolved) = catalogue.resolve_citation(ent, false, false, false) {
                report.index.record(CitationSite {
                    kind: CitationSiteKind::Stamp,
                    path: rel_path.clone(),
                    location: dependent.map_or_else(
                        || loc.clone(),
                        |dep| format!("{loc} ({dep})"),
                    ),
                    ruling_id: resolved.entry_id.clone(),
                    cited_token: ent.to_owned(),
                });
                distinct_entries.insert(resolved.entry_id);
            } else {
                out.violations.push(CitationViolation {
                    kind: CitationViolationKind::DanglingCitation,
                    path: rel_path.clone(),
                    location: loc.clone(),
                    message: format!("entry {ent} does not exist in catalogue"),
                });
                ok = false;
            }
        } else {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "missing non-empty entry".to_owned(),
            });
            ok = false;
        }

        if narrow.is_none_or(|h| !is_hex_64_lower(h)) {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "narrow must be a 64-character lowercase hex digest".to_owned(),
            });
            ok = false;
        }
        if kind.is_none_or(|k| !matches!(k, "rust" | "label" | "mutation")) {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "kind must be rust, label, or mutation".to_owned(),
            });
            ok = false;
        }
        if dependent.is_none() {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "dependent must be a non-empty string".to_owned(),
            });
            ok = false;
        }
        if encodes.is_none() {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "encodes must be a non-empty string".to_owned(),
            });
            ok = false;
        }
        if tbl.contains_key("open") && open_str.is_none() {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "open must be a non-empty string when present".to_owned(),
            });
            ok = false;
        }
        if kind == Some("rust") {
            if item_str.is_none() {
                out.violations.push(CitationViolation {
                    kind: CitationViolationKind::StampViolation,
                    path: rel_path.clone(),
                    location: loc.clone(),
                    message: "rust stamp requires non-empty item".to_owned(),
                });
                ok = false;
            } else if let (Some(repo_root), Some(dep), Some(needle)) =
                (&options.repo_root, dependent, item_str)
            {
                let dep_path = Path::new(dep);
                let full_file = repo_root.join(dep_path);
                if dep_path.is_absolute() || !full_file.is_file() {
                    out.violations.push(CitationViolation {
                        kind: CitationViolationKind::StampViolation,
                        path: rel_path.clone(),
                        location: loc.clone(),
                        message: format!("{dep}: no such file under repo root"),
                    });
                    ok = false;
                } else {
                    let missing = match fs::read_to_string(&full_file) {
                        Ok(src) if src.contains(needle) => None,
                        Ok(_) => Some(format!("{dep}: does not contain {needle:?}")),
                        Err(err) => Some(format!("{dep}: cannot be read as UTF-8 text: {err}")),
                    };
                    if let Some(message) = missing {
                        out.violations.push(CitationViolation {
                            kind: CitationViolationKind::StampViolation,
                            path: rel_path.clone(),
                            location: loc.clone(),
                            message,
                        });
                        ok = false;
                    }
                }
            }
        } else if tbl.contains_key("item") {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "item belongs to rust stamps only".to_owned(),
            });
            ok = false;
        }
        if kind == Some("mutation")
            && let Some(dep) = dependent
            && let Some(mut_ids) = mutation_ids
            && !mut_ids.contains(dep)
        {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: format!("mutation {dep} does not exist in MUTATIONS.toml"),
            });
            ok = false;
        }
        if kind == Some("label")
            && let Some(dep) = dependent
            && let Some(known_labels) = compiled_labels
            && !known_labels.contains(dep)
        {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::UnknownRuleLabel,
                path: rel_path.clone(),
                location: loc.clone(),
                message: format!("no sentence in the compiled definition carries label {dep}"),
            });
            ok = false;
        }

        let dup_key = (
            entry.unwrap_or("").to_owned(),
            kind.unwrap_or("").to_owned(),
            dependent.unwrap_or("").to_owned(),
            item_str.map(str::to_owned),
        );
        if !seen_keys.insert(dup_key) {
            out.violations.push(CitationViolation {
                kind: CitationViolationKind::StampViolation,
                path: rel_path.clone(),
                location: loc.clone(),
                message: "duplicate stamp row for same entry and dependent".to_owned(),
            });
            ok = false;
        }

        if ok
            && let (Some(ent), Some(stamped), Some(k), Some(dep), Some(enc)) =
                (entry, narrow, kind, dependent, encodes)
        {
            out.stamp_count += 1;
            if let Some(finding) = open_str {
                out.open_findings
                    .push(format!("{ent} at {k} {dep}: {finding}"));
            }
            if let Some(current_narrow) = catalogue
                .entries
                .get(ent)
                .and_then(|e| e.digest.as_ref())
                .map(|d| d.narrow_sha256.as_str())
                && current_narrow != stamped
            {
                out.stale_stamps.push(StaleStamp {
                    entry: ent.to_owned(),
                    stamped_narrow_sha256: stamped.to_owned(),
                    current_narrow_sha256: current_narrow.to_owned(),
                    kind: k.to_owned(),
                    dependent: dep.to_owned(),
                    item: item_str.map(str::to_owned),
                    encodes: enc.to_owned(),
                });
            }
        }
    }

    out.distinct_entries = distinct_entries.len();
    out.stale_stamps.sort();
    Ok(out)
}

// =============================================================================
// Part D — Stale Evidence Detector
// =============================================================================

/// Stored digests for a single ruling entry in a [`RulingDigestSnapshot`].
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RulingSnapshotEntry {
    /// Full canonical SHA-256 digest.
    pub full_sha256: String,
    /// Narrow meaning-bearing SHA-256 digest.
    pub narrow_sha256: String,
    /// Narrow meaning-bearing BLAKE3 digest.
    pub narrow_blake3: String,
    /// Direct `rests_on` ruling IDs, the edges [`detect_stale_evidence`] follows transitively.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rests_on: Vec<String>,
}

/// Serializable snapshot mapping every ruling ID in a catalogue to its full and narrow digests.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulingDigestSnapshot {
    /// Map from canonical full ruling ID to its stored digests.
    pub rulings: BTreeMap<String, RulingSnapshotEntry>,
}

impl RulingDigestSnapshot {
    /// Captures a snapshot of all ruling digests from a loaded [`RulingCatalogue`].
    #[must_use]
    pub fn from_catalogue(catalogue: &RulingCatalogue) -> Self {
        let mut rulings = BTreeMap::new();
        for (full_id, entry) in &catalogue.entries {
            if let Some(ref digest) = entry.digest {
                rulings.insert(
                    full_id.clone(),
                    RulingSnapshotEntry {
                        full_sha256: digest.full_sha256.clone(),
                        narrow_sha256: digest.narrow_sha256.clone(),
                        narrow_blake3: digest.narrow_blake3.clone(),
                        rests_on: entry.rests_on.clone(),
                    },
                );
            }
        }
        Self { rulings }
    }

    /// Serializes this snapshot to pretty-printed JSON.
    ///
    /// # Errors
    /// Returns [`serde_json::Error`] if serialization fails.
    pub fn to_json_pretty(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string_pretty(self)
    }

    /// Deserializes a snapshot from a JSON string.
    ///
    /// # Errors
    /// Returns [`serde_json::Error`] if deserialization fails.
    pub fn from_json_str(json: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(json)
    }

    /// Computes a deterministic BLAKE3 [`ContentDigest`] over the canonical JSON encoding of this
    /// snapshot for storage in a content-addressed store.
    #[must_use]
    pub fn content_digest(&self) -> ContentDigest {
        let bytes = serde_json::to_vec(self).unwrap_or_default();
        kayo_kore::digest_bytes(&bytes)
    }
}

/// Reason a ruling's citing evidence requires review.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RulingChangeKind {
    /// The ruling's narrow (meaning-bearing) digest changed.
    MeaningChanged,
    /// The ruling was removed from the catalogue.
    Removed,
}

/// Summary of one ruling whose meaning changed or that was removed between two snapshots.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ChangedRuling {
    /// Canonical full ruling ID.
    pub ruling_id: String,
    /// Kind of change detected.
    pub change: RulingChangeKind,
    /// Previous narrow SHA-256 digest.
    pub previous_narrow_sha256: String,
    /// Current narrow SHA-256 digest (`None` when removed).
    pub current_narrow_sha256: Option<String>,
    /// Previous narrow BLAKE3 digest.
    pub previous_narrow_blake3: String,
    /// Current narrow BLAKE3 digest (`None` when removed).
    pub current_narrow_blake3: Option<String>,
}

/// A ruling whose own digest is unchanged but that rests, through a `rests_on` chain, on a
/// changed or removed ruling.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DependentRuling {
    /// Canonical full ruling ID of the dependent.
    pub ruling_id: String,
    /// The changed or removed ruling the chain reaches first (breadth-first, then ID order).
    pub rests_on_changed: String,
}

/// Exact report of rulings whose meaning changed or were removed and every citing artefact
/// requiring review.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaleEvidenceReport {
    /// Rulings whose narrow digest changed or that were removed, sorted by `ruling_id`.
    pub changed_rulings: Vec<ChangedRuling>,
    /// Rulings that rest transitively on a changed ruling, sorted by `ruling_id`.
    #[serde(default)]
    pub dependent_rulings: Vec<DependentRuling>,
    /// Exact sorted, deduplicated list of citing artefacts that need review: the sites of every
    /// changed ruling and of every dependent ruling.
    pub stale_sites: Vec<CitationSite>,
}

impl StaleEvidenceReport {
    /// Returns `true` when zero citing artefacts are stale and zero rulings changed meaning,
    /// directly or through `rests_on`.
    #[must_use]
    pub fn is_clean(&self) -> bool {
        self.changed_rulings.is_empty()
            && self.dependent_rulings.is_empty()
            && self.stale_sites.is_empty()
    }
}

/// Rulings reached by following `rests_on` edges backwards from `changed`, with the changed
/// ruling each was first reached from. The edges are the union of both snapshots, so a removed
/// ruling's dependents are found through the previous snapshot.
fn dependents_of_changed(
    previous: &RulingDigestSnapshot,
    current: &RulingDigestSnapshot,
    changed: &BTreeSet<&str>,
) -> Vec<DependentRuling> {
    let mut rested_on_by: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for snapshot in [previous, current] {
        for (id, entry) in &snapshot.rulings {
            for base in &entry.rests_on {
                rested_on_by
                    .entry(base.as_str())
                    .or_default()
                    .insert(id.as_str());
            }
        }
    }
    let mut origin: BTreeMap<&str, &str> = BTreeMap::new();
    let mut queue: std::collections::VecDeque<(&str, &str)> =
        changed.iter().map(|&id| (id, id)).collect();
    while let Some((id, root)) = queue.pop_front() {
        let Some(dependents) = rested_on_by.get(id) else {
            continue;
        };
        for &dependent in dependents {
            if changed.contains(dependent) || origin.contains_key(dependent) {
                continue;
            }
            origin.insert(dependent, root);
            queue.push_back((dependent, root));
        }
    }
    origin
        .into_iter()
        .map(|(ruling_id, root)| DependentRuling {
            ruling_id: ruling_id.to_owned(),
            rests_on_changed: root.to_owned(),
        })
        .collect()
}

/// Compares `previous` and `current` [`RulingDigestSnapshot`]s against a [`CitationIndex`]
/// without git trailers, returning every changed or removed ruling, every ruling that rests on
/// one through a `rests_on` chain, and the exact sorted list of citing artefacts requiring review.
#[must_use]
pub fn detect_stale_evidence(
    previous: &RulingDigestSnapshot,
    current: &RulingDigestSnapshot,
    index: &CitationIndex,
) -> StaleEvidenceReport {
    let mut changed_rulings = Vec::new();
    let mut stale_sites = Vec::new();

    for (ruling_id, prev_entry) in &previous.rulings {
        let change = match current.rulings.get(ruling_id) {
            None => Some(ChangedRuling {
                ruling_id: ruling_id.clone(),
                change: RulingChangeKind::Removed,
                previous_narrow_sha256: prev_entry.narrow_sha256.clone(),
                current_narrow_sha256: None,
                previous_narrow_blake3: prev_entry.narrow_blake3.clone(),
                current_narrow_blake3: None,
            }),
            Some(curr_entry) if curr_entry.narrow_sha256 != prev_entry.narrow_sha256 => {
                Some(ChangedRuling {
                    ruling_id: ruling_id.clone(),
                    change: RulingChangeKind::MeaningChanged,
                    previous_narrow_sha256: prev_entry.narrow_sha256.clone(),
                    current_narrow_sha256: Some(curr_entry.narrow_sha256.clone()),
                    previous_narrow_blake3: prev_entry.narrow_blake3.clone(),
                    current_narrow_blake3: Some(curr_entry.narrow_blake3.clone()),
                })
            }
            Some(_) => None,
        };
        if let Some(changed) = change {
            stale_sites.extend(index.sites_for(ruling_id).iter().cloned());
            changed_rulings.push(changed);
        }
    }

    let changed_ids: BTreeSet<&str> = changed_rulings
        .iter()
        .map(|c: &ChangedRuling| c.ruling_id.as_str())
        .collect();
    let dependent_rulings = dependents_of_changed(previous, current, &changed_ids);
    for dependent in &dependent_rulings {
        stale_sites.extend(index.sites_for(&dependent.ruling_id).iter().cloned());
    }

    changed_rulings.sort();
    stale_sites.sort();
    stale_sites.dedup();
    StaleEvidenceReport {
        changed_rulings,
        dependent_rulings,
        stale_sites,
    }
}

// =============================================================================
// Internal Helpers
// =============================================================================

fn parse_status(s: &str) -> Option<RulingStatus> {
    match s {
        "settled" => Some(RulingStatus::Settled),
        "unsettled" => Some(RulingStatus::Unsettled),
        _ => None,
    }
}

fn form_required_fields(form: &str) -> Option<(&'static str, &'static [&'static str])> {
    match form {
        "means" => Some(("means", &[])),
        "same-text" => Some(("same-text", &["other"])),
        "differs-in" => Some(("differs-in", &["other", "sentences"])),
        "no-sentence" => Some(("no-sentence", &[])),
        "rejected" => Some(("rejected", &[])),
        "no-model" => Some(("no-model", &[])),
        "hook-value" => Some(("hook-value", &["hook", "points"])),
        "invalid" => Some(("invalid", &[])),
        _ => None,
    }
}

fn valid_entry_id_form(kind: EntryKind, id: &str) -> bool {
    let Some(rest) = id.strip_prefix(kind.id_prefix_char()) else {
        return false;
    };
    let Some((digits, slug)) = rest.split_once('-') else {
        return false;
    };
    digits.len() >= 2
        && digits.bytes().all(|b| b.is_ascii_digit())
        && !slug.is_empty()
        && slug
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
}

fn is_numeric_short_id(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    let rest = chars.as_str();
    first.is_ascii_lowercase() && !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
}

fn is_descriptive_name(s: &str, prefix_word: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    let bytes = s.as_bytes();
    if !bytes[0].is_ascii_lowercase() {
        return false;
    }
    for word in s.split('-') {
        if word.is_empty()
            || !word
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        {
            return false;
        }
        if !prefix_word.is_empty() && word == prefix_word {
            return false;
        }
        if let Some(digits) = word.strip_prefix('t').or_else(|| word.strip_prefix('c'))
            && !digits.is_empty()
            && digits.bytes().all(|b| b.is_ascii_digit())
        {
            return false;
        }
    }
    true
}

fn is_hex_64_lower(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn table_nonempty_str<'a>(table: &'a toml::Table, key: &str) -> Option<&'a str> {
    table
        .get(key)
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
}

fn string_list(value: Option<&Value>) -> Option<Vec<String>> {
    let arr = value?.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(item.as_str()?.to_owned());
    }
    Some(out)
}

fn string_or_string_list(value: &Value) -> Vec<&str> {
    match value {
        Value::String(s) => vec![s.as_str()],
        Value::Array(arr) => arr.iter().filter_map(Value::as_str).collect(),
        _ => Vec::new(),
    }
}

fn is_array_of_tables(value: Option<&Value>) -> bool {
    value
        .and_then(Value::as_array)
        .is_some_and(|arr| arr.iter().all(Value::is_table))
}

fn tables_of(value: Option<&Value>) -> Vec<&toml::Table> {
    value
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_table).collect())
        .unwrap_or_default()
}

fn readings_of(entry: &toml::Table) -> Vec<&toml::Table> {
    tables_of(entry.get("reading"))
}

fn defaults_of(entry: &toml::Table) -> Vec<&toml::Table> {
    match entry.get("default") {
        Some(Value::Table(tbl)) => vec![tbl],
        Some(Value::Array(arr)) => arr.iter().filter_map(Value::as_table).collect(),
        _ => Vec::new(),
    }
}

fn has_several_points(entry: &toml::Table) -> bool {
    entry.get("default").is_some_and(Value::is_array)
        || readings_of(entry)
            .into_iter()
            .any(|r| r.contains_key("points"))
}

fn readings_of_point(entry: &toml::Table, point: &str) -> Vec<String> {
    readings_of(entry)
        .into_iter()
        .filter(|r| {
            string_list(r.get("points")).is_some_and(|pts| pts.iter().any(|p| p == point))
        })
        .filter_map(|r| table_nonempty_str(r, "name").map(str::to_owned))
        .collect()
}

fn is_alias(reading: &toml::Table) -> bool {
    reading.contains_key("same_as")
}

fn is_alias_nomodel_end(reading: &toml::Table) -> bool {
    reading
        .get("kore")
        .and_then(Value::as_table)
        .filter(|k| k.len() == 1)
        .and_then(|k| k.get("end"))
        .and_then(Value::as_table)
        .is_some_and(|e| e.len() == 1 && e.contains_key("nomodel"))
}

fn is_hand_written_kore(entry: &toml::Table) -> bool {
    if entry.get("kind").and_then(Value::as_str) != Some("text") {
        return false;
    }
    let Some(text) = entry.get("text").and_then(Value::as_table) else {
        return false;
    };
    if text.get("kompile").and_then(Value::as_str) != Some("not-run") {
        return false;
    }
    string_list(text.get("files")).is_some_and(|files| {
        files.len() == 1
            && Path::new(&files[0])
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
    })
}

fn refuses_itself(ruling: &toml::Table) -> bool {
    let form = ruling.get("form").and_then(Value::as_str);
    form == Some("invalid")
        || (form == Some("means") && ruling.get("refuses").and_then(Value::as_bool) == Some(true))
}

fn open_ids_of(kore: Option<&Value>) -> BTreeSet<String> {
    let Some(end) = kore
        .and_then(Value::as_table)
        .and_then(|k| k.get("end"))
        .and_then(Value::as_table)
    else {
        return BTreeSet::new();
    };
    if end.len() != 1 || !end.contains_key("open") {
        return BTreeSet::new();
    }
    match end.get("open") {
        Some(Value::String(s)) if !s.trim().is_empty() => [s.clone()].into_iter().collect(),
        Some(v) => string_list(Some(v)).unwrap_or_default().into_iter().collect(),
        None => BTreeSet::new(),
    }
}

fn kore_open_ids(kore: Option<&Value>) -> BTreeSet<String> {
    kore.and_then(Value::as_table)
        .and_then(|k| string_list(k.get("open")))
        .unwrap_or_default()
        .into_iter()
        .collect()
}

fn reading_ids_of(prefix: &str, bare_id: &str, entry: &toml::Table) -> Vec<(String, String)> {
    let several = has_several_points(entry);
    let mut out = Vec::new();
    for r in readings_of(entry) {
        let Some(name) = table_nonempty_str(r, "name") else {
            continue;
        };
        if !several {
            out.push((format!("{prefix}{bare_id}#{name}"), name.to_owned()));
        } else if let Some(pts) = string_list(r.get("points")) {
            for pt in pts {
                out.push((format!("{prefix}{bare_id}/{pt}#{name}"), name.to_owned()));
            }
        }
    }
    out
}

fn parse_reading_id<'a>(
    prefix: &str,
    raw: &'a str,
) -> Option<(&'a str, Option<&'a str>, &'a str)> {
    let rest = raw.strip_prefix(prefix)?;
    let (lhs, reading) = rest.split_once('#')?;
    if lhs.is_empty()
        || reading.is_empty()
        || reading.contains(['/', '#', ' ', '\t', '\n', '\r'])
        || lhs.contains([' ', '\t', '\n', '\r'])
    {
        return None;
    }
    if let Some((bare, pt)) = lhs.split_once('/') {
        if bare.is_empty() || pt.is_empty() || pt.contains('/') {
            return None;
        }
        Some((bare, Some(pt), reading))
    } else {
        Some((lhs, None, reading))
    }
}

fn resolve_alias_target<'a>(
    ctx: &'a ValidationContext<'_>,
    target: &str,
    current_raw: &RawEntry,
    current_entry: &'a toml::Table,
) -> Option<(&'a toml::Table, &'a toml::Table)> {
    let (bare, _, _) = parse_reading_id(ctx.prefix, target)?;
    let entry_tbl = if bare == current_raw.id {
        current_entry
    } else {
        ctx.entry_table(bare)?
    };
    for (hyp, name) in reading_ids_of(ctx.prefix, bare, entry_tbl) {
        if hyp == target
            && let Some(r) = readings_of(entry_tbl)
                .into_iter()
                .find(|x| table_nonempty_str(x, "name") == Some(name.as_str()))
        {
            return Some((entry_tbl, r));
        }
    }
    None
}

fn restated_reading(entry: &toml::Table) -> Option<String> {
    let rtbl = entry
        .get("ruling")
        .and_then(Value::as_table)
        .and_then(|r| r.get("kore"))
        .and_then(Value::as_table)
        .and_then(|k| k.get("default_end"))
        .and_then(Value::as_table)
        .and_then(|de| de.get("readings"))
        .and_then(Value::as_table)?;
    if rtbl.len() != 1 {
        return None;
    }
    let (param, reading_val) = rtbl.iter().next()?;
    let reading = reading_val.as_str().filter(|s| !s.trim().is_empty())?;
    let def = defaults_of(entry)
        .into_iter()
        .find(|d| table_nonempty_str(d, "parameter") == Some(param.as_str()))?;
    if !def.contains_key("reading") && table_nonempty_str(def, "policy") == Some(reading) {
        return None;
    }
    Some(reading.to_owned())
}

fn extra_keys(table: &toml::Table, allowed: &[&str]) -> Vec<String> {
    let mut out: Vec<String> = table
        .keys()
        .filter(|k| !allowed.contains(&k.as_str()))
        .cloned()
        .collect();
    out.sort();
    out
}

fn all_distinct(items: &[String]) -> bool {
    let mut set = BTreeSet::new();
    items.iter().all(|s| set.insert(s.as_str()))
}

fn same_string_set(a: &[String], b: &[String]) -> bool {
    let sa: BTreeSet<&str> = a.iter().map(String::as_str).collect();
    let sb: BTreeSet<&str> = b.iter().map(String::as_str).collect();
    sa == sb
}

fn prose_mentions_id(prose: &str, id: &str) -> bool {
    let mut start = 0;
    while let Some(pos) = prose[start..].find(id) {
        let end = start + pos + id.len();
        let next = prose[end..].bytes().next();
        let continues_id = next.is_some_and(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-');
        if !continues_id {
            return true;
        }
        start = start + pos + 1;
    }
    false
}

fn find_external_quote_indices(prose: &str) -> Vec<usize> {
    const NEEDLE: &str = "external_quote[";
    let mut out = Vec::new();
    let mut offset = 0;
    while let Some(pos) = prose[offset..].find(NEEDLE) {
        let digits_start = offset + pos + NEEDLE.len();
        let rest = &prose[digits_start..];
        let digit_len = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digit_len > 0
            && rest.as_bytes().get(digit_len) == Some(&b']')
            && let Ok(idx) = rest[..digit_len].parse::<usize>()
        {
            out.push(idx);
        }
        offset = digits_start;
    }
    out
}

/// Extracts all `<prefix><slug>[/<point>][#<reading>]` tokens from a single line, rejoining
/// line-wrapped hyphenated citations in consecutive `//` comments (e.g. `// ... spec:rule-\n// slug`).
fn extract_prefixed_tokens_from_line(
    line: &str,
    next_line: Option<&str>,
    prefix: &str,
) -> Vec<String> {
    if prefix.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let bytes = line.as_bytes();
    let mut search = 0;
    while let Some(rel) = line[search..].find(prefix) {
        let start = search + rel;
        // Require a non-identifier character before the prefix so embedded strings do not match.
        if start > 0 && is_ident_byte(bytes[start - 1]) {
            search = start + prefix.len();
            continue;
        }
        let body_start = start + prefix.len();
        let Some(&first) = bytes.get(body_start) else {
            break;
        };
        // Skip template placeholders like `kk:..` or `kk:<id>` that do not start with an alphanumeric.
        if !first.is_ascii_alphanumeric() {
            search = body_start;
            continue;
        }
        let mut end = body_start;
        while end < bytes.len() && is_citation_body_byte(bytes[end]) {
            end += 1;
        }
        let mut token = line[start..end].to_owned();
        // Handle line-wrapped hyphenated citations inside consecutive `//` comment lines.
        if end == bytes.len()
            && token.ends_with('-')
            && let Some(next) = next_line
        {
            let trimmed = next.trim_start();
            let continuation = trimmed
                .strip_prefix("//")
                .map_or(trimmed, |rest| rest.trim_start());
            let cont_len = continuation
                .bytes()
                .take_while(|b| is_citation_body_byte(*b))
                .count();
            if cont_len > 0 {
                token.push_str(&continuation[..cont_len]);
            }
        }
        out.push(token);
        search = end;
    }
    out
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

const fn is_citation_body_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'/' | b'#')
}

fn list_child_dirs(dir: &Path) -> Result<Vec<String>, RulingIndexError> {
    let mut out = Vec::new();
    let entries = fs::read_dir(dir).map_err(|source| RulingIndexError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    for entry in entries {
        let entry = entry.map_err(|source| RulingIndexError::Io {
            path: dir.to_path_buf(),
            source,
        })?;
        let path = entry.path();
        if path.is_dir()
            && let Some(name) = entry.file_name().to_str()
        {
            out.push(name.to_owned());
        }
    }
    out.sort();
    Ok(out)
}

fn collect_matching_files(
    dir: &Path,
    predicate: impl Fn(&str) -> bool,
) -> Result<Vec<PathBuf>, RulingIndexError> {
    let mut out = Vec::new();
    if !dir.is_dir() {
        return Ok(out);
    }
    let entries = fs::read_dir(dir).map_err(|source| RulingIndexError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    for entry in entries {
        let entry = entry.map_err(|source| RulingIndexError::Io {
            path: dir.to_path_buf(),
            source,
        })?;
        let path = entry.path();
        if path.is_file()
            && let Some(name) = entry.file_name().to_str()
            && predicate(name)
        {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn first_existing(candidates: &[PathBuf]) -> Option<PathBuf> {
    candidates.iter().find(|p| p.is_file()).cloned()
}

fn read_text(path: &Path) -> Result<String, RulingIndexError> {
    fs::read_to_string(path).map_err(|source| RulingIndexError::Io {
        path: path.to_path_buf(),
        source,
    })
}

fn read_toml_table(path: &Path) -> Result<toml::Table, RulingIndexError> {
    let text = read_text(path)?;
    toml::from_str(&text).map_err(|err| RulingIndexError::Toml {
        path: path.to_path_buf(),
        message: err.to_string(),
    })
}

fn display_rel_path(path: &Path, root: Option<&Path>) -> PathBuf {
    root.and_then(|r| path.strip_prefix(r).ok())
        .map_or_else(|| path.to_path_buf(), Path::to_path_buf)
}

// =============================================================================
// Unit & Integration Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::time::Instant;

    use kayo_kore::parse_definition;
    use tempfile::TempDir;

    use super::{
        CitationCheckInputs, CitationIndex, CitationSite, CitationSiteKind, CitationViolationKind,
        DependentRuling, RulingCatalogue, RulingChangeKind, RulingDigestSnapshot,
        RulingIndexError, RulingIndexOptions, RulingSnapshotEntry, SpecCompileTarget,
        canonical_json_from_toml, check_citations, compute_ruling_digest,
        compute_ruling_digest_from_file, compute_ruling_digest_from_toml_str,
        detect_stale_evidence, load_and_validate_catalogue, sha256_hex,
        verify_stamps_against_catalogue,
    };

    fn fixture_dir() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/rulinghash")
    }

    fn kayo_kore_dir() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore")
    }

    fn write_file(path: &Path, content: &str) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(path, content).expect("write file");
    }

    fn minimal_settled_text(id: &str, statement: &str, reason: &str, extra_top: &str) -> String {
        format!(
            r#"id = "{id}"
kind = "text"
family = "attributes"
subject = "Synthetic test entry {id}"
{extra_top}
[text]
files = ["sample.k"]
kompile = "accepts"

[ruling]
status = "settled"
form = "means"
statement = "{statement}"
reason = "{reason}"

[[ruling.basis]]
source = "manual"
locator = "manual.md:1"
quote = "quoted sentence"
"#
        )
    }

    fn minimal_unsettled_text(id: &str, param: &str, reason: &str, prefix: &str) -> String {
        let _ = prefix;
        format!(
            r#"id = "{id}"
kind = "text"
family = "priority"
subject = "Synthetic unsettled entry {id}"

[text]
files = ["sample.k"]
kompile = "accepts"

[ruling]
status = "unsettled"
reason = "{reason}"

[[ruling.basis]]
source = "manual"
locator = "manual.md:10"
quote = "ambiguous clause"

[[reading]]
name = "alpha"
statement = "Alpha reading"
answer = "Takes alpha"
consequence = "Alpha holds"
value = "some"

[[reading]]
name = "beta"
statement = "Beta reading"
answer = "Takes beta"
consequence = "Beta holds"
value = "none"

[default]
parameter = "{param}"
reading = "alpha"
decided_by = "KCore"
reason = "Default chooses alpha"
"#
        )
    }

    fn build_synthetic_workspace(prefix: &str) -> TempDir {
        let tmp = TempDir::new().expect("tempdir");
        let root = tmp.path();

        // Settled entry
        write_file(
            &root.join("texts/t01-settled-rule/sample.k"),
            "module SAMPLE endmodule\n",
        );
        write_file(
            &root.join("texts/t01-settled-rule/entry.toml"),
            &minimal_settled_text(
                "t01-settled-rule",
                "Original meaning of rule one.",
                "Original reason.",
                "",
            ),
        );

        // Unsettled entry
        write_file(
            &root.join("texts/t02-open-choice/sample.k"),
            "module SAMPLE endmodule\n",
        );
        write_file(
            &root.join("texts/t02-open-choice/entry.toml"),
            &minimal_unsettled_text(
                "t02-open-choice",
                "sample-open-choice",
                "Reason for open choice.",
                prefix,
            ),
        );

        // K source citing t01 and t02
        write_file(
            &root.join("kore-main.k"),
            &format!(
                "// Implements {prefix}t01-settled-rule and {prefix}t02-open-choice#alpha\nmodule MAIN\n  rule [choice-alpha]: a => b\nendmodule\n"
            ),
        );

        // Control end.toml citing t01 and t02
        write_file(
            &root.join("controls/c0001-check/end.toml"),
            &format!(
                r#"module = "M"
[[end]]
refused = "{prefix}t01-settled-rule"

[[end]]
readings = ["{prefix}t02-open-choice#alpha"]
open = ["{prefix}t02-open-choice"]
"#
            ),
        );

        // DEFAULTS.toml
        write_file(
            &root.join("DEFAULTS.toml"),
            &format!(
                r#"[[default]]
entry = "{prefix}t02-open-choice"
parameter = "sample-open-choice"
reading = "{prefix}t02-open-choice#alpha"
labels = ["MAIN.choice-alpha"]
"#
            ),
        );

        // FLOW.toml with waiver
        write_file(
            &root.join("FLOW.toml"),
            &format!(
                r#"[[waiver]]
check = "mutation"
mutation = "mut-one"
cites = "{prefix}t01-settled-rule"
reason = "temporarily waived"
"#
            ),
        );

        // MUTATIONS.toml
        write_file(
            &root.join("MUTATIONS.toml"),
            &format!(
                r#"[[mutation]]
id = "mut-one"
misunderstanding = "Breaks {prefix}t01-settled-rule directly"

[[mutation]]
id = "mut-survive"
expect = "survive"
misunderstanding = "Equivalent transformation under {prefix}t02-open-choice"
"#
            ),
        );

        // PREMISES.toml
        write_file(
            &root.join("PREMISES.toml"),
            r#"premises = ["p-alpha", "p-beta"]

[exempt]
p-beta = "Covered structurally outside mutations"

[mutations]
mut-one = ["p-alpha"]
mut-survive = ["p-alpha"]
"#,
        );

        tmp
    }

    #[test]
    fn sha256_matches_standard_fips_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn canonical_json_codepoint_order_escaping_and_refusals() {
        let toml_text = "b = [1, true, \"é\\n\\\"\\\\\\u0001\\u007f\u{2028}\"]\n\"\u{1F600}\" = \"x\"\n\"\u{FFFD}\" = \"y\"\n[a]\nz = \"\"\n\"é\" = 0\nZ = false\n";
        let val: toml::Value = toml::from_str(toml_text).expect("valid toml");
        let got = canonical_json_from_toml(&val).expect("canonical json");
        let want = "{\"a\":{\"Z\":false,\"z\":\"\",\"é\":0},\"b\":[1,true,\"é\\n\\\"\\\\\\u0001\u{007f}\u{2028}\"],\"\u{FFFD}\":\"y\",\"\u{1F600}\":\"x\"}";
        assert_eq!(got, want);

        // Empty entry defaults to {"reading":[],"ruling":{}}
        let empty = compute_ruling_digest_from_toml_str("id = \"x\"\n", Path::new("x.toml"))
            .expect("empty entry hashes");
        assert_eq!(
            empty.full_sha256,
            sha256_hex(br#"{"reading":[],"ruling":{}}"#)
        );

        // Refuses floats, datetimes, and |n| > 2^53
        let float_val: toml::Value = toml::from_str("x = 1.5\n").expect("float toml");
        assert!(matches!(
            canonical_json_from_toml(&float_val),
            Err(RulingIndexError::CanonicalJsonRefusal { .. })
        ));

        let date_val: toml::Value = toml::from_str("x = 2026-12-14\n").expect("date toml");
        assert!(matches!(
            canonical_json_from_toml(&date_val),
            Err(RulingIndexError::CanonicalJsonRefusal { .. })
        ));

        let big_int: toml::Value =
            toml::from_str("x = 9007199254740993\n").expect("unsafe int toml");
        assert!(matches!(
            canonical_json_from_toml(&big_int),
            Err(RulingIndexError::CanonicalJsonRefusal { .. })
        ));
    }

    #[test]
    fn bit_for_bit_rulinghash_fixture_vectors() {
        let dir = &fixture_dir();
        let parent = compute_ruling_digest_from_file(
            &dir.join("t100-ctor-unit.00dc47dfde-parent.toml"),
        )
        .expect("parent fixture hashes");
        assert_eq!(
            parent.full_sha256,
            "bd82da30f59b010ab0c18a273d8ea850114466ee11874ae855ad34f75f4674f2"
        );
        assert_eq!(
            parent.narrow_sha256,
            "4ca3ec82362962521125e7bc18672dc6bf34a3904e7a67d21c6ce40d2f1a1f8b"
        );
        assert_eq!(parent.full_blake3.len(), 64);
        assert_eq!(parent.narrow_blake3.len(), 64);

        let after =
            compute_ruling_digest_from_file(&dir.join("t100-ctor-unit.00dc47dfde.toml"))
                .expect("after fixture hashes");
        assert_eq!(
            after.full_sha256,
            "bde2d21fa7e07b3418be8366bb5120a4e2767060815b1b3e111ce12a0c952b35"
        );
        assert_eq!(
            after.narrow_sha256,
            "0a84e4d699e30a965c70eb2367367ab19d9567aa5587402d8502bf102d3bd327"
        );
    }

    #[test]
    fn digest_sensitivity_and_formatting_invariance() {
        let base_toml = r#"
[ruling]
status = "settled"
statement = "S"
reason = "R"

[[ruling.basis]]
source = "manual"
locator = "l"
quote = "q"

[[ruling.external_quote]]
pin = "p"
locator = "l"
text = "t"
verified = true

[ruling.kore]
statement = "K"

[[ruling.kore.basis]]
source = "kompiled"
locator = "l"
quote = "q"

[[ruling.kore.p3]]
under = "strict"
nomodel = ["kk:x"]
evidence = "argued"

[[reading]]
name = "a"
statement = "A"
"#;
        let d0 = compute_ruling_digest_from_toml_str(base_toml, Path::new("base.toml"))
            .expect("base digest");

        // Reordered keys, comments, and whitespace produce identical digests
        let reformatted = r#"
# Top comment
[[reading]]
statement = "A" # inline comment
name = "a"

[ruling]
reason = "R"
statement = "S"
status = "settled"

[ruling.kore]
statement = "K"
[[ruling.kore.p3]]
evidence = "argued"
nomodel = ["kk:x"]
under = "strict"
[[ruling.kore.basis]]
quote = "q"
locator = "l"
source = "kompiled"

[[ruling.external_quote]]
verified = false
text = "t"
locator = "l"
pin = "p"

[[ruling.basis]]
quote = "q"
locator = "l"
source = "manual"
"#;
        let d_reformatted =
            compute_ruling_digest_from_toml_str(reformatted, Path::new("reformatted.toml"))
                .expect("reformatted digest");
        assert_eq!(d0, d_reformatted);

        // Changing settled reason moves full only, NOT narrow
        let mut tbl: toml::Table = toml::from_str(base_toml).expect("parse");
        tbl.get_mut("ruling")
            .and_then(toml::Value::as_table_mut)
            .expect("ruling")
            .insert("reason".to_owned(), toml::Value::String("R2".to_owned()));
        let d_reason = compute_ruling_digest(&tbl).expect("reason digest");
        assert_ne!(d0.full_sha256, d_reason.full_sha256);
        assert_eq!(d0.narrow_sha256, d_reason.narrow_sha256);
        assert_eq!(d0.narrow_blake3, d_reason.narrow_blake3);

        // Changing unsettled reason moves BOTH full and narrow
        let mut unsettled: toml::Table = toml::from_str(base_toml).expect("parse");
        unsettled
            .get_mut("ruling")
            .and_then(toml::Value::as_table_mut)
            .expect("ruling")
            .insert(
                "status".to_owned(),
                toml::Value::String("unsettled".to_owned()),
            );
        let du0 = compute_ruling_digest(&unsettled).expect("unsettled base");
        unsettled
            .get_mut("ruling")
            .and_then(toml::Value::as_table_mut)
            .expect("ruling")
            .insert("reason".to_owned(), toml::Value::String("R2".to_owned()));
        let du1 = compute_ruling_digest(&unsettled).expect("unsettled moved");
        assert_ne!(du0.full_sha256, du1.full_sha256);
        assert_ne!(du0.narrow_sha256, du1.narrow_sha256);
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end synthetic workflow verifies formatting invariance and exact stale reporting"
    )]
    fn stale_evidence_synthetic_workflow_and_custom_prefix() {
        let prefix = "spec:";
        let tmp = build_synthetic_workspace(prefix);
        let root = tmp.path();
        let opts = RulingIndexOptions {
            citation_prefix: prefix.to_owned(),
            main_module: Some("MAIN".to_owned()),
            ..RulingIndexOptions::default()
        };

        let cat_report_1 =
            load_and_validate_catalogue(root, &opts).expect("catalogue load succeeds");
        assert!(
            cat_report_1.is_valid(),
            "unexpected catalogue faults: {:?}",
            cat_report_1.faults
        );

        let def = parse_definition(
            r#"[]
            module MAIN
              sort SortA{} []
              symbol a{}() : SortA{} []
              symbol b{}() : SortA{} []
              axiom{} \rewrites{SortA{}}(a{}(), b{}()) [label{}("choice-alpha")]
            endmodule []
            "#,
        )
        .expect("parse synthetic kore def");

        let mut inputs = CitationCheckInputs::discover(root).expect("discover");
        inputs.compiled_definition = Some(&def);
        let cite_report = check_citations(&cat_report_1.catalogue, &inputs, &opts)
            .expect("citation check succeeds");
        assert!(
            cite_report.is_clean(),
            "unexpected citation violations: {:?}",
            cite_report.violations
        );
        assert!(cite_report.stats.labels_verified_against_definition);

        let snap_1 = cat_report_1.catalogue.snapshot();
        let snap_json = snap_1.to_json_pretty().expect("serialize snapshot");
        let snap_roundtrip =
            RulingDigestSnapshot::from_json_str(&snap_json).expect("deserialize snapshot");
        assert_eq!(snap_1, snap_roundtrip);

        // 1) Reformat & add comments & change settled reason of t01 -> 0 stale artefacts!
        write_file(
            &root.join("texts/t01-settled-rule/entry.toml"),
            r#"# Pure formatting and basis/reason edit
subject = "Synthetic test entry t01-settled-rule"
family = "attributes"
kind = "text"
id = "t01-settled-rule"

[text]
kompile = "accepts"
files = ["sample.k"]

[ruling]
reason = "Updated prose reason only; meaning unchanged."
form = "means"
statement = "Original meaning of rule one."
status = "settled"

[[ruling.basis]]
quote = "updated basis quote"
locator = "manual.md:99"
source = "manual"
"#,
        );
        let cat_report_2 = load_and_validate_catalogue(root, &opts).expect("reload");
        assert!(cat_report_2.is_valid());
        let stale_after_reformat =
            detect_stale_evidence(&snap_1, &cat_report_2.catalogue.snapshot(), &cite_report.index);
        assert!(
            stale_after_reformat.is_clean(),
            "formatting/reason edit on settled entry must yield 0 stale artefacts: {stale_after_reformat:?}"
        );

        // 2) Edit meaning-bearing statement of t01 -> EXACT citing artefacts of t01, and NONE of t02!
        write_file(
            &root.join("texts/t01-settled-rule/entry.toml"),
            &minimal_settled_text(
                "t01-settled-rule",
                "Changed semantic statement of rule one.",
                "Original reason.",
                "",
            ),
        );
        let cat_report_3 = load_and_validate_catalogue(root, &opts).expect("reload 3");
        assert!(cat_report_3.is_valid());
        let stale =
            detect_stale_evidence(&snap_1, &cat_report_3.catalogue.snapshot(), &cite_report.index);
        assert_eq!(stale.changed_rulings.len(), 1);
        assert_eq!(stale.changed_rulings[0].ruling_id, "spec:t01-settled-rule");
        assert_eq!(
            stale.changed_rulings[0].change,
            RulingChangeKind::MeaningChanged
        );

        let kinds: BTreeSet<CitationSiteKind> = stale.stale_sites.iter().map(|s| s.kind).collect();
        assert_eq!(
            kinds,
            BTreeSet::from([
                CitationSiteKind::RuleSource,
                CitationSiteKind::EndDocument,
                CitationSiteKind::Waiver,
                CitationSiteKind::Mutation,
            ])
        );
        // Must NOT include DEFAULTS.toml (which cites t02 only)
        assert!(stale
            .stale_sites
            .iter()
            .all(|s| s.ruling_id == "spec:t01-settled-rule"));

        // 3) Edit meaning-bearing reading of t02 -> includes DEFAULTS.toml, kore-main.k, end.toml, MUTATIONS.toml
        write_file(
            &root.join("texts/t02-open-choice/entry.toml"),
            &minimal_unsettled_text(
                "t02-open-choice",
                "sample-open-choice",
                "Changed unsettled reason (part of narrow digest for unsettled entries).",
                prefix,
            ),
        );
        let cat_report_4 = load_and_validate_catalogue(root, &opts).expect("reload 4");
        let stale_t02 = detect_stale_evidence(
            &cat_report_3.catalogue.snapshot(),
            &cat_report_4.catalogue.snapshot(),
            &cite_report.index,
        );
        assert_eq!(stale_t02.changed_rulings.len(), 1);
        assert_eq!(stale_t02.changed_rulings[0].ruling_id, "spec:t02-open-choice");
        assert!(stale_t02
            .stale_sites
            .iter()
            .any(|s| s.kind == CitationSiteKind::DefaultRow));
    }

    fn chain_snapshot(base_narrow: &str) -> RulingDigestSnapshot {
        let entry = |narrow: &str, rests: &[&str]| RulingSnapshotEntry {
            full_sha256: "f".repeat(64),
            narrow_sha256: narrow.to_owned(),
            narrow_blake3: narrow.to_owned(),
            rests_on: rests.iter().map(|s| (*s).to_owned()).collect(),
        };
        RulingDigestSnapshot {
            rulings: BTreeMap::from([
                ("kk:t01-base".to_owned(), entry(base_narrow, &[])),
                ("kk:t02-mid".to_owned(), entry("mid", &["kk:t01-base"])),
                ("kk:t03-top".to_owned(), entry("top", &["kk:t02-mid"])),
                ("kk:t04-apart".to_owned(), entry("apart", &[])),
            ]),
        }
    }

    fn chain_index() -> CitationIndex {
        let mut index = CitationIndex::default();
        for id in ["kk:t01-base", "kk:t03-top", "kk:t04-apart"] {
            index.by_ruling.insert(
                id.to_owned(),
                vec![CitationSite {
                    kind: CitationSiteKind::RuleSource,
                    path: PathBuf::from("kore-main.k"),
                    location: format!("cites {id}"),
                    ruling_id: id.to_owned(),
                    cited_token: id.to_owned(),
                }],
            );
        }
        index
    }

    #[test]
    fn stale_evidence_follows_rests_on_transitively() {
        let index = chain_index();
        let report = detect_stale_evidence(&chain_snapshot("b1"), &chain_snapshot("b2"), &index);
        let changed: Vec<&str> = report
            .changed_rulings
            .iter()
            .map(|c| c.ruling_id.as_str())
            .collect();
        assert_eq!(changed, ["kk:t01-base"]);
        assert_eq!(
            report.dependent_rulings,
            vec![
                DependentRuling {
                    ruling_id: "kk:t02-mid".to_owned(),
                    rests_on_changed: "kk:t01-base".to_owned(),
                },
                DependentRuling {
                    ruling_id: "kk:t03-top".to_owned(),
                    rests_on_changed: "kk:t01-base".to_owned(),
                },
            ]
        );
        let cited: BTreeSet<&str> = report
            .stale_sites
            .iter()
            .map(|s| s.ruling_id.as_str())
            .collect();
        assert_eq!(cited, BTreeSet::from(["kk:t01-base", "kk:t03-top"]));
        assert!(!report.is_clean());

        assert!(detect_stale_evidence(&chain_snapshot("b1"), &chain_snapshot("b1"), &index).is_clean());

        let mut removed = chain_snapshot("b1");
        removed.rulings.remove("kk:t01-base");
        let after_removal = detect_stale_evidence(&chain_snapshot("b1"), &removed, &index);
        assert_eq!(after_removal.changed_rulings[0].change, RulingChangeKind::Removed);
        assert_eq!(after_removal.dependent_rulings.len(), 2);
    }

    #[test]
    fn snapshot_without_rests_on_still_deserializes() {
        let json = r#"{"rulings":{"kk:t01-base":{"full_sha256":"a","narrow_sha256":"b","narrow_blake3":"c"}}}"#;
        let snapshot = RulingDigestSnapshot::from_json_str(json).expect("v1 snapshot parses");
        assert!(snapshot.rulings["kk:t01-base"].rests_on.is_empty());
    }

    #[test]
    fn rust_stamp_with_unreadable_dependent_is_a_violation() {
        let tmp = TempDir::new().expect("tempdir");
        let root = tmp.path();
        fs::write(root.join("binary.rs"), [0xff_u8, 0xfe, 0x00]).expect("write non-UTF-8 file");
        write_file(&root.join("text.rs"), "fn wanted_item() {}\n");
        let narrow = "0".repeat(64);
        let row = |dependent: &str| {
            format!(
                "[[stamp]]\nentry = \"kk:t01-x\"\nnarrow = \"{narrow}\"\nkind = \"rust\"\ndependent = \"{dependent}\"\nitem = \"wanted_item\"\nencodes = \"e\"\n\n"
            )
        };
        write_file(
            &root.join("STAMPS.toml"),
            &format!("{}{}", row("binary.rs"), row("text.rs")),
        );
        let opts = RulingIndexOptions {
            citation_prefix: "kk:".to_owned(),
            repo_root: Some(root.to_path_buf()),
            ..RulingIndexOptions::default()
        };
        let report = verify_stamps_against_catalogue(
            &root.join("STAMPS.toml"),
            &RulingCatalogue::default(),
            &opts,
            None,
            None,
        )
        .expect("stamps parse");
        let messages: Vec<&str> = report
            .violations
            .iter()
            .map(|v| v.message.as_str())
            .collect();
        assert!(
            messages
                .iter()
                .any(|m| m.starts_with("binary.rs: cannot be read")),
            "{messages:?}"
        );
        assert!(
            !messages.iter().any(|m| m.starts_with("text.rs:")),
            "{messages:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies rejection of every dangling citation, survive rationale, and premise error class"
    )]
    fn rejects_dangling_citations_missing_survive_rationale_and_premise_violations() {
        let tmp = build_synthetic_workspace("kk:");
        let root = tmp.path();
        let opts = RulingIndexOptions {
            main_module: Some("MAIN".to_owned()),
            ..RulingIndexOptions::default()
        };

        // Inject dangling citations into every artefact type + missing survive rationale + premise errors
        write_file(
            &root.join("kore-main.k"),
            "// Dangling kk:t999-missing in K source\nmodule MAIN endmodule\n",
        );
        write_file(
            &root.join("controls/c0001-check/end.toml"),
            "module = \"M\"\n[[end]]\nrefused = \"kk:t998-missing\"\n",
        );
        write_file(
            &root.join("DEFAULTS.toml"),
            r#"[[default]]
entry = "kk:t997-missing"
reading = "kk:t02-open-choice#nonexistent"
labels = ["MAIN.missing-label"]
"#,
        );
        write_file(
            &root.join("FLOW.toml"),
            r#"[[waiver]]
cites = "kk:t996-missing"
reason = "bad cite"
"#,
        );
        write_file(
            &root.join("MUTATIONS.toml"),
            r#"[[mutation]]
id = "mut-one"
cites = ["kk:t995-missing"]
misunderstanding = "bad"

[[mutation]]
id = "mut-no-reason"
expect = "survive"
"#,
        );
        write_file(
            &root.join("PREMISES.toml"),
            r#"premises = ["p-used", "p-unreferenced", "p-exempt-and-broken"]

[exempt]
p-exempt-and-broken = "invalid because mut-one breaks it"
p-unknown-exempt = "not declared"

[mutations]
mut-one = ["p-used", "p-exempt-and-broken", "p-missing-premise"]
mut-extra = ["p-used"]
"#,
        );

        let cat = load_and_validate_catalogue(root, &opts).expect("load cat");
        let empty_def = parse_definition("[] module MAIN endmodule []").expect("empty def");
        let mut inputs = CitationCheckInputs::discover(root).expect("discover");
        inputs.compiled_definition = Some(&empty_def);
        let report = check_citations(&cat.catalogue, &inputs, &opts).expect("check");

        assert!(!report.is_clean());
        let has_kind_and_path = |kind: CitationViolationKind, needle: &str| {
            report
                .violations
                .iter()
                .any(|v| v.kind == kind && v.path.to_string_lossy().contains(needle))
        };
        assert!(has_kind_and_path(
            CitationViolationKind::DanglingCitation,
            "kore-main.k"
        ));
        assert!(has_kind_and_path(
            CitationViolationKind::DanglingCitation,
            "end.toml"
        ));
        assert!(has_kind_and_path(
            CitationViolationKind::DanglingCitation,
            "DEFAULTS.toml"
        ));
        assert!(has_kind_and_path(
            CitationViolationKind::UnknownRuleLabel,
            "DEFAULTS.toml"
        ));
        assert!(has_kind_and_path(
            CitationViolationKind::DanglingCitation,
            "FLOW.toml"
        ));
        assert!(has_kind_and_path(
            CitationViolationKind::DanglingCitation,
            "MUTATIONS.toml"
        ));
        assert!(has_kind_and_path(
            CitationViolationKind::MissingSurviveRationale,
            "MUTATIONS.toml"
        ));

        let premise_msgs: Vec<&str> = report
            .violations
            .iter()
            .filter(|v| v.kind == CitationViolationKind::PremiseInvariant)
            .map(|v| v.message.as_str())
            .collect();
        assert!(premise_msgs.iter().any(|m| m.contains("mut-no-reason")));
        assert!(premise_msgs.iter().any(|m| m.contains("mut-extra")));
        assert!(premise_msgs.iter().any(|m| m.contains("p-missing-premise")));
        assert!(premise_msgs.iter().any(|m| m.contains("p-unreferenced")));
        assert!(premise_msgs
            .iter()
            .any(|m| m.contains("p-exempt-and-broken")));
        assert!(premise_msgs.iter().any(|m| m.contains("p-unknown-exempt")));
    }

    #[test]
    fn catalogue_validation_detects_cycles_clashes_and_schema_faults() {
        let tmp = TempDir::new().expect("tempdir");
        let root = tmp.path();

        // Cycle: t10 -> t11 -> t10; plus numeric clash: t10-first and t10-second; plus bad rules.undescribed
        write_file(&root.join("texts/t10-first/sample.k"), "module A endmodule\n");
        write_file(
            &root.join("texts/t10-first/entry.toml"),
            &minimal_settled_text(
                "t10-first",
                "S1",
                "R1",
                "rests_on = [\"kk:t11-second\"]\n[rules]\nhook = [\"INT.add\"]\nundescribed = [\"INT.missing\"]\n",
            ),
        );
        write_file(
            &root.join("texts/t10-clash/sample.k"),
            "module A endmodule\n",
        );
        write_file(
            &root.join("texts/t10-clash/entry.toml"),
            &minimal_settled_text("t10-clash", "S-clash", "R-clash", ""),
        );
        write_file(
            &root.join("texts/t11-second/sample.k"),
            "module B endmodule\n",
        );
        write_file(
            &root.join("texts/t11-second/entry.toml"),
            &minimal_settled_text(
                "t11-second",
                "S2",
                "R2",
                "rests_on = [\"kk:t10-first\"]\nholds_under = [\"kk:t10-first\"]\n",
            ),
        );

        let report =
            load_and_validate_catalogue(root, &RulingIndexOptions::default()).expect("validate");
        let codes: BTreeSet<&str> = report.faults.iter().map(|f| f.code.as_str()).collect();
        assert!(codes.contains("rests-on-cycle"), "missing cycle: {codes:?}");
        assert!(
            codes.contains("id-number-clash"),
            "missing id clash: {codes:?}"
        );
        assert!(
            codes.contains("rules-undescribed"),
            "missing rules-undescribed: {codes:?}"
        );
        assert!(codes.contains("holds-under"), "missing holds-under: {codes:?}");
    }

    #[test]
    fn real_corpus_catalogue_citations_premises_and_compiled_labels() {
        let kayo_dir = &kayo_kore_dir();
        let t1 = Instant::now();
        let kayo_opts = RulingIndexOptions {
            citation_prefix: "kk:".to_owned(),
            open_points_path: Some(kayo_dir.join("open-points.toml")),
            main_module: Some("KORE-NATIVE".to_owned()),
            expected_decided_by: Some("KCore".to_owned()),
            ..RulingIndexOptions::default()
        };
        let kayo_cat =
            load_and_validate_catalogue(kayo_dir, &kayo_opts).expect("load kayo catalogue");
        println!(
            "[ruling_index] kayo catalogue: {} entries ({} cases, {} texts), {} faults in {:.1}ms",
            kayo_cat.catalogue.entries.len(),
            kayo_cat.catalogue.case_count,
            kayo_cat.catalogue.text_count,
            kayo_cat.faults.len(),
            t1.elapsed().as_secs_f64() * 1000.0
        );
        for fault in kayo_cat.faults.iter().take(20) {
            println!("  kayo catalogue fault: {fault:?}");
        }
        assert!(
            kayo_cat.is_valid(),
            "expected 0 catalogue faults on kayo corpus, got {}",
            kayo_cat.faults.len()
        );

        let t2 = Instant::now();
        let mut inputs = CitationCheckInputs::discover(kayo_dir).expect("discover kayo inputs");
        inputs.compile_target = Some(SpecCompileTarget {
            main_file: kayo_dir.join("kore.k"),
            main_module: "KORE-NATIVE".to_owned(),
            syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
            include_dirs: vec![kayo_dir.clone()],
        });
        let cite_report =
            check_citations(&kayo_cat.catalogue, &inputs, &kayo_opts).expect("check kayo corpus");
        let t_cite = t2.elapsed();
        println!(
            "[ruling_index] kayo citations: k_files={} (cites={}), end_docs={} (cites={}), defaults={} (labels={}, verified={}), waivers={}, mutations={}, premises={}, stamps={}, total_indexed={}, violations={} in {:.1}ms",
            cite_report.stats.k_source_files,
            cite_report.stats.k_source_citations,
            cite_report.stats.end_documents,
            cite_report.stats.end_document_citations,
            cite_report.stats.default_rows,
            cite_report.stats.default_labels,
            cite_report.stats.labels_verified_against_definition,
            cite_report.stats.waiver_rows,
            cite_report.stats.mutation_rows,
            cite_report.stats.premise_count,
            cite_report.stats.stamp_rows,
            cite_report.index.total_citations,
            cite_report.violations.len(),
            t_cite.as_secs_f64() * 1000.0
        );
        for v in cite_report.violations.iter().take(30) {
            println!("  kayo citation violation: {v:?}");
        }

        // Verify STAMPS.toml freshness against catalogue
        let stamp_report = verify_stamps_against_catalogue(
            &kayo_dir.join("STAMPS.toml"),
            &kayo_cat.catalogue,
            &kayo_opts,
            None,
            None,
        )
        .expect("verify stamps");
        println!(
            "[ruling_index] STAMPS.toml: {} rows covering {} entries, {} stale, {} open findings, {} violations",
            stamp_report.stamp_count,
            stamp_report.distinct_entries,
            stamp_report.stale_stamps.len(),
            stamp_report.open_findings.len(),
            stamp_report.violations.len()
        );

        assert!(cite_report.stats.mutation_rows >= 1019);
        assert!(cite_report.stats.premise_count >= 22);
        assert!(cite_report.stats.stamp_rows >= 34);
        assert!(cite_report.stats.default_labels >= 200);
        assert!(cite_report.stats.labels_verified_against_definition);
        assert!(
            cite_report.is_clean(),
            "expected 0 citation/label/premise violations on real corpus, got {}",
            cite_report.violations.len()
        );
        assert!(
            stamp_report.stale_stamps.is_empty(),
            "expected 0 stale stamps, got {:?}",
            stamp_report.stale_stamps
        );
    }
}

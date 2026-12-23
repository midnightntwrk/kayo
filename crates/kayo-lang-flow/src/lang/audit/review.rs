#![forbid(unsafe_code)]
//! Git-tracked, content-hashed human sign-off ledger (`REVIEW.toml`) and pure-Rust inline diffing.
//!
//! Each corpus entry is signed off by its exact BLAKE3 content hash plus the commit SHA at which
//! it was reviewed:
//! - Unchanged files stay `Approved` across rebases, merges, and unrelated edits.
//! - Editing a single case automatically transitions *only* that case to `Changed` (with an inline
//!   unified diff against its own `approved_at_commit`).
//! - Waivers carry a mandatory reason + content hash so editing a waived case immediately surfaces
//!   it as a `StaleWaiver` soundness/review gap.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::lang::LangError;
use crate::lang::hash::canon_surface_source;

/// Current `REVIEW.toml` schema version (raw + semantic + outcome binding).
pub const REVIEW_SCHEMA_VERSION: u32 = 2;

/// Recorded decision for a single corpus entry in `REVIEW.toml`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ReviewDecision {
    /// Human explicitly signed off on this exact content hash.
    Approved,
    /// Human explicitly waived a gap/exception on this exact content hash with a reason.
    Waived,
}

/// Single persisted entry inside `REVIEW.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReviewEntry {
    /// Full lowercase hex BLAKE3 hash of the case file bytes when signed off.
    pub blake3: String,
    /// Optional canonical surface BLAKE3 hash when the case is parseable `.kayo`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub semantic_blake3: Option<String>,
    /// Optional BLAKE3 hash of the observed canonical outcome.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub outcome_blake3: Option<String>,
    /// Recorded review decision (`approved` or `waived`).
    pub status: ReviewDecision,
    /// Short git commit SHA at which this entry was signed off (used for per-case inline diffs).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub commit: Option<String>,
    /// Reviewer name/identity.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reviewer: Option<String>,
    /// Mandatory explanation when `status == Waived`, or optional note when `Approved`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

/// Persisted `REVIEW.toml` file sitting alongside a `FLOW.toml` manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReviewLedger {
    /// Schema version (`1` legacy or `2` with outcome/semantic binding).
    #[serde(default = "default_schema")]
    pub schema: u32,
    /// Map of corpus case ID -> recorded sign-off entry.
    #[serde(default)]
    pub cases: BTreeMap<String, ReviewEntry>,
    /// Explicit law waivers keyed by `specification::law`, with a mandatory justification.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub law_waivers: BTreeMap<String, String>,
}

impl ReviewLedger {
    /// Returns all case IDs recorded in this ledger that are absent from `active_case_ids`
    /// (orphaned `REVIEW.toml` entries).
    #[must_use]
    pub fn orphan_ids(&self, active_case_ids: &BTreeSet<String>) -> Vec<String> {
        self.cases
            .keys()
            .filter(|id| !active_case_ids.contains(*id))
            .cloned()
            .collect()
    }
}

const fn default_schema() -> u32 {
    REVIEW_SCHEMA_VERSION
}

impl Default for ReviewLedger {
    fn default() -> Self {
        Self {
            schema: REVIEW_SCHEMA_VERSION,
            cases: BTreeMap::new(),
            law_waivers: BTreeMap::new(),
        }
    }
}

/// Live review status of a corpus case after comparing its current BLAKE3 against `REVIEW.toml`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CaseReviewStatus {
    /// Exact BLAKE3 match with an `Approved` entry in `REVIEW.toml`.
    Approved,
    /// Previously `Approved`, raw bytes changed (e.g. `kayo fmt`), but both `semantic_blake3`
    /// and `outcome_blake3` remain bit-identical (`FMT-6`).
    FormattingOnly,
    /// Exact BLAKE3 match with a `Waived` entry in `REVIEW.toml`.
    Waived,
    /// Previously `Approved`, but the file's BLAKE3 hash changed since sign-off.
    Changed,
    /// Previously `Waived`, but the file's BLAKE3 hash changed (waiver is stale!).
    StaleWaiver,
    /// Never recorded in `REVIEW.toml`.
    New,
    /// Outside `[review].domain`: neither hashed nor signed off.
    NotTracked,
}

/// Live review reconciliation detail for a single corpus entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseReviewInfo {
    /// Current full BLAKE3 hex hash of the case bytes.
    pub blake3: String,
    /// Short 12-char hash prefix for display.
    pub short_hash: String,
    /// Reconciled review state.
    pub status: CaseReviewStatus,
    /// Last signed-off commit SHA, if previously recorded.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub approved_commit: Option<String>,
    /// Reviewer name, if recorded.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reviewer: Option<String>,
    /// Waiver/approval note, if recorded.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Lines added vs `approved_commit` (or full file line count when `New`).
    pub added_lines: usize,
    /// Lines removed vs `approved_commit`.
    pub removed_lines: usize,
    /// Unified diff text against `approved_commit`, when `Changed` or `StaleWaiver`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub diff: Option<String>,
    /// `true` when the recorded `outcome_blake3` no longer matches the observed outcome.
    #[serde(default)]
    pub outcome_drifted: bool,
}

impl CaseReviewInfo {
    /// The state of a case outside `[review].domain`.
    #[must_use]
    pub const fn not_tracked() -> Self {
        Self {
            blake3: String::new(),
            short_hash: String::new(),
            status: CaseReviewStatus::NotTracked,
            approved_commit: None,
            reviewer: None,
            reason: None,
            added_lines: 0,
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        }
    }
}

/// Compute lowercase hex BLAKE3 digest of raw content.
#[must_use]
pub fn blake3_hex(content: &str) -> String {
    blake3::hash(content.as_bytes()).to_hex().to_string()
}

/// Select the observed outcome bound into `outcome_blake3`: the reference oracle output when
/// present, else the `core-eval` leg output, else the first canonical leg that ran on the case.
///
/// Every sign-off and reconciliation path (`kayo review`, `kayo hillclimb`, `--serve`) must use
/// this selection so an approval recorded by one path does not drift under another.
#[must_use]
pub fn review_observed_outcome<'a>(
    oracle: Option<&'a str>,
    legs: &'a BTreeMap<String, String>,
) -> Option<&'a str> {
    oracle.or_else(|| {
        crate::lang::compare::CompareLeg::CANONICAL
            .iter()
            .filter_map(|leg| legs.get(leg.as_str()))
            .map(String::as_str)
            .find(|output| *output != "not-applicable")
    })
}

/// Digest of an observed outcome as recorded in `outcome_blake3`.
#[must_use]
pub fn canonical_outcome_digest(outcome: &str) -> String {
    blake3_hex(outcome)
}

/// Semantic digest recorded in `semantic_blake3`.
///
/// A single-file case hashes to its canonical surface digest.
/// A multi-file review bundle hashes the entry path and the ordered list of
/// `(path, canonical surface digest)` pairs, so moving an item between files is a semantic change.
/// Returns `None` when any member does not parse.
#[must_use]
pub fn semantic_blake3(content: &str) -> Option<String> {
    if content.starts_with(MULTI_FILE_ENTRY_PREFIX) {
        let (entry, files) = split_multi_file_text(content)?;
        let mut h = blake3::Hasher::new();
        h.update(b"kayo:review-semantic-multi:v1\0");
        update_len_prefixed(&mut h, entry.as_bytes());
        h.update(&u64::try_from(files.len()).unwrap_or(u64::MAX).to_le_bytes());
        for (path, src) in files {
            let digest = canon_surface_source(src).ok()?.to_string();
            update_len_prefixed(&mut h, path.as_bytes());
            update_len_prefixed(&mut h, digest.as_bytes());
        }
        return Some(h.finalize().to_hex().to_string());
    }
    canon_surface_source(content).ok().map(|d| d.to_string())
}

fn update_len_prefixed(h: &mut blake3::Hasher, bytes: &[u8]) {
    h.update(&u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(bytes);
}

const MULTI_FILE_ENTRY_PREFIX: &str = "// entry ";
const MULTI_FILE_MEMBER_PREFIX: &str = "// file ";

fn split_multi_file_text(text: &str) -> Option<(&str, Vec<(&str, &str)>)> {
    let (entry, mut rest) = text.strip_prefix(MULTI_FILE_ENTRY_PREFIX)?.split_once('\n')?;
    let mut files = Vec::new();
    while !rest.is_empty() {
        let (header, body) = rest.strip_prefix(MULTI_FILE_MEMBER_PREFIX)?.split_once('\n')?;
        let (path, len_part) = header.rsplit_once(" (")?;
        let len: usize = len_part.strip_suffix(" bytes)")?.parse().ok()?;
        let src = body.get(..len)?;
        rest = body.get(len..)?.strip_prefix('\n')?;
        files.push((path, src));
    }
    (!files.is_empty()).then_some((entry, files))
}

/// Returns `true` when `s` is a lowercase hexadecimal git object name of 7 to 64 digits.
#[must_use]
pub fn is_valid_commit_sha(s: &str) -> bool {
    (7..=64).contains(&s.len()) && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Returns `true` when `rev` is safe to pass to git as a revision argument: non-empty, no leading
/// `-`, and no whitespace, control characters, or `:` path selectors.
#[must_use]
pub fn is_safe_git_rev(rev: &str) -> bool {
    !rev.is_empty()
        && rev.len() <= 256
        && !rev.starts_with('-')
        && rev
            .chars()
            .all(|c| !c.is_control() && !c.is_whitespace() && c != ':' && c != '\\')
}

const CASE_ID_FORBIDDEN: &[char] = &[
    ';', '&', '|', '$', '`', '\'', '"', '\\', '<', '>', '(', ')', '{', '}', '*', '?', '!', '~',
];

/// Validate a user-supplied corpus case ID.
///
/// # Errors
/// Returns [`LangError::Io`] when `id` is empty, starts with `-`, or contains whitespace, control
/// characters, or shell metacharacters.
pub fn validate_case_id(id: &str) -> Result<(), LangError> {
    let bad = id.is_empty()
        || id.starts_with('-')
        || id
            .chars()
            .any(|c| c.is_control() || c.is_whitespace() || CASE_ID_FORBIDDEN.contains(&c));
    if bad {
        return Err(io_err(
            "case id",
            format!("invalid corpus case id {id:?}: ids must be non-empty, must not start with `-`, and must not contain whitespace, control characters, or shell metacharacters"),
        ));
    }
    Ok(())
}

/// Resolve the manifest-relative path `rel` under `base`.
///
/// Rejects absolute paths, `..` components, and paths whose canonical form (after following
/// symlinks) lies outside the canonical form of `base`.
/// The returned path is `base.join(rel)` (not canonicalized) so display and hashing stay stable.
///
/// # Errors
/// Returns [`LangError::Io`] when `rel` is empty, absolute, traverses `..`, does not exist, or
/// escapes `base`.
pub fn resolve_confined_path(base: &Path, rel: &Path) -> Result<PathBuf, LangError> {
    use std::path::Component;
    let ctx = || format!("corpus path {}", rel.display());
    if rel.as_os_str().is_empty() {
        return Err(io_err(ctx(), "empty path"));
    }
    for comp in rel.components() {
        match comp {
            Component::Normal(_) | Component::CurDir => {}
            Component::ParentDir => {
                return Err(io_err(ctx(), "`..` traversal is not allowed"));
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(io_err(ctx(), "absolute paths are not allowed"));
            }
        }
    }
    let joined = base.join(rel);
    ensure_confined(base, &joined)?;
    Ok(joined)
}

/// Require that the existing path `path` resolves (following symlinks) inside `base`.
///
/// # Errors
/// Returns [`LangError::Io`] when either path cannot be canonicalized or `path` escapes `base`.
pub fn ensure_confined(base: &Path, path: &Path) -> Result<(), LangError> {
    let base_dir = if base.as_os_str().is_empty() {
        Path::new(".")
    } else {
        base
    };
    let canon_base = std::fs::canonicalize(base_dir)
        .map_err(|e| io_err(format!("canonicalize {}", base_dir.display()), e.to_string()))?;
    let canon = std::fs::canonicalize(path)
        .map_err(|e| io_err(format!("canonicalize {}", path.display()), e.to_string()))?;
    if canon.starts_with(&canon_base) {
        Ok(())
    } else {
        Err(io_err(
            format!("corpus path {}", path.display()),
            format!("resolves outside {}", canon_base.display()),
        ))
    }
}

/// Source text of the `test` block named `test_name` for a `driver = "kayo-tests"` corpus entry.
///
/// Searches `entry_file` first, then the other `.kayo` files beside it in sorted order.
///
/// # Errors
/// Returns [`LangError::Io`] when the directory or a candidate file cannot be read, or when no
/// file declares the test.
pub fn kayo_test_case_source(
    entry_file: &Path,
    test_name: &str,
) -> Result<(PathBuf, String), LangError> {
    let mut candidates = vec![entry_file.to_path_buf()];
    let dir = entry_file
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let list_err = |e: std::io::Error| io_err(format!("list {}", dir.display()), e.to_string());
    let mut others = Vec::new();
    for entry in std::fs::read_dir(dir).map_err(list_err)? {
        let path = entry.map_err(list_err)?.path();
        if path.extension().is_some_and(|e| e == "kayo")
            && path.file_name() != entry_file.file_name()
        {
            others.push(path);
        }
    }
    others.sort();
    candidates.extend(others);
    for path in candidates {
        let source = std::fs::read_to_string(&path)
            .map_err(|e| io_err(format!("read {}", path.display()), e.to_string()))?;
        if let Some(text) = test_span_text(&source, test_name) {
            return Ok((path, text));
        }
    }
    Err(io_err(
        format!("kayo-tests case {test_name}"),
        format!("no `test {test_name}` found beside {}", entry_file.display()),
    ))
}

fn test_span_text(source: &str, test_name: &str) -> Option<String> {
    let program = crate::lang::parser::parse_program(source).ok()?;
    let test = program.tests.iter().find(|test| test.name == test_name)?;
    source
        .get(test.span.start..test.span.end)
        .map(str::to_owned)
}

/// Return the default `REVIEW.toml` path sibling to a `FLOW.toml` / `hillclimb.toml` (or inside a
/// directory target).
#[must_use]
pub fn review_ledger_path(manifest_path: &Path) -> PathBuf {
    if manifest_path.is_dir() {
        manifest_path.join("REVIEW.toml")
    } else {
        manifest_path
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .join("REVIEW.toml")
    }
}

fn io_err(context: impl Into<String>, detail: impl Into<String>) -> LangError {
    LangError::Io {
        context: context.into(),
        detail: detail.into(),
    }
}

/// Load `REVIEW.toml` if present, or return an empty default ledger.
///
/// Requires `schema = 2` (schema 1 is rejected) and rejects unknown TOML fields.
///
/// # Errors
/// Returns [`LangError::Io`] if reading or parsing an existing `REVIEW.toml` fails.
pub fn load_review_ledger(path: &Path) -> Result<ReviewLedger, LangError> {
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(ReviewLedger::default()),
        Err(e) => return Err(io_err(format!("read {}", path.display()), e.to_string())),
    };
    let ledger = toml::from_str::<ReviewLedger>(&text)
        .map_err(|e| io_err(format!("parse {}", path.display()), e.to_string()))?;
    if ledger.schema != REVIEW_SCHEMA_VERSION {
        return Err(io_err(
            format!("parse {}", path.display()),
            format!(
                "unsupported REVIEW.toml schema version {} (required: {REVIEW_SCHEMA_VERSION})",
                ledger.schema
            ),
        ));
    }
    Ok(ledger)
}

/// Persist `REVIEW.toml` durably and atomically through
/// [`kayo_cas_core::fs::atomic_replace`] in deterministic TOML order. A symlink or non-regular
/// file at `path` is refused rather than followed.
///
/// # Errors
/// Returns [`LangError::Io`] if serialization or atomic persistence fails.
pub fn save_review_ledger(path: &Path, ledger: &ReviewLedger) -> Result<(), LangError> {
    let mut normalized = ledger.clone();
    normalized.schema = REVIEW_SCHEMA_VERSION;
    let header = "# Kayo content-hashed corpus sign-off ledger (`kayo review` / `kayo hillclimb`).\n\
                  # Unchanged entries stay approved across rebases; editing a file or changing its outcome invalidates only that entry.\n\n";
    let body = toml::to_string_pretty(&normalized)
        .map_err(|e| io_err(format!("serialize {}", path.display()), e.to_string()))?;
    let payload = format!("{header}{body}");
    write_ledger_bytes(path, payload.as_bytes())
}

#[cfg(not(target_arch = "wasm32"))]
fn write_ledger_bytes(path: &Path, bytes: &[u8]) -> Result<(), LangError> {
    use kayo_cas_core::fs::{Durability, Perms, ReplaceSpec, atomic_replace};
    atomic_replace(
        ReplaceSpec::new(path)
            .with_perms(Perms::Default)
            .with_durability(Durability::Durable),
        bytes,
    )
    .map(drop)
    .map_err(|e| io_err(format!("write {}", path.display()), e.to_string()))
}

#[cfg(target_arch = "wasm32")]
fn write_ledger_bytes(path: &Path, _bytes: &[u8]) -> Result<(), LangError> {
    Err(io_err(
        format!("write {}", path.display()),
        "atomic REVIEW.toml writes are unsupported on wasm32",
    ))
}

/// Reconcile a single corpus case against the loaded [`ReviewLedger`] without outcome binding.
#[must_use]
pub fn reconcile_case(
    id: &str,
    abs_path: &Path,
    content: &str,
    ledger: &ReviewLedger,
    repo_root: Option<&Path>,
) -> CaseReviewInfo {
    reconcile_case_with_outcome(id, abs_path, content, None, ledger, repo_root)
}

/// Reconcile a single corpus case against the loaded [`ReviewLedger`], verifying BOTH raw content
/// hash and optional observed outcome hash.
#[must_use]
pub fn reconcile_case_with_outcome(
    id: &str,
    abs_path: &Path,
    content: &str,
    observed_outcome: Option<&str>,
    ledger: &ReviewLedger,
    repo_root: Option<&Path>,
) -> CaseReviewInfo {
    let hash = blake3_hex(content);
    let short_hash = hash.chars().take(12).collect();
    let Some(entry) = ledger.cases.get(id) else {
        return CaseReviewInfo {
            blake3: hash,
            short_hash,
            status: CaseReviewStatus::New,
            approved_commit: None,
            reviewer: None,
            reason: None,
            added_lines: content.lines().count(),
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        };
    };

    let outcome_drifted = match (entry.outcome_blake3.as_deref(), observed_outcome) {
        (Some(expected), Some(actual)) => expected != canonical_outcome_digest(actual),
        _ => false,
    };

    if entry.blake3 == hash && !outcome_drifted {
        let status = match entry.status {
            ReviewDecision::Approved => CaseReviewStatus::Approved,
            ReviewDecision::Waived => CaseReviewStatus::Waived,
        };
        return CaseReviewInfo {
            blake3: hash,
            short_hash,
            status,
            approved_commit: entry.commit.clone(),
            reviewer: entry.reviewer.clone(),
            reason: entry.reason.clone(),
            added_lines: 0,
            removed_lines: 0,
            diff: None,
            outcome_drifted: false,
        };
    }

    // Content hash or outcome hash drifted since last sign-off.
    // If previously `Approved`, outcome did not drift, and `semantic_blake3` matches bit-for-bit,
    // classify as `FormattingOnly` so running `kayo fmt` never invalidates human semantic sign-off.
    let formatting_only = entry.status == ReviewDecision::Approved
        && !outcome_drifted
        && entry.semantic_blake3.as_deref().is_some_and(|expected_sem| {
            semantic_blake3(content).is_some_and(|cur_sem| cur_sem == expected_sem)
        });
    let status = if formatting_only {
        CaseReviewStatus::FormattingOnly
    } else {
        match entry.status {
            ReviewDecision::Approved => CaseReviewStatus::Changed,
            ReviewDecision::Waived => CaseReviewStatus::StaleWaiver,
        }
    };
    let (added_lines, removed_lines, diff) = if entry.blake3 == hash && outcome_drifted {
        (
            0,
            0,
            Some("--- signed-off outcome\n+++ observed outcome\n@@ outcome hash drifted with identical input bytes @@\n".to_owned()),
        )
    } else {
        let old_text = entry
            .commit
            .as_deref()
            .and_then(|rev| case_at_rev(id, rev, abs_path, repo_root));
        if let Some(old) = old_text {
            let old_lbl = format!(
                "{}:{}",
                entry.commit.as_deref().unwrap_or("prev"),
                display_rel(abs_path, repo_root)
            );
            let new_lbl = format!("worktree:{}", display_rel(abs_path, repo_root));
            let (a, r, d) = unified_diff(&old, content, &old_lbl, &new_lbl, 2);
            (a, r, Some(d))
        } else {
            (content.lines().count(), 0, None)
        }
    };

    CaseReviewInfo {
        blake3: hash,
        short_hash,
        status,
        approved_commit: entry.commit.clone(),
        reviewer: entry.reviewer.clone(),
        reason: entry.reason.clone(),
        added_lines,
        removed_lines,
        diff,
        outcome_drifted,
    }
}

/// Sign off one or more case IDs at their current BLAKE3 hashes (plus optional canonical surface
/// hash when parseable as `.kayo`).
pub fn approve_entries(
    ledger: &mut ReviewLedger,
    cases: &[(String, PathBuf, String)],
    selected_ids: Option<&[String]>,
    commit: Option<&str>,
    reviewer: Option<&str>,
    note: Option<&str>,
) -> usize {
    approve_entries_with_outcomes(
        ledger,
        cases,
        &BTreeMap::new(),
        selected_ids,
        commit,
        reviewer,
        note,
    )
}

/// Sign off one or more case IDs binding raw bytes, canonical surface hash (when `.kayo`), and
/// observed canonical outcome hash.
pub fn approve_entries_with_outcomes(
    ledger: &mut ReviewLedger,
    cases: &[(String, PathBuf, String)],
    outcomes: &BTreeMap<String, String>,
    selected_ids: Option<&[String]>,
    commit: Option<&str>,
    reviewer: Option<&str>,
    note: Option<&str>,
) -> usize {
    let mut updated = 0usize;
    for (id, _, content) in cases {
        if let Some(ids) = selected_ids
            && !ids.iter().any(|wanted| wanted == id)
        {
            continue;
        }
        let outcome_blake3 = outcomes
            .get(id)
            .map(|out| canonical_outcome_digest(out))
            .or_else(|| {
                ledger
                    .cases
                    .get(id)
                    .and_then(|prev| prev.outcome_blake3.clone())
            });
        ledger.cases.insert(
            id.clone(),
            ReviewEntry {
                blake3: blake3_hex(content),
                semantic_blake3: semantic_blake3(content),
                outcome_blake3,
                status: ReviewDecision::Approved,
                commit: commit.map(str::to_owned),
                reviewer: reviewer.map(str::to_owned),
                reason: note.map(str::to_owned),
            },
        );
        updated += 1;
    }
    updated
}

/// Re-hashes ONLY cases whose live status is [`CaseReviewStatus::FormattingOnly`] (same
/// `semantic_blake3` and `outcome_blake3`, updated raw bytes after `kayo fmt`) (`FMT-6`).
pub fn approve_format_only_entries(
    ledger: &mut ReviewLedger,
    cases: &[(String, PathBuf, String)],
    outcomes: &BTreeMap<String, String>,
    commit: Option<&str>,
    reviewer: Option<&str>,
    repo_root: Option<&Path>,
) -> usize {
    let mut updated = 0usize;
    for (id, abs_path, content) in cases {
        let info = reconcile_case_with_outcome(
            id,
            abs_path,
            content,
            outcomes.get(id).map(String::as_str),
            ledger,
            repo_root,
        );
        if info.status != CaseReviewStatus::FormattingOnly {
            continue;
        }
        if let Some(entry) = ledger.cases.get_mut(id) {
            entry.blake3 = blake3_hex(content);
            if let Some(c) = commit {
                entry.commit = Some(c.to_owned());
            }
            if let Some(r) = reviewer {
                entry.reviewer = Some(r.to_owned());
            }
            updated += 1;
        }
    }
    updated
}

/// Bootstrap `REVIEW.toml` from a historical git commit: every case that existed at `rev` is
/// recorded with its BLAKE3 hash **at `rev`** and `commit = rev`. Unchanged files immediately
/// reconcile as `Approved`, files modified since `rev` reconcile as `Changed` (with exact inline
/// diffs vs `rev`), and files added after `rev` reconcile as `New`.
pub fn approve_from_commit(
    ledger: &mut ReviewLedger,
    cases: &[(String, PathBuf, String)],
    rev: &str,
    reviewer: Option<&str>,
    repo_root: Option<&Path>,
) -> usize {
    let Some(resolved_rev) = git_rev_short(rev, repo_root) else {
        return 0;
    };
    let mut seeded = 0usize;
    for (id, abs_path, _) in cases {
        if let Some(old_src) = case_at_rev(id, &resolved_rev, abs_path, repo_root) {
            ledger.cases.insert(
                id.clone(),
                ReviewEntry {
                    blake3: blake3_hex(&old_src),
                    semantic_blake3: semantic_blake3(&old_src),
                    outcome_blake3: None,
                    status: ReviewDecision::Approved,
                    commit: Some(resolved_rev.clone()),
                    reviewer: reviewer.map(str::to_owned),
                    reason: None,
                },
            );
            seeded += 1;
        }
    }
    seeded
}

/// Record an explicit content-hashed waiver for a single case ID.
///
/// # Errors
/// Returns [`LangError::Io`] if `id` is not found in `cases` or `reason` is empty.
pub fn waive_entry(
    ledger: &mut ReviewLedger,
    cases: &[(String, PathBuf, String)],
    id: &str,
    reason: &str,
    commit: Option<&str>,
    reviewer: Option<&str>,
) -> Result<(), LangError> {
    if reason.trim().is_empty() {
        return Err(io_err(
            "waive_entry",
            "waiver requires a non-empty `--reason` explanation",
        ));
    }
    validate_case_id(id)?;
    let Some((_, _, content)) = cases.iter().find(|(cid, _, _)| cid == id) else {
        return Err(io_err("waive_entry", format!("unknown corpus case `{id}`")));
    };
    ledger.cases.insert(
        id.to_owned(),
        ReviewEntry {
            blake3: blake3_hex(content),
            semantic_blake3: semantic_blake3(content),
            outcome_blake3: None,
            status: ReviewDecision::Waived,
            commit: commit.map(str::to_owned),
            reviewer: reviewer.map(str::to_owned),
            reason: Some(reason.trim().to_owned()),
        },
    );
    Ok(())
}

/// Remove sign-off / waiver entries for one or more case IDs.
pub fn revoke_entries(ledger: &mut ReviewLedger, ids: &[String]) -> usize {
    let mut removed = 0usize;
    for id in ids {
        if ledger.cases.remove(id).is_some() {
            removed += 1;
        }
    }
    removed
}

fn display_rel(path: &Path, repo_root: Option<&Path>) -> String {
    if let Some(root) = repo_root
        && let Ok(rel) = path.strip_prefix(root)
    {
        return rel.to_string_lossy().replace('\\', "/");
    }
    path.to_string_lossy().replace('\\', "/")
}

/// Locate the enclosing git repository root for `start`, if any.
#[must_use]
pub fn find_git_root(start: &Path) -> Option<PathBuf> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let dir = if start.is_dir() {
            start
        } else {
            start.parent().unwrap_or_else(|| Path::new("."))
        };
        let out = kayo_process::run(
            &kayo_process::ProcessSpec::new("git")
                .args(["rev-parse", "--show-toplevel"])
                .current_dir(dir)
                .timeout(std::time::Duration::from_secs(15)),
        )
        .ok()?;
        if !out.success() {
            return None;
        }
        let s = String::from_utf8(out.stdout).ok()?;
        let trimmed = s.trim();
        if trimmed.is_empty() {
            None
        } else {
            Some(PathBuf::from(trimmed))
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = start;
        None
    }
}

/// Resolve a git revision (e.g. `"HEAD"` or `"1f507f0a"`) to its short commit SHA.
#[must_use]
pub fn git_rev_short(rev: &str, repo_root: Option<&Path>) -> Option<String> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        if !is_safe_git_rev(rev) {
            return None;
        }
        let commit_rev = format!("{rev}^{{commit}}");
        let mut spec = kayo_process::ProcessSpec::new("git")
            .args([
                "rev-parse",
                "--verify",
                "--quiet",
                "--short",
                "--end-of-options",
                commit_rev.as_str(),
            ])
            .timeout(std::time::Duration::from_secs(15));
        if let Some(root) = repo_root {
            spec = spec.current_dir(root);
        }
        let out = kayo_process::run(&spec).ok()?;
        if !out.success() {
            return None;
        }
        let s = String::from_utf8(out.stdout).ok()?;
        let trimmed = s.trim();
        is_valid_commit_sha(trimmed).then(|| trimmed.to_owned())
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (rev, repo_root);
        None
    }
}

/// Read the current git `user.name` if configured.
#[must_use]
pub fn git_user_name(repo_root: Option<&Path>) -> Option<String> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut spec = kayo_process::ProcessSpec::new("git")
            .args(["config", "user.name"])
            .timeout(std::time::Duration::from_secs(15));
        if let Some(root) = repo_root {
            spec = spec.current_dir(root);
        }
        let out = kayo_process::run(&spec).ok()?;
        if !out.success() {
            return None;
        }
        let s = String::from_utf8(out.stdout).ok()?;
        let trimmed = s.trim();
        if trimmed.is_empty() {
            None
        } else {
            Some(trimmed.to_owned())
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = repo_root;
        None
    }
}

/// Read the historical contents of `abs_path` at git revision `rev`, if it existed.
#[must_use]
pub fn git_show_at_rev(rev: &str, abs_path: &Path, repo_root: Option<&Path>) -> Option<String> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        if !is_valid_commit_sha(rev) {
            return None;
        }
        let root = repo_root?;
        let canon_root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        let canon_file = std::fs::canonicalize(abs_path).unwrap_or_else(|_| abs_path.to_path_buf());
        let rel = canon_file.strip_prefix(&canon_root).ok()?;
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        let spec = format!("{rev}:{rel_str}");
        let out = kayo_process::run(
            &kayo_process::ProcessSpec::new("git")
                .args(["show", "--end-of-options", spec.as_str()])
                .current_dir(&canon_root)
                .timeout(std::time::Duration::from_secs(15)),
        )
        .ok()?;
        if !out.success() {
            return None;
        }
        String::from_utf8(out.stdout).ok()
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (rev, abs_path, repo_root);
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiffOp {
    Ctx(usize, usize),
    Del(usize),
    Add(usize),
}

/// Pure-Rust unified diff generator (LCS on line slices with `context` lines around hunks).
/// Returns `(added_lines, removed_lines, unified_diff_text)`.
#[must_use]
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "self-contained LCS unified diff implementation"
)]
pub fn unified_diff(
    old_text: &str,
    new_text: &str,
    old_label: &str,
    new_label: &str,
    context: usize,
) -> (usize, usize, String) {
    let a: Vec<&str> = old_text.lines().collect();
    let b: Vec<&str> = new_text.lines().collect();
    let n = a.len();
    let m = b.len();

    // Trim shared prefix/suffix so LCS table stays tiny even for large specs
    let mut prefix = 0usize;
    while prefix < n && prefix < m && a[prefix] == b[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while suffix < (n - prefix)
        && suffix < (m - prefix)
        && a[n - 1 - suffix] == b[m - 1 - suffix]
    {
        suffix += 1;
    }

    let mid_a = &a[prefix..n - suffix];
    let mid_b = &b[prefix..m - suffix];
    let ma = mid_a.len();
    let mb = mid_b.len();

    let mut ops = Vec::with_capacity(n + m);
    for i in 0..prefix {
        ops.push(DiffOp::Ctx(i, i));
    }

    // Fall back to whole-middle replace if middle exceeds ~4000x4000 to keep memory bounded
    if ma.saturating_mul(mb) > 4_000_000 {
        for i in 0..ma {
            ops.push(DiffOp::Del(prefix + i));
        }
        for j in 0..mb {
            ops.push(DiffOp::Add(prefix + j));
        }
    } else {
        let cols = mb + 1;
        let mut dp = vec![0u32; (ma + 1) * cols];
        for i in (0..ma).rev() {
            for j in (0..mb).rev() {
                dp[i * cols + j] = if mid_a[i] == mid_b[j] {
                    dp[(i + 1) * cols + (j + 1)] + 1
                } else {
                    dp[(i + 1) * cols + j].max(dp[i * cols + (j + 1)])
                };
            }
        }
        let (mut i, mut j) = (0usize, 0usize);
        while i < ma && j < mb {
            if mid_a[i] == mid_b[j] {
                ops.push(DiffOp::Ctx(prefix + i, prefix + j));
                i += 1;
                j += 1;
            } else if dp[(i + 1) * cols + j] >= dp[i * cols + (j + 1)] {
                ops.push(DiffOp::Del(prefix + i));
                i += 1;
            } else {
                ops.push(DiffOp::Add(prefix + j));
                j += 1;
            }
        }
        while i < ma {
            ops.push(DiffOp::Del(prefix + i));
            i += 1;
        }
        while j < mb {
            ops.push(DiffOp::Add(prefix + j));
            j += 1;
        }
    }

    for k in 0..suffix {
        ops.push(DiffOp::Ctx(n - suffix + k, m - suffix + k));
    }

    let added = ops.iter().filter(|o| matches!(o, DiffOp::Add(_))).count();
    let removed = ops.iter().filter(|o| matches!(o, DiffOp::Del(_))).count();

    if added == 0 && removed == 0 {
        return (0, 0, String::new());
    }

    // Group non-Ctx runs into hunks with `context` surrounding lines
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    for (idx, op) in ops.iter().enumerate() {
        if !matches!(op, DiffOp::Ctx(_, _)) {
            let start = idx.saturating_sub(context);
            let end = (idx + context + 1).min(ops.len());
            if let Some(last) = ranges.last_mut()
                && start <= last.1
            {
                last.1 = last.1.max(end);
            } else {
                ranges.push((start, end));
            }
        }
    }

    let mut out = String::new();
    let _ = writeln!(out, "--- {old_label}\n+++ {new_label}");
    for (start, end) in ranges {
        let slice = &ops[start..end];
        let old_start = slice
            .iter()
            .find_map(|o| match *o {
                DiffOp::Ctx(i, _) | DiffOp::Del(i) => Some(i + 1),
                DiffOp::Add(_) => None,
            })
            .unwrap_or(1);
        let new_start = slice
            .iter()
            .find_map(|o| match *o {
                DiffOp::Ctx(_, j) | DiffOp::Add(j) => Some(j + 1),
                DiffOp::Del(_) => None,
            })
            .unwrap_or(1);
        let old_count = slice
            .iter()
            .filter(|o| matches!(o, DiffOp::Ctx(_, _) | DiffOp::Del(_)))
            .count();
        let new_count = slice
            .iter()
            .filter(|o| matches!(o, DiffOp::Ctx(_, _) | DiffOp::Add(_)))
            .count();
        let _ = writeln!(out, "@@ -{old_start},{old_count} +{new_start},{new_count} @@");
        for op in slice {
            match *op {
                DiffOp::Ctx(i, _) => {
                    out.push(' ');
                    out.push_str(a[i]);
                    out.push('\n');
                }
                DiffOp::Del(i) => {
                    out.push('-');
                    out.push_str(a[i]);
                    out.push('\n');
                }
                DiffOp::Add(j) => {
                    out.push('+');
                    out.push_str(b[j]);
                    out.push('\n');
                }
            }
        }
    }
    (added, removed, out)
}

fn case_at_rev(id: &str, rev: &str, path: &Path, root: Option<&Path>) -> Option<String> {
    let source = git_show_at_rev(rev, path, root)?;
    let Some(name) = id.strip_prefix("spec::") else {
        return Some(source);
    };
    test_span_text(&source, name)
}

pub(crate) fn multi_file_text(
    base: &Path,
    root: &Path,
    sources: &BTreeMap<std::path::PathBuf, String>,
) -> String {
    let mut out = format!(
        "// entry {}\n",
        root.strip_prefix(base).unwrap_or(root).display()
    );
    for (path, source) in sources {
        let _ = writeln!(
            out,
            "// file {} ({} bytes)",
            path.strip_prefix(base).unwrap_or(path).display(),
            source.len()
        );
        out.push_str(source);
        out.push('\n');
    }
    out
}

/// Hash the same sorted, length-delimited source bundle displayed on a review card.
#[must_use]
pub fn blake3_multi_file(
    base: &Path,
    root: &Path,
    sources: &BTreeMap<std::path::PathBuf, String>,
) -> String {
    blake3_hex(&multi_file_text(base, root, sources))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn review_v2_outcome_binding_invalidates_signoff_when_input_bytes_unchanged() {
        let mut ledger = ReviewLedger::default();
        let src = "fn f(x: Int) -> Int { x + 1 }\ntest t { f(2) }\n".to_owned();
        let cases = vec![("c1".to_owned(), PathBuf::from("c1.kayo"), src.clone())];
        let mut outcomes = BTreeMap::new();
        outcomes.insert("c1".to_owned(), "finished:int(3)".to_owned());

        approve_entries_with_outcomes(
            &mut ledger,
            &cases,
            &outcomes,
            None,
            Some("abc1234"),
            Some("tester"),
            None,
        );
        assert!(ledger.cases["c1"].semantic_blake3.is_some());
        assert!(ledger.cases["c1"].outcome_blake3.is_some());

        // Same bytes + same outcome => Approved.
        let ok = reconcile_case_with_outcome(
            "c1",
            Path::new("c1.kayo"),
            &src,
            Some("finished:int(3)"),
            &ledger,
            None,
        );
        assert_eq!(ok.status, CaseReviewStatus::Approved);
        assert!(!ok.outcome_drifted);

        // Same bytes + DIFFERENT outcome => Changed + outcome_drifted!
        let drifted = reconcile_case_with_outcome(
            "c1",
            Path::new("c1.kayo"),
            &src,
            Some("finished:int(4)"),
            &ledger,
            None,
        );
        assert_eq!(drifted.status, CaseReviewStatus::Changed);
        assert!(drifted.outcome_drifted);
    }

    #[test]
    fn commit_and_rev_validation_rejects_option_injection() {
        assert!(is_valid_commit_sha("abc1234"));
        assert!(is_valid_commit_sha(&"f".repeat(64)));
        assert!(!is_valid_commit_sha("abc123"));
        assert!(!is_valid_commit_sha(&"f".repeat(65)));
        assert!(!is_valid_commit_sha("--output=/tmp/pwned"));
        assert!(!is_valid_commit_sha("ABC1234"));
        assert!(!is_valid_commit_sha("-abc1234"));
        assert!(is_safe_git_rev("HEAD~3"));
        assert!(is_safe_git_rev("1f507f0a"));
        assert!(!is_safe_git_rev("--output=/tmp/pwned"));
        assert!(!is_safe_git_rev("HEAD:secret"));
        assert!(!is_safe_git_rev("a b"));
        assert!(!is_safe_git_rev(""));
        let root = std::env::temp_dir();
        let root = Some(root.as_path());
        assert!(git_show_at_rev("--output=/tmp/pwned", Path::new("x.kayo"), root).is_none());
        assert!(git_rev_short("--output=/tmp/pwned", root).is_none());
    }

    #[test]
    fn case_id_validation_rejects_shell_metacharacters() {
        for ok in ["01-sample", "spec::t", "mod/a.wast#3:assert", "x_y.z"] {
            assert!(validate_case_id(ok).is_ok(), "{ok}");
        }
        for bad in ["", "-x", "a;b", "a b", "$(id)", "a`b`", "a\nb", "a'b", "a|b"] {
            assert!(validate_case_id(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn confined_paths_reject_absolute_traversal_and_escaping_symlinks() {
        let dir = std::env::temp_dir().join(format!("kayo-review-confine-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let base = dir.join("base");
        std::fs::create_dir_all(base.join("sub")).expect("mkdir");
        std::fs::write(base.join("sub/a.kayo"), "test a { 1 }\n").expect("write");
        std::fs::write(dir.join("outside.kayo"), "test o { 1 }\n").expect("write");

        let ok = resolve_confined_path(&base, Path::new("sub/a.kayo")).expect("inside");
        assert_eq!(ok, base.join("sub/a.kayo"));
        assert!(resolve_confined_path(&base, Path::new("../outside.kayo")).is_err());
        assert!(resolve_confined_path(&base, Path::new("sub/../../outside.kayo")).is_err());
        assert!(resolve_confined_path(&base, &dir.join("outside.kayo")).is_err());
        assert!(resolve_confined_path(&base, Path::new("")).is_err());
        assert!(resolve_confined_path(&base, Path::new("missing.kayo")).is_err());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(dir.join("outside.kayo"), base.join("link.kayo"))
                .expect("symlink");
            assert!(resolve_confined_path(&base, Path::new("link.kayo")).is_err());
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn multi_file_semantic_digest_binds_items_to_their_files() {
        let base = Path::new("/corpus");
        let root = base.join("a.kayo");
        let f = "fn f(x: Int) -> Int { x + 1 }\n";
        let g = "fn g(x: Int) -> Int { x }\n";
        let t = "test t { f(2) }\n";
        let bundle = |a: String, b: String| {
            let mut m = BTreeMap::new();
            m.insert(base.join("a.kayo"), a);
            m.insert(base.join("b.kayo"), b);
            multi_file_text(base, &root, &m)
        };
        let original = bundle(format!("{f}{g}"), t.to_owned());
        let moved = bundle(f.to_owned(), format!("{g}{t}"));
        let reformatted = bundle(
            format!("fn f(x: Int) -> Int {{\n    x + 1\n}}\n{g}"),
            t.to_owned(),
        );
        let sem = semantic_blake3(&original).expect("parseable bundle");
        assert_ne!(semantic_blake3(&moved).expect("parseable"), sem);
        assert_eq!(semantic_blake3(&reformatted).expect("parseable"), sem);

        let mut ledger = ReviewLedger::default();
        let cases = vec![("m".to_owned(), root.clone(), original)];
        approve_entries(&mut ledger, &cases, None, None, None, None);
        let info = reconcile_case("m", &root, &moved, &ledger, None);
        assert_eq!(info.status, CaseReviewStatus::Changed);
        let info = reconcile_case("m", &root, &reformatted, &ledger, None);
        assert_eq!(info.status, CaseReviewStatus::FormattingOnly);
    }

    #[test]
    fn review_v2_detects_orphans_saves_atomically_and_reads_v1_ledgers() {
        let dir = std::env::temp_dir().join(format!("kayo-review-ledger-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let path = dir.join("REVIEW.toml");

        let mut ledger = ReviewLedger::default();
        let cases = vec![
            ("keep".to_owned(), PathBuf::from("keep.kayo"), "test a { 1 }\n".to_owned()),
            ("deleted".to_owned(), PathBuf::from("del.kayo"), "test b { 2 }\n".to_owned()),
        ];
        approve_entries(&mut ledger, &cases, None, None, None, None);

        let active = BTreeSet::from(["keep".to_owned()]);
        assert_eq!(ledger.orphan_ids(&active), vec!["deleted".to_owned()]);

        save_review_ledger(&path, &ledger).expect("atomic save");
        let loaded = load_review_ledger(&path).expect("reload");
        assert_eq!(loaded.schema, REVIEW_SCHEMA_VERSION);
        assert_eq!(loaded.cases, ledger.cases);

        // Verify no stray temp files were left behind.
        let entries: Vec<_> = std::fs::read_dir(&dir)
            .expect("readdir")
            .filter_map(Result::ok)
            .collect();
        assert_eq!(entries.len(), 1);

        // Legacy v1 ledger is rejected (schema v2 required).
        let v1 = r#"
schema = 1
[cases.legacy]
blake3 = "deadbeef"
status = "approved"
"#;
        std::fs::write(&path, v1).expect("write v1");
        assert!(load_review_ledger(&path).is_err());

        // Future unsupported schema is rejected.
        std::fs::write(&path, "schema = 99\n").expect("write v99");
        assert!(load_review_ledger(&path).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn ledger_io_is_fail_closed() {
        let dir = tempfile::tempdir().expect("tempdir");
        let missing = dir.path().join("REVIEW.toml");
        assert_eq!(
            load_review_ledger(&missing).expect("absent ledger").cases,
            ReviewLedger::default().cases
        );

        let unreadable = dir.path().join("dir-ledger");
        std::fs::create_dir(&unreadable).expect("mkdir");
        assert!(load_review_ledger(&unreadable).is_err());
        assert!(save_review_ledger(&unreadable, &ReviewLedger::default()).is_err());

        let nested = dir.path().join("a/b/REVIEW.toml");
        save_review_ledger(&nested, &ReviewLedger::default()).expect("creates parents");
        assert!(load_review_ledger(&nested).is_ok());

        #[cfg(unix)]
        {
            let target = dir.path().join("target.toml");
            std::fs::write(&target, "keep").expect("write");
            let link = dir.path().join("link.toml");
            std::os::unix::fs::symlink(&target, &link).expect("symlink");
            assert!(save_review_ledger(&link, &ReviewLedger::default()).is_err());
            assert_eq!(std::fs::read_to_string(&target).expect("read"), "keep");
        }
    }

    #[test]
    fn reapproval_without_an_observed_outcome_keeps_the_outcome_binding() {
        let mut ledger = ReviewLedger::default();
        let cases = vec![(
            "c1".to_owned(),
            PathBuf::from("c1.kayo"),
            "test t { 1 }\n".to_owned(),
        )];
        let outcomes = BTreeMap::from([("c1".to_owned(), "finished:int(1)".to_owned())]);
        approve_entries_with_outcomes(&mut ledger, &cases, &outcomes, None, None, None, None);
        let bound = ledger.cases["c1"].outcome_blake3.clone();
        assert!(bound.is_some());
        approve_entries_with_outcomes(
            &mut ledger,
            &cases,
            &BTreeMap::new(),
            None,
            None,
            None,
            None,
        );
        assert_eq!(ledger.cases["c1"].outcome_blake3, bound);
    }

    #[test]
    fn kayo_test_case_source_propagates_read_errors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let entry = dir.path().join("a.kayo");
        std::fs::write(&entry, "test a { 1 }\n").expect("write");
        assert!(kayo_test_case_source(&entry, "a").is_ok());
        std::fs::create_dir(dir.path().join("b.kayo")).expect("mkdir");
        assert!(matches!(
            kayo_test_case_source(&entry, "missing"),
            Err(LangError::Io { context, .. }) if context.starts_with("read ")
        ));
        assert!(matches!(
            kayo_test_case_source(&dir.path().join("gone.kayo"), "a"),
            Err(LangError::Io { .. })
        ));
    }
}

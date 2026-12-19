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
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use crate::lang::LangError;
use crate::lang::hash::canon_surface_source;

/// Current `REVIEW.toml` schema version (raw + semantic + outcome binding).
pub const REVIEW_SCHEMA_VERSION: u32 = 2;

static ATOMIC_SAVE_SEQ: AtomicU64 = AtomicU64::new(0);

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

/// Compute lowercase hex BLAKE3 digest of raw content.
#[must_use]
pub fn blake3_hex(content: &str) -> String {
    blake3::hash(content.as_bytes()).to_hex().to_string()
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
    if !path.exists() {
        return Ok(ReviewLedger::default());
    }
    let text = std::fs::read_to_string(path)
        .map_err(|e| io_err(format!("read {}", path.display()), e.to_string()))?;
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

/// Persist `REVIEW.toml` atomically (write temp file + rename) in deterministic TOML order.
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

    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    if !parent.as_os_str().is_empty() && !parent.exists() {
        std::fs::create_dir_all(parent)
            .map_err(|e| io_err(format!("mkdir {}", parent.display()), e.to_string()))?;
    }
    let seq = ATOMIC_SAVE_SEQ.fetch_add(1, Ordering::Relaxed);
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("REVIEW.toml");
    let tmp_path = parent.join(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));

    std::fs::write(&tmp_path, payload.as_bytes())
        .map_err(|e| io_err(format!("write {}", tmp_path.display()), e.to_string()))?;
    if let Err(err) = std::fs::rename(&tmp_path, path) {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(io_err(
            format!("rename {} -> {}", tmp_path.display(), path.display()),
            err.to_string(),
        ));
    }
    Ok(())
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
        (Some(expected), Some(actual)) => expected != blake3_hex(actual),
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
            canon_surface_source(content)
                .is_ok_and(|cur_sem| cur_sem.to_string() == expected_sem)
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
        let semantic_blake3 = canon_surface_source(content).ok().map(|d| d.to_string());
        let outcome_blake3 = outcomes.get(id).map(|out| blake3_hex(out));
        ledger.cases.insert(
            id.clone(),
            ReviewEntry {
                blake3: blake3_hex(content),
                semantic_blake3,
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
    let resolved_rev = git_rev_short(rev, repo_root).unwrap_or_else(|| rev.to_owned());
    let mut seeded = 0usize;
    for (id, abs_path, _) in cases {
        if let Some(old_src) = case_at_rev(id, &resolved_rev, abs_path, repo_root) {
            let semantic_blake3 = canon_surface_source(&old_src).ok().map(|d| d.to_string());
            ledger.cases.insert(
                id.clone(),
                ReviewEntry {
                    blake3: blake3_hex(&old_src),
                    semantic_blake3,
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
    let Some((_, _, content)) = cases.iter().find(|(cid, _, _)| cid == id) else {
        return Err(io_err("waive_entry", format!("unknown corpus case `{id}`")));
    };
    let semantic_blake3 = canon_surface_source(content).ok().map(|d| d.to_string());
    ledger.cases.insert(
        id.to_owned(),
        ReviewEntry {
            blake3: blake3_hex(content),
            semantic_blake3,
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
        let mut spec = kayo_process::ProcessSpec::new("git")
            .args(["rev-parse", "--short", rev])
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
        let root = repo_root?;
        let canon_root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        let canon_file = std::fs::canonicalize(abs_path).unwrap_or_else(|_| abs_path.to_path_buf());
        let rel = canon_file.strip_prefix(&canon_root).ok()?;
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        let spec = format!("{rev}:{rel_str}");
        let out = kayo_process::run(
            &kayo_process::ProcessSpec::new("git")
                .args(["show", &spec])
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
    let program = crate::lang::parser::parse_program(&source).ok()?;
    let test = program.tests.iter().find(|test| test.name == name)?;
    source
        .get(test.span.start..test.span.end)
        .map(str::to_owned)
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
}

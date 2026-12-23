//! Corpus command orchestration and report rendering for `kayo` CLI subcommands.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use kayo_cas_core::fs::{Durability, Perms, ReplaceSpec, atomic_replace};
use kayo_check::CheckError;
use kayo_kore::{KoreError, digest_bytes, parse_definition};
use serde::Serialize;
use thiserror::Error;

use crate::boundary_index::{
    BoundaryDiff, BoundaryIndexOptions, BoundarySnapshot, RuledReason, compute_boundary_snapshot,
    diff_boundary_snapshots,
};
use crate::census::{DirectoryCensusEntry, DirectoryKoreCensus, extract_kore_census_str};
use crate::control_gen::{
    ControlGenOptions, ControlGenReport, regenerate_control_expect_files_with_options,
};
use crate::end_coherence::{CoherencePolicy, CorpusCoherenceReport, check_corpus_coherence};
use crate::ruling_index::{
    CatalogueFault, CatalogueValidationReport, CitationCheckInputs, CitationCheckReport,
    CitationCheckStats, CitationViolation, RulingCatalogue, RulingDigestSnapshot,
    RulingIndexError, RulingIndexOptions, SpecCompileTarget, StaleEvidenceReport,
    StampVerificationReport, check_citations, collect_definition_labels, detect_stale_evidence,
    load_and_validate_catalogue, verify_stamps_against_catalogue,
};
use crate::transforms::{KoreTransform, all_kore_transforms, apply_kore_transform_text};

/// Errors returned by KORE-in-K corpus command operations.
#[derive(Debug, Error)]
pub enum CorpusCommandError {
    /// Filesystem or stream I/O error.
    #[error("I/O error: {0}")]
    Io(#[from] io::Error),
    /// JSON encoding or decoding error.
    #[error("JSON error: {0}")]
    Json(#[from] serde_json::Error),
    /// KORE parsing, printing, or validation error.
    #[error("KORE error: {0}")]
    Kore(#[from] Box<KoreError>),
    /// Corpus checking, CAS, or lockfile error.
    #[error("check error: {0}")]
    Check(#[from] Box<CheckError>),
    /// Ruling catalogue, citation, or digest error.
    #[error("ruling index error: {0}")]
    RulingIndex(#[from] Box<RulingIndexError>),
    /// Invalid command argument or configuration value.
    #[error("invalid argument: {0}")]
    InvalidArgument(String),
}

impl From<KoreError> for CorpusCommandError {
    fn from(err: KoreError) -> Self {
        Self::Kore(Box::new(err))
    }
}

/// Durably replaces `path` with `contents` through [`kayo_cas_core::fs::atomic_replace`]: an
/// exclusively created random sibling temp file, `fsync`, and `rename`, so readers and crashes
/// observe either the old or the new bytes, and a symlink at `path` is refused, never followed.
pub(crate) fn write_file_atomic(path: &Path, contents: &[u8]) -> io::Result<()> {
    let spec = ReplaceSpec::new(path)
        .with_perms(Perms::Default)
        .with_durability(Durability::Durable);
    atomic_replace(spec, contents).map(drop)
}

impl From<CheckError> for CorpusCommandError {
    fn from(err: CheckError) -> Self {
        Self::Check(Box::new(err))
    }
}

impl From<RulingIndexError> for CorpusCommandError {
    fn from(err: RulingIndexError) -> Self {
        Self::RulingIndex(Box::new(err))
    }
}

fn duration_millis_u64(duration: Duration) -> u64 {
    u64::try_from(duration.as_millis()).unwrap_or(u64::MAX)
}

// =================================================================================================
// `kayo kore transform`
// =================================================================================================

#[derive(Debug, Serialize)]
struct KoreTransformEntryReport {
    transform: String,
    seed: u64,
    changed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    summary: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    digest: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    kore_text: Option<String>,
}

#[derive(Debug, Serialize)]
struct KoreTransformCommandReport {
    action: &'static str,
    file: PathBuf,
    requested_transform: String,
    seed: u64,
    original_digest: String,
    changed_count: usize,
    noop_count: usize,
    elapsed_ms: u64,
    transforms: Vec<KoreTransformEntryReport>,
}

/// Executes `kayo kore transform <file.kore> [--transform <name>] [--seed <u64>]`.
///
/// # Errors
/// Returns [`CorpusCommandError`] if `file` cannot be read, `transform` is unknown, or KORE parsing fails.
pub fn run_kore_transform(
    file: &Path,
    transform: &str,
    seed: u64,
    json_output: bool,
) -> Result<String, CorpusCommandError> {
    let started = Instant::now();
    let source = fs::read_to_string(file)?;
    let original_digest = digest_bytes(source.as_bytes()).to_string();

    let selected: Vec<KoreTransform> = if transform == "all" {
        all_kore_transforms().to_vec()
    } else if let Some(parsed) = KoreTransform::parse(transform) {
        vec![parsed]
    } else {
        return Err(CorpusCommandError::InvalidArgument(format!(
            "unknown KORE transform `{transform}` (expected one of: reprint, alpha-rename, reorder-sentences, reorder-ac, reorder-associative-commutative, insert-irrelevant-axiom, commute-symmetric-predicates, commute-predicates, duplicate-operand, alpha-equal-copy, reassociate, inert-attribute, insert-unused-declarations, rename-sorts, all)"
        )));
    };

    let mut items = Vec::with_capacity(selected.len());
    let mut changed_count = 0_usize;
    let mut noop_count = 0_usize;

    for kind in selected {
        if let Some(transformed) = apply_kore_transform_text(&source, kind, seed)? {
            changed_count += 1;
            let digest = digest_bytes(transformed.kore_text.as_bytes()).to_string();
            items.push(KoreTransformEntryReport {
                transform: transformed.transform.as_str().to_owned(),
                seed: transformed.seed,
                changed: true,
                summary: Some(transformed.summary),
                digest: Some(digest),
                kore_text: Some(transformed.kore_text),
            });
        } else {
            noop_count += 1;
            items.push(KoreTransformEntryReport {
                transform: kind.as_str().to_owned(),
                seed,
                changed: false,
                summary: None,
                digest: None,
                kore_text: None,
            });
        }
    }

    let report = KoreTransformCommandReport {
        action: "transform",
        file: file.to_path_buf(),
        requested_transform: transform.to_owned(),
        seed,
        original_digest,
        changed_count,
        noop_count,
        elapsed_ms: duration_millis_u64(started.elapsed()),
        transforms: items,
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    if transform != "all"
        && let [single] = report.transforms.as_slice()
        && let Some(text) = &single.kore_text
    {
        let mut out = text.clone();
        if !out.ends_with('\n') {
            out.push('\n');
        }
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "kore transform {} (seed={}, changed={}, noop={}, elapsed_ms={})",
        report.file.display(),
        report.seed,
        report.changed_count,
        report.noop_count,
        report.elapsed_ms,
    );
    for item in &report.transforms {
        if item.changed {
            let _ = writeln!(
                out,
                "  {}: changed ({}) digest={}",
                item.transform,
                item.summary.as_deref().unwrap_or(""),
                item.digest.as_deref().unwrap_or(""),
            );
        } else {
            let _ = writeln!(out, "  {}: no-op", item.transform);
        }
    }
    Ok(out)
}

// =================================================================================================
// `kayo kore census`
// =================================================================================================

fn should_skip_census_dir(name: &str) -> bool {
    name.starts_with('.') || name == "target" || name == "cases"
}

fn should_include_census_file(path: &Path) -> bool {
    let Some(file_name) = path.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    if file_name.eq_ignore_ascii_case("start.kore") || file_name.eq_ignore_ascii_case("pgm.kore") {
        return false;
    }
    path.extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
}

fn collect_definition_kore_files(root: &Path) -> Result<Vec<(String, PathBuf)>, CorpusCommandError> {
    let mut stack = vec![root.to_path_buf()];
    let mut files = Vec::new();
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<PathBuf> = fs::read_dir(&dir)?
            .map(|entry| entry.map(|e| e.path()))
            .collect::<Result<Vec<_>, _>>()?;
        entries.sort();
        for path in entries {
            let file_type = fs::symlink_metadata(&path)?.file_type();
            if file_type.is_symlink() {
                continue;
            }
            if file_type.is_dir() {
                let skip = path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(should_skip_census_dir);
                if !skip {
                    stack.push(path);
                }
            } else if file_type.is_file() && should_include_census_file(&path) {
                let rel = path
                    .strip_prefix(root)
                    .unwrap_or(&path)
                    .to_string_lossy()
                    .replace('\\', "/");
                files.push((rel, path));
            }
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(files)
}

fn run_kore_census_dir(
    root: &Path,
    start: Option<&Path>,
    main_module: Option<&str>,
    json_output: bool,
) -> Result<String, CorpusCommandError> {
    if start.is_some() {
        return Err(CorpusCommandError::InvalidArgument(
            "--start is only supported for single-file census, not directory walks".to_owned(),
        ));
    }
    let collected = collect_definition_kore_files(root)?;
    let mut entries = Vec::with_capacity(collected.len());
    for (rel_path, abs_path) in collected {
        match fs::read_to_string(&abs_path) {
            Ok(source) => match extract_kore_census_str(&source, None, main_module) {
                Ok(census) => entries.push(DirectoryCensusEntry {
                    path: rel_path,
                    census: Some(census),
                    parse_error: None,
                }),
                Err(err) => entries.push(DirectoryCensusEntry {
                    path: rel_path,
                    census: None,
                    parse_error: Some(err.to_string()),
                }),
            },
            Err(err) => entries.push(DirectoryCensusEntry {
                path: rel_path,
                census: None,
                parse_error: Some(err.to_string()),
            }),
        }
    }

    let report = DirectoryKoreCensus::from_entries(root.display().to_string(), entries);
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok(out);
    }

    let agg = &report.aggregate;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "kore census {}: files_scanned={}, parsed={}, parse_errors={}, grammar_tags={}, sentence_kinds={}, structure={}, attributes={}, attribute_forms={}, non_declared_attribute_forms={}, hooks={}, repairs={}, declared_sorts={}, applied_symbols={}",
        report.root,
        report.files_scanned,
        report.parsed_files,
        report.parse_errors,
        agg.grammar_tags.len(),
        agg.sentence_kinds.len(),
        agg.structure.len(),
        agg.attributes.len(),
        agg.attribute_forms.len(),
        agg.non_declared_attribute_forms.len(),
        agg.hooks.len(),
        agg.repairs.len(),
        agg.declared_sorts.len(),
        agg.applied_symbols.len(),
    );
    if !agg.hooks.is_empty() {
        let hooks: Vec<&str> = agg.hooks.iter().map(String::as_str).collect();
        let _ = writeln!(out, "  hooks: {}", hooks.join(", "));
    }
    if !agg.repairs.is_empty() {
        let repairs: Vec<&str> = agg.repairs.iter().map(String::as_str).collect();
        let _ = writeln!(out, "  repairs: {}", repairs.join(", "));
    }
    if !agg.attribute_forms.is_empty() {
        let forms: Vec<&str> = agg.attribute_forms.iter().map(String::as_str).collect();
        let _ = writeln!(
            out,
            "  attribute_forms ({}): {}",
            forms.len(),
            forms.join(", ")
        );
    }
    if !report.non_declared_attribute_files.is_empty() {
        let _ = writeln!(
            out,
            "  non_declared_attribute_forms ({}):",
            report.non_declared_attribute_files.len()
        );
        for (form, paths) in &report.non_declared_attribute_files {
            let _ = writeln!(out, "    {form} ({}): {}", paths.len(), paths.join(", "));
        }
    }
    if report.parse_errors > 0 {
        let _ = writeln!(out, "  parse_errors ({}):", report.parse_errors);
        for entry in &report.files {
            if let Some(err) = &entry.parse_error {
                let _ = writeln!(out, "    {}: {err}", entry.path);
            }
        }
    }
    Ok(out)
}

/// Executes `kayo kore census <file-or-dir> [--start <start.kore>] [--main-module <NAME>]`.
///
/// # Errors
/// Returns [`CorpusCommandError`] if `file` or `start` cannot be read or single-file KORE parsing fails.
pub fn run_kore_census(
    file: &Path,
    start: Option<&Path>,
    main_module: Option<&str>,
    json_output: bool,
) -> Result<String, CorpusCommandError> {
    if file.is_dir() {
        return run_kore_census_dir(file, start, main_module, json_output);
    }
    let source = fs::read_to_string(file)?;
    let start_source = start.map(fs::read_to_string).transpose()?;
    let census = extract_kore_census_str(&source, start_source.as_deref(), main_module)?;

    if json_output {
        let mut out = serde_json::to_string_pretty(&census)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "kore census {}: grammar_tags={}, sentence_kinds={}, structure={}, attributes={}, hooks={}, repairs={}, declared_sorts={}, applied_symbols={}",
        file.display(),
        census.grammar_tags.len(),
        census.sentence_kinds.len(),
        census.structure.len(),
        census.attributes.len(),
        census.hooks.len(),
        census.repairs.len(),
        census.declared_sorts.len(),
        census.applied_symbols.len(),
    );
    if !census.hooks.is_empty() {
        let hooks: Vec<&str> = census.hooks.iter().map(String::as_str).collect();
        let _ = writeln!(out, "  hooks: {}", hooks.join(", "));
    }
    if !census.repairs.is_empty() {
        let repairs: Vec<&str> = census.repairs.iter().map(String::as_str).collect();
        let _ = writeln!(out, "  repairs: {}", repairs.join(", "));
    }
    Ok(out)
}


/// Command-line arguments for `kayo kore corpus-boundary`.
#[derive(Clone, Debug)]
pub struct BoundaryCommandOptions {
    /// Root directory of the KORE semantics corpus.
    pub corpus_root: PathBuf,
    /// Optional content-addressed cache directory for per-program boundary evaluations.
    pub cas_dir: Option<PathBuf>,
    /// Optional output path to write the computed boundary snapshot (JSON, or TOML if `.toml`).
    pub write_snapshot: Option<PathBuf>,
    /// Optional previous boundary snapshot path (JSON or TOML) to diff against.
    pub diff_against: Option<PathBuf>,
    /// Text entry directory name under `texts/` excluded from boundary indexing (repeatable).
    pub exclude_texts: Vec<String>,
    /// Ticket identifier marking an inadmissible reading block to skip.
    pub inadmissible_ticket: String,
    /// Exclude committed `cases/` programs from the derived boundary snapshot.
    pub no_cases: bool,
    /// Exit non-zero when `--diff-against` detects any verdict, owed, or ruled change.
    pub fail_on_change: bool,
}

#[derive(Debug, Serialize)]
struct BoundaryCommandReport {
    corpus_root: String,
    total_entries: usize,
    inside: usize,
    outside: usize,
    unjudged: usize,
    owed_count: usize,
    ruled_count: usize,
    ruled_proof_backed_no_model: usize,
    ruled_ticket_value: usize,
    elapsed_ms: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    written_snapshot: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    diff: Option<BoundaryDiff>,
    #[serde(skip_serializing_if = "Option::is_none")]
    diff_empty: Option<bool>,
}

fn is_toml_path(path: &Path) -> bool {
    path.extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("toml"))
}

/// Executes `kayo kore corpus-boundary <corpus-root>`.
///
/// Returns `Ok((clean, rendered))` where `clean` is `false` only when `--fail-on-change` is set
/// and `--diff-against` detected at least one change.
///
/// # Errors
/// Returns [`CorpusCommandError`] on invalid flags, I/O failures, malformed corpus files, or snapshot errors.
pub fn run_boundary(args: &BoundaryCommandOptions, json_output: bool) -> Result<(bool, String), CorpusCommandError> {
    if args.fail_on_change && args.diff_against.is_none() {
        return Err(CorpusCommandError::InvalidArgument(
            "--fail-on-change requires --diff-against <prev.json>".to_owned(),
        ));
    }

    let started = Instant::now();
    let mut options = BoundaryIndexOptions::new(&args.corpus_root)
        .with_excluded_text_ids(args.exclude_texts.iter().cloned())
        .with_inadmissible_ticket(&args.inadmissible_ticket)
        .with_include_cases(!args.no_cases);
    if let Some(cas_dir) = &args.cas_dir {
        options = options.with_cas_dir(cas_dir);
    }

    let snapshot = compute_boundary_snapshot(&options)?;

    if let Some(out_path) = &args.write_snapshot {
        if is_toml_path(out_path) {
            snapshot.save_toml(out_path)?;
        } else {
            snapshot.save_json(out_path)?;
        }
    }

    let diff = match &args.diff_against {
        Some(prev_path) => {
            let prev = if is_toml_path(prev_path) {
                BoundarySnapshot::load_toml(prev_path)?
            } else {
                BoundarySnapshot::load_json(prev_path)?
            };
            Some(diff_boundary_snapshots(&prev, &snapshot))
        }
        None => None,
    };

    let (inside, outside, unjudged) = snapshot.verdict_counts();
    let (ruled_no_model, ruled_ticket_value) = snapshot.ruled_counts();
    let diff_empty = diff.as_ref().map(BoundaryDiff::is_empty);
    let clean = !(args.fail_on_change && diff_empty == Some(false));

    let report = BoundaryCommandReport {
        corpus_root: snapshot.corpus_root,
        total_entries: snapshot.entries.len(),
        inside,
        outside,
        unjudged,
        owed_count: snapshot.owed.len(),
        ruled_count: snapshot.ruled.len(),
        ruled_proof_backed_no_model: ruled_no_model,
        ruled_ticket_value,
        elapsed_ms: duration_millis_u64(started.elapsed()),
        written_snapshot: args.write_snapshot.clone(),
        diff,
        diff_empty,
    };

    Ok((clean, render_boundary_report(&report, json_output)?))
}

fn render_boundary_report(
    report: &BoundaryCommandReport,
    json_output: bool,
) -> Result<String, CorpusCommandError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "boundary {}: entries={} (inside={}, outside={}, unjudged={}), owed={}, ruled={} (p3={}, ticket-value={}), elapsed_ms={}",
        report.corpus_root,
        report.total_entries,
        report.inside,
        report.outside,
        report.unjudged,
        report.owed_count,
        report.ruled_count,
        report.ruled_proof_backed_no_model,
        report.ruled_ticket_value,
        report.elapsed_ms,
    );
    if let Some(written) = &report.written_snapshot {
        let _ = writeln!(out, "  wrote snapshot: {}", written.display());
    }
    if let Some(diff) = &report.diff {
        render_boundary_diff(&mut out, diff);
    }
    Ok(out)
}

fn render_boundary_diff(out: &mut String, diff: &BoundaryDiff) {
    if diff.is_empty() {
        let _ = writeln!(out, "  diff: no changes");
        return;
    }
    let _ = writeln!(
        out,
        "  diff: verdict_changes={}, owed (+{}/-{}), ruled (+{}/-{})",
        diff.verdict_changes.len(),
        diff.owed_added.len(),
        diff.owed_removed.len(),
        diff.ruled_added.len(),
        diff.ruled_removed.len(),
    );
    for entry in &diff.verdict_changes {
        let old_v = entry
            .old_verdict
            .map_or_else(|| "<absent>".to_owned(), |v| v.as_str().to_owned());
        let new_v = entry
            .new_verdict
            .map_or_else(|| "<removed>".to_owned(), |v| v.as_str().to_owned());
        let reason_note = entry.reasons.first().map_or_else(String::new, |r| {
            match &r.clause {
                Some(clause) => format!(" [clause={clause}, kind={}: {}]", r.kind, r.first),
                None => format!(" [kind={}: {}]", r.kind, r.first),
            }
        });
        let _ = writeln!(
            out,
            "    {} verdict: {} -> {}, owed: {} -> {}, ruled: {:?} -> {:?}{}",
            entry.id,
            old_v,
            new_v,
            entry.old_owed,
            entry.new_owed,
            entry.old_ruled.map(RuledReason::as_str),
            entry.new_ruled.map(RuledReason::as_str),
            reason_note,
        );
    }
    for doc in &diff.owed_added {
        let _ = writeln!(out, "    + owed: {doc}");
    }
    for doc in &diff.owed_removed {
        let _ = writeln!(out, "    - owed: {doc}");
    }
    for entry in &diff.ruled_added {
        let _ = writeln!(out, "    + ruled ({}): {}", entry.why, entry.program);
    }
    for entry in &diff.ruled_removed {
        let _ = writeln!(out, "    - ruled ({}): {}", entry.why, entry.program);
    }
}

// =================================================================================================
// `kayo kore coherence`
// =================================================================================================

/// Command-line arguments for `kayo kore coherence`.
#[derive(Clone, Debug)]
pub struct CoherenceCommandOptions {
    /// Root directory of the corpus containing `(native/)controls/*` and/or `malformed/*`.
    pub corpus_root: PathBuf,
    /// Optional policy file (`.toml` or `.json`) providing a [`CoherencePolicy`].
    pub policy: Option<PathBuf>,
    /// Optional explicit path to `READINGS.toml` (auto-detected when omitted).
    pub readings: Option<PathBuf>,
    /// Ruling ID required on every `refused` end when `module_absent = true`.
    pub module_absent_id: Option<String>,
    /// Exact entry string required in `undetermined = { entry = "..." }`.
    pub undetermined_id: Option<String>,
    /// Ticket name required in `unsupported = "..."` when readings are inadmissible.
    pub inadmissible_ticket: Option<String>,
    /// Ruling ID for unfixed constructor value counts.
    pub ctor_functional_id: Option<String>,
    /// Ruling ID for the `functional` attribute on counted symbols.
    pub functional_attr_id: Option<String>,
    /// Ruling ID for the `injective` attribute on counted symbols.
    pub injective_attr_id: Option<String>,
    /// Ruling ID for an applied rewrite rule blocking on an undefined right-hand side.
    pub applied_rule_blocks_id: Option<String>,
    /// Control ID exempt from counted-symbol openness failures (`ID` or `ID=REASON`, repeatable).
    pub exempt_controls: Vec<String>,
    /// Decided naming-only parameter mapping (`PARAM=READING`, repeatable).
    pub unnamed_naming_parameters: Vec<String>,
    /// Require naming-only held-start controls to use open IDs rather than exact strict plus `[default_end]`.
    pub naming_parts: bool,
    /// Treat written one-value stated-fact axioms as not fixing a symbol's value count.
    pub no_written_fixes: bool,
    /// Maximum number of IDs permitted in a no-model evidence record.
    pub max_no_model_evidence_ids: Option<usize>,
}

#[derive(Debug, Serialize)]
struct CoherenceCommandReport {
    #[serde(flatten)]
    report: CorpusCoherenceReport,
    elapsed_ms: u64,
}

fn load_coherence_policy(args: &CoherenceCommandOptions) -> Result<CoherencePolicy, CorpusCommandError> {
    let mut policy = match &args.policy {
        Some(path) => {
            let text = fs::read_to_string(path)?;
            if is_toml_path(path) {
                toml::from_str::<CoherencePolicy>(&text).map_err(|err| {
                    CorpusCommandError::InvalidArgument(format!(
                        "failed to parse coherence policy TOML `{}`: {err}",
                        path.display()
                    ))
                })?
            } else {
                serde_json::from_str::<CoherencePolicy>(&text).map_err(|err| {
                    CorpusCommandError::InvalidArgument(format!(
                        "failed to parse coherence policy JSON `{}`: {err}",
                        path.display()
                    ))
                })?
            }
        }
        None => CoherencePolicy::load_for_corpus(&args.corpus_root)?,
    };

    if let Some(id) = &args.module_absent_id {
        policy.module_absent_id = Some(id.clone());
    }
    if let Some(id) = &args.undetermined_id {
        policy.undetermined_id = Some(id.clone());
    }
    if let Some(ticket) = &args.inadmissible_ticket {
        policy.inadmissible_ticket = Some(ticket.clone());
    }
    if let Some(id) = &args.ctor_functional_id {
        policy.ctor_functional_id = Some(id.clone());
    }
    if let Some(id) = &args.functional_attr_id {
        policy.functional_attr_id = Some(id.clone());
    }
    if let Some(id) = &args.injective_attr_id {
        policy.injective_attr_id = Some(id.clone());
    }
    if let Some(id) = &args.applied_rule_blocks_id {
        policy.applied_rule_blocks_id = Some(id.clone());
    }
    for spec in &args.exempt_controls {
        let (id, reason) = match spec.split_once('=') {
            Some((id, reason)) => (id.trim(), reason.trim()),
            None => (spec.trim(), "exempt via CLI"),
        };
        if id.is_empty() {
            return Err(CorpusCommandError::InvalidArgument(format!(
                "invalid --exempt-control `{spec}`: control ID cannot be empty"
            )));
        }
        policy.exempt_controls.insert(
            id.to_owned(),
            if reason.is_empty() {
                "exempt via CLI".to_owned()
            } else {
                reason.to_owned()
            },
        );
    }
    for spec in &args.unnamed_naming_parameters {
        let Some((param, reading)) = spec.split_once('=') else {
            return Err(CorpusCommandError::InvalidArgument(format!(
                "invalid --unnamed-naming-parameter `{spec}`: expected `PARAM=READING`"
            )));
        };
        let param = param.trim();
        let reading = reading.trim();
        if param.is_empty() || reading.is_empty() {
            return Err(CorpusCommandError::InvalidArgument(format!(
                "invalid --unnamed-naming-parameter `{spec}`: parameter and reading must be non-empty"
            )));
        }
        policy
            .unnamed_naming_parameters
            .insert(param.to_owned(), reading.to_owned());
    }
    if args.naming_parts {
        policy.naming_parts = true;
    }
    if args.no_written_fixes {
        policy.written_fixes = false;
    }
    if let Some(limit) = args.max_no_model_evidence_ids {
        policy.max_no_model_evidence_ids = limit;
    }

    Ok(policy)
}

/// Executes `kayo kore coherence <corpus-root>`.
///
/// Returns `Ok((clean, rendered))` where `clean` is `true` iff zero documents had violations.
///
/// # Errors
/// Returns [`CorpusCommandError`] on invalid policy arguments, I/O errors, or malformed `READINGS.toml`.
pub fn run_coherence(args: &CoherenceCommandOptions, json_output: bool) -> Result<(bool, String), CorpusCommandError> {
    let started = Instant::now();
    let policy = load_coherence_policy(args)?;
    let report = check_corpus_coherence(&args.corpus_root, args.readings.as_deref(), &policy)?;
    let clean = report.is_clean();
    let cmd_report = CoherenceCommandReport {
        report,
        elapsed_ms: duration_millis_u64(started.elapsed()),
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&cmd_report)?;
        out.push('\n');
        return Ok((clean, out));
    }

    let r = &cmd_report.report;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "coherence {}: checked={} (controls={}, malformed={}), passed={}, failed={}, violations={}, elapsed_ms={}",
        r.corpus_root,
        r.total_checked,
        r.controls_checked,
        r.malformed_checked,
        r.passed,
        r.failed,
        r.total_violations,
        cmd_report.elapsed_ms,
    );
    if !r.violations_by_rule.is_empty() {
        let _ = writeln!(out, "  violations by rule:");
        for (rule, count) in &r.violations_by_rule {
            let _ = writeln!(out, "    {rule}: {count}");
        }
    }
    for doc in &r.failures {
        let _ = writeln!(out, "  {} {} ({}):", doc.kind, doc.id, doc.path);
        for violation in &doc.violations {
            let _ = writeln!(out, "    {violation}");
        }
    }

    Ok((clean, out))
}

// =================================================================================================
// `kayo kore rulings`
// =================================================================================================

/// Command-line arguments for `kayo kore rulings`.
#[derive(Clone, Debug)]
pub struct RulingsCommandOptions {
    /// Root directory of the ruling catalogue corpus (`cases/`, `texts/`, etc.).
    pub corpus_root: PathBuf,
    /// Citation prefix used by the catalogue and citing artefacts.
    pub citation_prefix: String,
    /// Directory of `.k` source files to scan for ruling citations (auto-detected when omitted).
    pub spec_dir: Option<PathBuf>,
    /// Entry `.k` specification file compiled on the fly to verify rule labels in `DEFAULTS.toml` / `STAMPS.toml`.
    pub spec: Option<PathBuf>,
    /// Main semantic module name paired with `--spec` (or used to qualify bare compiled rule labels).
    pub main_module: Option<String>,
    /// Optional syntax module name paired with `--spec`.
    pub syntax_module: Option<String>,
    /// Additional include directories searched for `requires` directives when compiling `--spec` (repeatable).
    pub include_dirs: Vec<PathBuf>,
    /// Pre-compiled textual `.kore` definition file used to verify rule labels without recompiling `--spec`.
    pub definition: Option<PathBuf>,
    /// Optional path to `open-points.toml` (auto-detected at `<corpus-root>/open-points.toml` if present).
    pub open_points: Option<PathBuf>,
    /// Optional path to a flow manifest (`FLOW.toml` / `kayo.toml`) for waiver checks (repeatable).
    pub flow_files: Vec<PathBuf>,
    /// Optional path to `MUTATIONS.toml` (auto-detected when omitted).
    pub mutations: Option<PathBuf>,
    /// Optional path to `PREMISES.toml` (auto-detected when omitted).
    pub premises: Option<PathBuf>,
    /// Optional path to `DEFAULTS.toml` (auto-detected when omitted).
    pub defaults: Option<PathBuf>,
    /// Optional path to `STAMPS.toml` (auto-detected when omitted).
    pub stamps: Option<PathBuf>,
    /// Optional expected `decided_by` authority string for default tables.
    pub expected_decided_by: Option<String>,
    /// Optional repository root used to verify source-code stamp paths and items.
    pub repo_root: Option<PathBuf>,
    /// Optional output path to write the current ruling digest snapshot JSON.
    pub write_digests: Option<PathBuf>,
    /// Optional previous ruling digest snapshot JSON to diff for stale citing artefacts.
    pub diff_digests: Option<PathBuf>,
    /// Fail with a non-zero exit code when stale evidence or stale stamps are detected.
    pub fail_on_stale: bool,
}

#[derive(Debug, Serialize)]
struct RulingsCatalogueSummary {
    citation_prefix: String,
    total_entries: usize,
    case_count: usize,
    text_count: usize,
    settled_count: usize,
    unsettled_count: usize,
    reading_ids: usize,
    registry_row_count: usize,
    fault_count: usize,
    faults: Vec<CatalogueFault>,
}

#[derive(Debug, Serialize)]
struct RulingsCommandReport {
    corpus_root: PathBuf,
    catalogue: RulingsCatalogueSummary,
    citation_stats: CitationCheckStats,
    indexed_citations: usize,
    citation_violation_count: usize,
    citation_violations: Vec<CitationViolation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stamps: Option<StampVerificationReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    written_digests: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stale_evidence: Option<StaleEvidenceReport>,
    clean: bool,
    elapsed_ms: u64,
}

fn collect_k_files_in_dir(dir: &Path) -> Result<Vec<PathBuf>, CorpusCommandError> {
    let mut files = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if path.is_file()
            && path
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("k"))
        {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

fn build_ruling_index_options(args: &RulingsCommandOptions) -> RulingIndexOptions {
    let open_points_path = args.open_points.clone().or_else(|| {
        let candidate = args.corpus_root.join("open-points.toml");
        candidate.is_file().then_some(candidate)
    });

    RulingIndexOptions {
        citation_prefix: args.citation_prefix.clone(),
        open_points_path,
        main_module: args.main_module.clone(),
        expected_decided_by: args.expected_decided_by.clone(),
        repo_root: args.repo_root.clone(),
        ..RulingIndexOptions::default()
    }
}

fn build_citation_inputs<'a>(
    args: &RulingsCommandOptions,
    precompiled_def: Option<&'a kayo_kore::Definition>,
) -> Result<CitationCheckInputs<'a>, CorpusCommandError> {
    let mut inputs = CitationCheckInputs::discover(&args.corpus_root)?;

    if let Some(spec_dir) = &args.spec_dir {
        inputs.k_source_files = collect_k_files_in_dir(spec_dir)?;
    } else if inputs.k_source_files.is_empty() && args.corpus_root.is_dir() {
        let root_k_files = collect_k_files_in_dir(&args.corpus_root)?;
        if !root_k_files.is_empty() {
            inputs.k_source_files = root_k_files;
        }
    }

    if !args.flow_files.is_empty() {
        inputs.waiver_files.clone_from(&args.flow_files);
    }
    if let Some(path) = &args.mutations {
        inputs.mutations_path = Some(path.clone());
    }
    if let Some(path) = &args.premises {
        inputs.premises_path = Some(path.clone());
    }
    if let Some(path) = &args.defaults {
        inputs.defaults_path = Some(path.clone());
    }
    if let Some(path) = &args.stamps {
        inputs.stamps_path = Some(path.clone());
    }

    inputs.compiled_definition = precompiled_def;
    if precompiled_def.is_none()
        && let Some(spec_file) = &args.spec
    {
        let main_module = args.main_module.clone().ok_or_else(|| {
            CorpusCommandError::InvalidArgument("--spec requires --main-module <NAME>".to_owned())
        })?;
        let mut include_dirs = args.include_dirs.clone();
        if let Some(parent) = spec_file.parent()
            && !parent.as_os_str().is_empty()
            && !include_dirs.iter().any(|d| d == parent)
        {
            include_dirs.push(parent.to_path_buf());
        }
        if !include_dirs.iter().any(|d| d == &args.corpus_root) {
            include_dirs.push(args.corpus_root.clone());
        }
        inputs.compile_target = Some(SpecCompileTarget {
            main_file: spec_file.clone(),
            main_module,
            syntax_module: args.syntax_module.clone(),
            include_dirs,
        });
    }

    Ok(inputs)
}

fn summarize_catalogue(cat_report: CatalogueValidationReport) -> (RulingsCatalogueSummary, RulingCatalogue) {
    let summary = RulingsCatalogueSummary {
        citation_prefix: cat_report.catalogue.citation_prefix.clone(),
        total_entries: cat_report.catalogue.entries.len(),
        case_count: cat_report.catalogue.case_count,
        text_count: cat_report.catalogue.text_count,
        settled_count: cat_report.catalogue.settled_count,
        unsettled_count: cat_report.catalogue.unsettled_count,
        reading_ids: cat_report.catalogue.reading_to_entry.len(),
        registry_row_count: cat_report.catalogue.registry_row_count,
        fault_count: cat_report.faults.len(),
        faults: cat_report.faults,
    };
    (summary, cat_report.catalogue)
}

/// Executes `kayo kore rulings <corpus-root>`.
///
/// Returns `Ok((clean, rendered))` where `clean` is `false` when any catalogue fault, citation,
/// premise, rule-label, or stamp violation is found, or when `--fail-on-stale` is set and stale
/// evidence or stale stamps are detected.
///
/// # Errors
/// Returns [`CorpusCommandError`] on invalid flags, I/O errors, TOML/JSON parse errors, or compilation errors.
pub fn run_rulings(args: &RulingsCommandOptions, json_output: bool) -> Result<(bool, String), CorpusCommandError> {
    if args.spec.is_some() && args.definition.is_some() {
        return Err(CorpusCommandError::InvalidArgument(
            "--spec and --definition cannot be combined".to_owned(),
        ));
    }
    if args.spec.is_some() && args.main_module.is_none() {
        return Err(CorpusCommandError::InvalidArgument(
            "--spec requires --main-module <NAME>".to_owned(),
        ));
    }

    let started = Instant::now();
    let options = build_ruling_index_options(args);
    let cat_report = load_and_validate_catalogue(&args.corpus_root, &options)?;
    let (catalogue_summary, catalogue) = summarize_catalogue(cat_report);

    let precompiled_def = match &args.definition {
        Some(def_path) => {
            let raw = fs::read_to_string(def_path)?;
            Some(parse_definition(&raw)?)
        }
        None => None,
    };

    let inputs = build_citation_inputs(args, precompiled_def.as_ref())?;
    let cite_report: CitationCheckReport = check_citations(&catalogue, &inputs, &options)?;

    let precompiled_labels = precompiled_def
        .as_ref()
        .map(|def| collect_definition_labels(def, args.main_module.as_deref()));

    let stamps_report = match &inputs.stamps_path {
        Some(stamps_path) => Some(verify_stamps_against_catalogue(
            stamps_path,
            &catalogue,
            &options,
            None,
            precompiled_labels.as_ref(),
        )?),
        None => None,
    };

    let current_snapshot = catalogue.snapshot();
    let prev_snapshot = match &args.diff_digests {
        Some(prev_path) => {
            let raw = fs::read_to_string(prev_path)?;
            Some(RulingDigestSnapshot::from_json_str(&raw)?)
        }
        None => None,
    };
    let stale_evidence = prev_snapshot
        .as_ref()
        .map(|prev| detect_stale_evidence(prev, &current_snapshot, &cite_report.index));

    if let Some(write_path) = &args.write_digests {
        let json = current_snapshot.to_json_pretty()?;
        write_file_atomic(write_path, json.as_bytes())?;
    }

    let catalogue_clean = catalogue_summary.fault_count == 0;
    let citations_clean = cite_report.is_clean();
    let stamps_struct_clean = stamps_report
        .as_ref()
        .is_none_or(|s| s.violations.is_empty());
    let stale_clean = if args.fail_on_stale {
        stale_evidence
            .as_ref()
            .is_none_or(StaleEvidenceReport::is_clean)
            && stamps_report
                .as_ref()
                .is_none_or(|s| s.stale_stamps.is_empty())
    } else {
        true
    };
    let clean = catalogue_clean && citations_clean && stamps_struct_clean && stale_clean;

    let report = RulingsCommandReport {
        corpus_root: args.corpus_root.clone(),
        catalogue: catalogue_summary,
        citation_stats: cite_report.stats,
        indexed_citations: cite_report.index.total_citations,
        citation_violation_count: cite_report.violations.len(),
        citation_violations: cite_report.violations,
        stamps: stamps_report,
        written_digests: args.write_digests.clone(),
        stale_evidence,
        clean,
        elapsed_ms: duration_millis_u64(started.elapsed()),
    };

    Ok((clean, render_rulings_report(&report, json_output)?))
}

fn render_rulings_report(
    report: &RulingsCommandReport,
    json_output: bool,
) -> Result<String, CorpusCommandError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)?;
        out.push('\n');
        return Ok(out);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "rulings {}: entries={} (cases={}, texts={}, settled={}, unsettled={}), faults={}, citations={} (violations={}), labels_verified={}, elapsed_ms={}",
        report.corpus_root.display(),
        report.catalogue.total_entries,
        report.catalogue.case_count,
        report.catalogue.text_count,
        report.catalogue.settled_count,
        report.catalogue.unsettled_count,
        report.catalogue.fault_count,
        report.indexed_citations,
        report.citation_violation_count,
        report.citation_stats.labels_verified_against_definition,
        report.elapsed_ms,
    );
    let _ = writeln!(
        out,
        "  scanned: k_files={} (cites={}), end_docs={} (cites={}), defaults={} (labels={}), waivers={}, mutations={}, premises={}, stamps={}",
        report.citation_stats.k_source_files,
        report.citation_stats.k_source_citations,
        report.citation_stats.end_documents,
        report.citation_stats.end_document_citations,
        report.citation_stats.default_rows,
        report.citation_stats.default_labels,
        report.citation_stats.waiver_rows,
        report.citation_stats.mutation_rows,
        report.citation_stats.premise_count,
        report.citation_stats.stamp_rows,
    );
    for fault in &report.catalogue.faults {
        let _ = writeln!(
            out,
            "  catalogue fault [{}] {}: {}",
            fault.code, fault.scope, fault.message
        );
    }
    for violation in &report.citation_violations {
        let _ = writeln!(
            out,
            "  citation violation [{:?}] {} ({}): {}",
            violation.kind,
            violation.path.display(),
            violation.location,
            violation.message,
        );
    }
    render_rulings_stamps_and_stale(&mut out, report);
    Ok(out)
}

fn render_rulings_stamps_and_stale(out: &mut String, report: &RulingsCommandReport) {
    if let Some(stamps) = &report.stamps {
        let _ = writeln!(
            out,
            "  stamps: rows={}, distinct_entries={}, stale={}, open_findings={}, violations={}",
            stamps.stamp_count,
            stamps.distinct_entries,
            stamps.stale_stamps.len(),
            stamps.open_findings.len(),
            stamps.violations.len(),
        );
        for stale in &stamps.stale_stamps {
            let _ = writeln!(
                out,
                "    stale stamp: {} ({} {}) stamped={} current={}",
                stale.entry,
                stale.kind,
                stale.dependent,
                stale.stamped_narrow_sha256,
                stale.current_narrow_sha256,
            );
        }
    }
    if let Some(written) = &report.written_digests {
        let _ = writeln!(out, "  wrote digests: {}", written.display());
    }
    if let Some(stale) = &report.stale_evidence {
        let _ = writeln!(
            out,
            "  stale evidence: changed_rulings={}, dependent_rulings={}, stale_sites={}",
            stale.changed_rulings.len(),
            stale.dependent_rulings.len(),
            stale.stale_sites.len(),
        );
        for changed in &stale.changed_rulings {
            let _ = writeln!(
                out,
                "    ruling {:?}: {}",
                changed.change, changed.ruling_id
            );
        }
        for dependent in &stale.dependent_rulings {
            let _ = writeln!(
                out,
                "    ruling rests on changed {}: {}",
                dependent.rests_on_changed, dependent.ruling_id
            );
        }
        for site in &stale.stale_sites {
            let _ = writeln!(
                out,
                "    stale site [{:?}] {} ({}) citing {}",
                site.kind,
                site.path.display(),
                site.location,
                site.cited_token,
            );
        }
    }
}

/// Returns a stable summary map of violations grouped by rule name for helper inspection.
#[must_use]
pub fn group_coherence_violations(report: &CorpusCoherenceReport) -> BTreeMap<String, usize> {
    report.violations_by_rule.clone()
}

// =================================================================================================
// `kayo kore expect`
// =================================================================================================

/// Command-line arguments for `kayo kore expect`.
#[derive(Clone, Debug)]
pub struct ExpectCommandOptions {
    /// Control directory, `controls/` directory, corpus root, or `end.toml` / `kore-k*.toml` file.
    pub path: PathBuf,
    /// Check mode: report any file whose regeneration would change it without modifying disk,
    /// and exit non-zero if any file is out of date.
    pub check: bool,
    /// Also create missing `kore-k*.toml` files when scanning a `controls/` or corpus root directory.
    pub create_missing: bool,
}

#[derive(Debug, Serialize)]
struct ExpectCommandReport {
    #[serde(flatten)]
    report: ControlGenReport,
    elapsed_ms: u64,
}

/// Executes `kayo kore expect <path> [--check]` via raw arguments, ready for 1-line dispatch from `main.rs`.
///
/// Returns `Ok((clean, rendered))` where `clean` is `true` in write mode or when `--check` found
/// zero outdated files, and `false` when `--check` detected at least one outdated or missing file.
///
/// # Errors
/// Returns a human-readable error string on I/O, TOML, KORE, or JSON formatting failures.
pub fn run_expect_command(
    path: &Path,
    check: bool,
    json_output: bool,
) -> Result<(bool, String), String> {
    let args = ExpectCommandOptions {
        path: path.to_path_buf(),
        check,
        create_missing: false,
    };
    run_expect(&args, json_output).map_err(|err| err.to_string())
}

/// Executes `kayo kore expect` with parsed [`ExpectCommandOptions`].
///
/// Returns `Ok((clean, rendered))` where `clean` is `false` only when `--check` detects outdated
/// or missing files.
///
/// # Errors
/// Returns [`CorpusCommandError`] on I/O, TOML, KORE derivation, or serialization failures.
pub fn run_expect(args: &ExpectCommandOptions, json_output: bool) -> Result<(bool, String), CorpusCommandError> {
    let started = Instant::now();
    let options = if args.check {
        ControlGenOptions::check_only()
    } else {
        ControlGenOptions::write()
    }
    .with_create_missing(args.create_missing);

    let report = regenerate_control_expect_files_with_options(&args.path, &options)?;
    let clean = !args.check || report.is_clean();
    let payload = ExpectCommandReport {
        report,
        elapsed_ms: duration_millis_u64(started.elapsed()),
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&payload)?;
        out.push('\n');
        return Ok((clean, out));
    }

    let r = &payload.report;
    let mut out = String::new();
    let mode = if r.check_mode { "check" } else { "write" };
    let _ = writeln!(
        out,
        "expect ({mode}) {}: controls={}, checked={}, unchanged={}, updated={}, outdated={}, boundary_disagreements={}, elapsed_ms={}",
        r.target.display(),
        r.controls_scanned,
        r.checked,
        r.unchanged,
        r.updated,
        r.outdated,
        r.boundary_disagreements.len(),
        payload.elapsed_ms,
    );
    for change in &r.changes {
        let verb = if change.updated {
            "updated"
        } else {
            "outdated"
        };
        let _ = writeln!(
            out,
            "  {verb}: {} [{}] ({})",
            change.path.display(),
            change.reasons.join(", "),
            change
                .first_diff_line
                .map_or_else(|| "diff".to_owned(), |line| format!("line {line}")),
        );
        if r.check_mode {
            for preview_line in change.diff_summary.lines() {
                let _ = writeln!(out, "    {preview_line}");
            }
        }
    }
    for disagreement in &r.boundary_disagreements {
        let owed_tag = if disagreement.owed {
            "owed"
        } else {
            "non-owed"
        };
        let _ = writeln!(
            out,
            "  boundary-disagreement: {} [boundary={}, {owed_tag}, kept={}] {}",
            disagreement.path.display(),
            disagreement.boundary,
            disagreement.kept_ticket_cells.join(", "),
            disagreement.detail,
        );
    }
    Ok((clean, out))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entries(dir: &Path) -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(dir)
            .expect("read dir")
            .map(|entry| entry.expect("entry").file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        names
    }

    #[test]
    fn write_file_atomic_replaces_creates_parents_and_leaves_no_temp_files() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("nested/digests.json");
        write_file_atomic(&target, b"v1").expect("first write");
        write_file_atomic(&target, b"v2").expect("replace");
        assert_eq!(fs::read(&target).expect("read"), b"v2");
        assert_eq!(entries(&dir.path().join("nested")), vec!["digests.json".to_owned()]);
    }

    #[cfg(unix)]
    #[test]
    fn write_file_atomic_refuses_a_symlink_target() {
        let dir = tempfile::tempdir().expect("tempdir");
        let victim = dir.path().join("victim.txt");
        fs::write(&victim, b"untouched").expect("write victim");
        let link = dir.path().join("digests.json");
        std::os::unix::fs::symlink(&victim, &link).expect("symlink");
        let err = write_file_atomic(&link, b"payload").expect_err("symlink target is refused");
        assert!(kayo_cas_core::fs::replace_refusal(&err).is_some(), "{err}");
        assert_eq!(fs::read(&victim).expect("read victim"), b"untouched");
        assert_eq!(
            entries(dir.path()),
            vec!["digests.json".to_owned(), "victim.txt".to_owned()]
        );
    }
}

//! Canonical generator and `--check` drift detector for control `kore-k*.toml` expectation files.
//!
//! Regenerates a control's `kore-k*.toml` documents from its `<control>.kore`, `start.kore`, and
//! `end.toml`, keeping header attribution, boundary notes, `end.toml` argument prose comments,
//! `[inputs]`, and `[expect]` cells derived from `end.toml` in sync. When an existing `[expect]`
//! section's derived record cells already agree semantically with `end.toml`, the section is kept
//! byte-for-byte; whenever `end.toml` disagrees with the existing derived cells (or no valid
//! `[expect]` section is present), the derived record cells are regenerated via
//! [`crate::flow_gate::build_ruling_from_end_toml`] and
//! [`crate::flow_gate::AnswerTerm::to_expect_cell`] while preserving applicable beside-record cells.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use kayo_kore::{Identifier, Pattern};
use serde::{Deserialize, Serialize};

use kayo_check::flow_gate::{
    AnswerTerm, CaseInput, RulingEnd, RulingPattern, RulingPredicate, parse_ruling_pattern,
    parse_ruling_predicate,
};
use kayo_check::model::CheckError;

use crate::boundary_index::{BoundaryVerdict, evaluate_boundary};
use crate::flow_derivation::{EndTomlDerivationContext, build_ruling_from_end_toml};

const GENERATOR_NAME: &str = "kayo kore expect";

/// Options controlling [`ControlExpectGenerator`] and [`regenerate_control_expect_files_with_options`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ControlGenOptions {
    /// When `true`, touches no files on disk and reports every file whose regeneration would change it.
    pub check: bool,
    /// When `true`, also creates missing `kore-k*.toml` files for controls that have an `end.toml`
    /// but no committed `kore-k*.toml` yet. Even when `false`, targeting a single control directory
    /// with zero existing `kore-k*.toml` files generates its documents fresh.
    pub create_missing: bool,
    /// Optional explicit corpus root containing `READINGS.toml` / `TICKETS.toml`.
    /// Auto-detected from ancestor directories when `None`.
    pub corpus_root: Option<PathBuf>,
}

impl ControlGenOptions {
    /// Creates write-mode options (`check = false`).
    #[must_use]
    pub const fn write() -> Self {
        Self {
            check: false,
            create_missing: false,
            corpus_root: None,
        }
    }

    /// Creates read-only check-mode options (`check = true`).
    #[must_use]
    pub const fn check_only() -> Self {
        Self {
            check: true,
            create_missing: false,
            corpus_root: None,
        }
    }

    /// Sets whether missing `kore-k*.toml` files should be created across multi-control scans.
    #[must_use]
    pub const fn with_create_missing(mut self, create_missing: bool) -> Self {
        self.create_missing = create_missing;
        self
    }

    /// Sets an explicit corpus root directory for `READINGS.toml` and `TICKETS.toml` lookup.
    #[must_use]
    pub fn with_corpus_root(mut self, corpus_root: impl Into<PathBuf>) -> Self {
        self.corpus_root = Some(corpus_root.into());
        self
    }
}

/// Concise report entry describing a single `kore-k*.toml` file that was updated or would change.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ControlGenChange {
    /// Path to the `kore-k*.toml` file.
    pub path: PathBuf,
    /// Control directory name (for example `c6295-k224f-twohook-make-oneway-collapse`).
    pub control_id: String,
    /// Concise list of drift reasons (for example `"stale generator header"`, `"stale argument prose"`).
    pub reasons: Vec<String>,
    /// 1-based line number of the first differing line, if any.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_diff_line: Option<usize>,
    /// Count of added/new lines in the changed span.
    pub added_lines: usize,
    /// Count of removed/old lines in the changed span.
    pub removed_lines: usize,
    /// Short unified-style preview of the first differing lines.
    pub diff_summary: String,
    /// `true` if the file was written to disk; `false` in `--check` mode.
    pub updated: bool,
}

/// Report entry flagging a `kore-k*.toml` whose derived boundary verdict disagrees with its
/// kept `[expect]` cells (for example, an `Inside` owed control whose kept `[expect]` still
/// accepts a widening `unsupported(_)` ticket, hiding N3 debt).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryExpectDisagreement {
    /// Path to the `kore-k*.toml` file.
    pub path: PathBuf,
    /// Control directory name (for example `c9660-overload-axiom-commuted-least-members`).
    pub control_id: String,
    /// Derived boundary verdict for the control.
    pub boundary: BoundaryVerdict,
    /// Whether this document is an owed strict control (`Inside`, strict, argued end, non-P3).
    pub owed: bool,
    /// Kept widening ticket cell(s) accepted in `[expect]` (for example `"unsupported(_)"`).
    pub kept_ticket_cells: Vec<String>,
    /// Concise human-readable explanation of the disagreement.
    pub detail: String,
}

/// Aggregate result returned by [`ControlExpectGenerator::run`] and
/// [`regenerate_control_expect_files`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ControlGenReport {
    /// Input target path passed to the generator.
    pub target: PathBuf,
    /// Whether the run executed in read-only `--check` mode.
    pub check_mode: bool,
    /// Number of control directories inspected.
    pub controls_scanned: usize,
    /// Total `kore-k*.toml` files checked or generated.
    pub checked: usize,
    /// Files already matching canonical output byte-for-byte.
    pub unchanged: usize,
    /// Files written to disk (always `0` when `check_mode == true`).
    pub updated: usize,
    /// Files whose regeneration differs from disk (equal to `changes.len()`).
    pub outdated: usize,
    /// Per-file change diagnostics in deterministic path order.
    pub changes: Vec<ControlGenChange>,
    /// Controls whose derived boundary verdict disagrees with their kept `[expect]` cells
    /// (for example, `Inside` controls whose kept `[expect]` still accepts `unsupported(_)`).
    #[serde(default)]
    pub boundary_disagreements: Vec<BoundaryExpectDisagreement>,
}

impl ControlGenReport {
    /// Returns `true` when zero files were outdated/missing and zero boundary disagreements were found.
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.outdated == 0 && self.boundary_disagreements.is_empty()
    }
}

/// Regenerator and drift checker for control `kore-k*.toml` files.
#[derive(Clone, Debug, Default)]
pub struct ControlExpectGenerator {
    options: ControlGenOptions,
}

impl ControlExpectGenerator {
    /// Creates a new generator configured with `options`.
    #[must_use]
    pub const fn new(options: ControlGenOptions) -> Self {
        Self { options }
    }

    /// Runs generation or `--check` verification against `path`, which may be:
    /// - a single control directory containing `end.toml`,
    /// - a `controls/` directory containing control subdirectories,
    /// - a corpus root directory containing `controls/` (or `native/controls/`), or
    /// - an explicit `end.toml` or `kore-k*.toml` file inside a control directory.
    ///
    /// # Errors
    /// Returns [`CheckError`] on I/O failures, missing required control files, malformed `end.toml`,
    /// or KORE/TOML derivation failures.
    pub fn run(&self, path: &Path) -> Result<ControlGenReport, CheckError> {
        let target_set = discover_control_targets(path, self.options.corpus_root.as_deref())?;
        let ctx = EndTomlDerivationContext::from_corpus_root(
            &target_set.corpus_root,
            &BTreeMap::new(),
            None,
        )?;

        let mut checked = 0_usize;
        let mut unchanged = 0_usize;
        let mut updated = 0_usize;
        let mut changes = Vec::new();
        let mut boundary_disagreements = Vec::new();

        for control_dir in &target_set.control_dirs {
            let create_missing = self.options.create_missing || target_set.single_control_mode;
            let outcomes = process_control_dir(
                control_dir,
                &target_set.corpus_root,
                &ctx,
                self.options.check,
                create_missing,
                target_set.explicit_expect_file.as_deref(),
            )?;

            for outcome in outcomes {
                checked += 1;
                if let Some(disagreement) = outcome.boundary_disagreement {
                    boundary_disagreements.push(disagreement);
                }
                match outcome.change {
                    None => unchanged += 1,
                    Some(change) => {
                        if change.updated {
                            updated += 1;
                        }
                        changes.push(*change);
                    }
                }
            }
        }

        let outdated = changes.len();
        Ok(ControlGenReport {
            target: path.to_path_buf(),
            check_mode: self.options.check,
            controls_scanned: target_set.control_dirs.len(),
            checked,
            unchanged,
            updated,
            outdated,
            changes,
            boundary_disagreements,
        })
    }
}

/// Regenerates (or `--check`s) control `kore-k*.toml` files under `path` using default options.
///
/// # Errors
/// Returns [`CheckError`] if `path` is invalid or any control cannot be read or derived.
pub fn regenerate_control_expect_files(
    path: &Path,
    check: bool,
) -> Result<ControlGenReport, CheckError> {
    let options = if check {
        ControlGenOptions::check_only()
    } else {
        ControlGenOptions::write()
    };
    regenerate_control_expect_files_with_options(path, &options)
}

/// Regenerates (or `--check`s) control `kore-k*.toml` files under `path` with explicit
/// [`ControlGenOptions`].
///
/// # Errors
/// Returns [`CheckError`] if `path` is invalid or any control cannot be read or derived.
pub fn regenerate_control_expect_files_with_options(
    path: &Path,
    options: &ControlGenOptions,
) -> Result<ControlGenReport, CheckError> {
    ControlExpectGenerator::new(options.clone()).run(path)
}

// =============================================================================
// Target discovery
// =============================================================================

struct DiscoveredControlTargets {
    corpus_root: PathBuf,
    control_dirs: Vec<PathBuf>,
    single_control_mode: bool,
    explicit_expect_file: Option<String>,
}

fn discover_control_targets(
    path: &Path,
    explicit_corpus_root: Option<&Path>,
) -> Result<DiscoveredControlTargets, CheckError> {
    if !path.exists() {
        return Err(CheckError::Serialization(format!(
            "expect target `{}` does not exist",
            path.display()
        )));
    }

    if path.is_file() {
        let file_name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default();
        let Some(control_dir) = path.parent() else {
            return Err(CheckError::Serialization(format!(
                "expect target `{}` has no parent control directory",
                path.display()
            )));
        };
        if !control_dir.join("end.toml").is_file() {
            return Err(CheckError::Serialization(format!(
                "parent directory `{}` of `{}` does not contain `end.toml`",
                control_dir.display(),
                path.display()
            )));
        }
        let explicit_expect_file = is_kore_k_toml_filename(file_name).then(|| file_name.to_owned());
        let corpus_root = infer_corpus_root(control_dir, explicit_corpus_root);
        return Ok(DiscoveredControlTargets {
            corpus_root,
            control_dirs: vec![control_dir.to_path_buf()],
            single_control_mode: true,
            explicit_expect_file,
        });
    }

    // 1. Single control directory containing `end.toml`.
    if path.join("end.toml").is_file() {
        let corpus_root = infer_corpus_root(path, explicit_corpus_root);
        return Ok(DiscoveredControlTargets {
            corpus_root,
            control_dirs: vec![path.to_path_buf()],
            single_control_mode: true,
            explicit_expect_file: None,
        });
    }

    // 2. Corpus root directory containing `controls/` or `native/controls/`.
    for candidate_controls in [path.join("controls"), path.join("native").join("controls")] {
        if candidate_controls.is_dir() {
            let control_dirs = collect_control_subdirs(&candidate_controls)?;
            if !control_dirs.is_empty() {
                let corpus_root =
                    explicit_corpus_root.map_or_else(|| path.to_path_buf(), Path::to_path_buf);
                return Ok(DiscoveredControlTargets {
                    corpus_root,
                    control_dirs,
                    single_control_mode: false,
                    explicit_expect_file: None,
                });
            }
        }
    }

    // 3. Direct `controls/` directory containing control subdirectories with `end.toml`.
    let control_dirs = collect_control_subdirs(path)?;
    if !control_dirs.is_empty() {
        let corpus_root = infer_corpus_root(path, explicit_corpus_root);
        return Ok(DiscoveredControlTargets {
            corpus_root,
            control_dirs,
            single_control_mode: false,
            explicit_expect_file: None,
        });
    }

    Err(CheckError::Serialization(format!(
        "no control directories with `end.toml` found under `{}`",
        path.display()
    )))
}

fn collect_control_subdirs(dir: &Path) -> Result<Vec<PathBuf>, CheckError> {
    let mut dirs = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let candidate = entry.path();
        if candidate.is_dir() && candidate.join("end.toml").is_file() {
            dirs.push(candidate);
        }
    }
    dirs.sort();
    Ok(dirs)
}

fn infer_corpus_root(start: &Path, explicit: Option<&Path>) -> PathBuf {
    if let Some(root) = explicit {
        return root.to_path_buf();
    }
    for ancestor in start.ancestors() {
        if ancestor.join("READINGS.toml").is_file() || ancestor.join("FLOW.toml").is_file() {
            return ancestor.to_path_buf();
        }
    }
    if start.file_name().and_then(|n| n.to_str()) == Some("controls")
        && let Some(parent) = start.parent()
    {
        return parent.to_path_buf();
    }
    if let Some(parent) = start.parent()
        && parent.file_name().and_then(|n| n.to_str()) == Some("controls")
        && let Some(grandparent) = parent.parent()
    {
        return grandparent.to_path_buf();
    }
    start.parent().unwrap_or(start).to_path_buf()
}

fn is_kore_k_toml_filename(name: &str) -> bool {
    name == "kore-k.toml"
        || (name.starts_with("kore-k.")
            && Path::new(name)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("toml")))
}

// =============================================================================
// Per-control generation and comparison
// =============================================================================

struct ProcessedExpectFile {
    change: Option<Box<ControlGenChange>>,
    boundary_disagreement: Option<BoundaryExpectDisagreement>,
}

struct StrictEndInfo {
    has_default_end: bool,
    is_argued: bool,
    has_matching_p3: bool,
}

struct ControlMeta {
    control_id: String,
    module: String,
    argument: String,
    strict_end: StrictEndInfo,
    def_filename: String,
    boundary: BoundaryVerdict,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum KeptTicketAcceptance {
    #[default]
    None,
    /// Guarded `unsupported(T)` with a `requires` predicate (e.g. `P3_BESIDE` ticket set).
    Guarded,
    /// Unqualified wildcard `unsupported(_)` (or unguarded `unsupported(Var)`).
    Wildcard,
}

impl KeptTicketAcceptance {
    const fn widens_with_ticket(self) -> bool {
        !matches!(self, Self::None)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum KeptBesideKind {
    DoneWildcard,
    Undetermined,
    UnwritableWildcard,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct KeptExpectSummary {
    /// Whether kept `[expect]` accepts widening `unsupported(_)` or guarded `unsupported(T)`.
    ticket_acceptance: KeptTicketAcceptance,
    /// Kept `[expect]` accepts `nomodel(...)`.
    has_nomodel: bool,
    /// Non-ticket beside-record cells kept in `[expect]`.
    beside_kinds: BTreeSet<KeptBesideKind>,
    /// Raw widening ticket cells (`unsupported(_)` / `unsupported(T)`) in first-seen order.
    widening_ticket_cells: Vec<String>,
}

impl KeptExpectSummary {
    fn has_p3_beside_cells(&self) -> bool {
        self.has_nomodel
            && (self.ticket_acceptance.widens_with_ticket() || !self.beside_kinds.is_empty())
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "coordinates control metadata loading, existing-vs-fresh target selection, rendering, diffing, and optional write"
)]
fn process_control_dir(
    control_dir: &Path,
    corpus_root: &Path,
    ctx: &EndTomlDerivationContext,
    check_mode: bool,
    create_missing: bool,
    explicit_expect_file: Option<&str>,
) -> Result<Vec<ProcessedExpectFile>, CheckError> {
    let control_id = control_dir
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| {
            CheckError::Serialization(format!(
                "control directory `{}` has non-UTF-8 name",
                control_dir.display()
            ))
        })?
        .to_owned();

    let end_toml_path = control_dir.join("end.toml");
    let end_text = fs::read_to_string(&end_toml_path)?;
    let end_doc: toml::Table = toml::from_str(&end_text).map_err(|err| {
        CheckError::Serialization(format!(
            "failed to parse `{}`: {err}",
            end_toml_path.display()
        ))
    })?;

    let module = end_doc
        .get("module")
        .and_then(toml::Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            CheckError::Serialization(format!(
                "`{}` is missing non-empty string `module`",
                end_toml_path.display()
            ))
        })?
        .to_owned();

    let argument = end_doc
        .get("argument")
        .and_then(toml::Value::as_str)
        .unwrap_or("")
        .to_owned();
    let strict_end = inspect_strict_end_info(&end_doc);

    let def_filename = discover_control_kore_file(control_dir, &control_id)?;
    let def_path = control_dir.join(&def_filename);
    let start_path = control_dir.join("start.kore");
    if !start_path.is_file() {
        return Err(CheckError::Serialization(format!(
            "control `{control_id}` is missing `start.kore` at `{}`",
            start_path.display()
        )));
    }

    let def_text = fs::read_to_string(&def_path)?;
    let start_text = fs::read_to_string(&start_path)?;
    let (boundary, _) = evaluate_boundary(&def_text, &module, &start_text);

    let meta = ControlMeta {
        control_id,
        module,
        argument,
        strict_end,
        def_filename,
        boundary,
    };

    let mut existing_files = discover_existing_expect_files(control_dir)?;
    if let Some(only_name) = explicit_expect_file {
        existing_files.retain(|p| p.file_name().and_then(|n| n.to_str()) == Some(only_name));
    }

    let need_derivation = create_missing || explicit_expect_file.is_none();
    let mut derived_cache: Option<BTreeMap<String, DerivedDocInfo>> = None;

    let mut targets: Vec<PathBuf> = Vec::new();
    if !existing_files.is_empty() {
        targets.extend(existing_files);
        // Compare the full derived reading document set against disk so missing reading docs
        // (e.g., `kore-k-alt.toml`) are detected by `kayo kore expect --check`.
        if explicit_expect_file.is_none()
            && let Ok(derived) =
                get_or_load_derived(&mut derived_cache, &end_toml_path, corpus_root, ctx)
        {
            for doc_name in derived.keys() {
                let candidate = control_dir.join(doc_name);
                if !targets.contains(&candidate) {
                    targets.push(candidate);
                }
            }
            targets.sort();
        }
    } else if need_derivation && create_missing {
        let derived =
            get_or_load_derived(&mut derived_cache, &end_toml_path, corpus_root, ctx)?;
        for doc_name in derived.keys() {
            targets.push(control_dir.join(doc_name));
        }
    }

    let mut outcomes = Vec::with_capacity(targets.len());
    for target_path in targets {
        let doc_name = target_path
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or_else(|| {
                CheckError::Serialization(format!(
                    "expect file `{}` has non-UTF-8 name",
                    target_path.display()
                ))
            })?
            .to_owned();

        let existing_content = if target_path.is_file() {
            Some(fs::read_to_string(&target_path)?)
        } else {
            None
        };

        let (existing_expect_block, existing_readings) = match existing_content.as_deref() {
            Some(content) => (
                extract_valid_expect_section(content)
                    .map_err(|e| curated_toml_error(&target_path, &e))?,
                extract_existing_readings_input(content)
                    .map_err(|e| curated_toml_error(&target_path, &e))?,
            ),
            None => (None, None),
        };

        let is_strict = doc_name == "kore-k.toml";
        let has_matching_p3 = is_strict && meta.strict_end.has_matching_p3;
        let (readings_expr, expect_block, expect_cells_stale) =
            if let Some(preserved_expect) = existing_expect_block {
                let derived_map =
                    get_or_load_derived(&mut derived_cache, &end_toml_path, corpus_root, ctx)?;
                if let Some(info) = derived_map.get(&doc_name) {
                    let readings = if is_strict {
                        "readings{}()".to_owned()
                    } else {
                        info.readings_expr.clone()
                    };
                    let (reconciled_expect, stale) =
                        reconcile_expect_section(&preserved_expect, &info.ends, has_matching_p3)
                            .map_err(|e| curated_toml_error(&target_path, &e))?;
                    (readings, reconciled_expect, stale)
                } else {
                    let readings = if is_strict {
                        "readings{}()".to_owned()
                    } else if let Some(prev_readings) = existing_readings {
                        prev_readings
                    } else {
                        resolve_readings_from_end_doc(&end_doc, &doc_name)?
                    };
                    (readings, preserved_expect, false)
                }
            } else {
                let derived_map =
                    get_or_load_derived(&mut derived_cache, &end_toml_path, corpus_root, ctx)?;
                let info = derived_map.get(&doc_name).ok_or_else(|| {
                    CheckError::Serialization(format!(
                        "could not derive `[expect]` for `{}` from `{}`",
                        target_path.display(),
                        end_toml_path.display()
                    ))
                })?;
                let rendered_expect = render_expect_section_from_ends(&info.ends);
                (
                    info.readings_expr.clone(),
                    rendered_expect,
                    existing_content.is_some(),
                )
            };

        let kept_summary = inspect_expect_section(&expect_block);
        let is_owed = meta.boundary == BoundaryVerdict::Inside
            && is_strict
            && meta.strict_end.is_argued
            && !has_matching_p3;

        let boundary_disagreement = detect_boundary_disagreement(
            &target_path,
            &meta.control_id,
            meta.boundary,
            is_owed,
            has_matching_p3,
            &kept_summary,
        );

        let rendered = render_control_expect_toml(
            &meta,
            is_strict,
            has_matching_p3,
            &kept_summary,
            &readings_expr,
            &expect_block,
        );

        if existing_content.as_deref() == Some(rendered.as_str()) {
            outcomes.push(ProcessedExpectFile {
                change: None,
                boundary_disagreement,
            });
            continue;
        }

        let (reasons, first_diff_line, added_lines, removed_lines, diff_summary) =
            classify_and_diff(existing_content.as_deref(), &rendered, expect_cells_stale);

        let wrote = if check_mode {
            false
        } else {
            crate::commands::write_file_atomic(&target_path, rendered.as_bytes())?;
            true
        };

        outcomes.push(ProcessedExpectFile {
            change: Some(Box::new(ControlGenChange {
                path: target_path,
                control_id: meta.control_id.clone(),
                reasons,
                first_diff_line,
                added_lines,
                removed_lines,
                diff_summary,
                updated: wrote,
            })),
            boundary_disagreement,
        });
    }

    Ok(outcomes)
}

fn discover_control_kore_file(control_dir: &Path, control_id: &str) -> Result<String, CheckError> {
    let standard = format!("{control_id}.kore");
    if control_dir.join(&standard).is_file() {
        return Ok(standard);
    }
    let mut candidates = Vec::new();
    for entry in fs::read_dir(control_dir)? {
        let entry = entry?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name != "start.kore"
            && path
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
        {
            candidates.push(name.to_owned());
        }
    }
    candidates.sort();
    match candidates.as_slice() {
        [single] => Ok(single.clone()),
        [] => Err(CheckError::Serialization(format!(
            "control `{control_id}` has no definition `.kore` file in `{}`",
            control_dir.display()
        ))),
        _ => Err(CheckError::Serialization(format!(
            "control `{control_id}` has multiple `.kore` files {candidates:?} and no `{standard}`"
        ))),
    }
}

fn discover_existing_expect_files(control_dir: &Path) -> Result<Vec<PathBuf>, CheckError> {
    let mut files = Vec::new();
    for entry in fs::read_dir(control_dir)? {
        let entry = entry?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        if let Some(name) = path.file_name().and_then(|n| n.to_str())
            && is_kore_k_toml_filename(name)
        {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

struct DerivedDocInfo {
    readings_expr: String,
    ends: Vec<RulingEnd>,
}

fn get_or_load_derived<'a>(
    cache: &'a mut Option<BTreeMap<String, DerivedDocInfo>>,
    end_toml_path: &Path,
    corpus_root: &Path,
    ctx: &EndTomlDerivationContext,
) -> Result<&'a BTreeMap<String, DerivedDocInfo>, CheckError> {
    if cache.is_none() {
        let map = derive_docs_for_control(end_toml_path, corpus_root, ctx)?;
        *cache = Some(map);
    }
    cache.as_ref().ok_or_else(|| {
        CheckError::Serialization("internal error: derived cache missing".to_owned())
    })
}

fn derive_docs_for_control(
    end_toml_path: &Path,
    corpus_root: &Path,
    ctx: &EndTomlDerivationContext,
) -> Result<BTreeMap<String, DerivedDocInfo>, CheckError> {
    let derived_pairs = build_ruling_from_end_toml(end_toml_path, corpus_root, ctx)?;
    let mut out = BTreeMap::new();
    for (case, derived) in derived_pairs {
        let doc_name = case
            .id
            .rsplit('/')
            .next()
            .unwrap_or("kore-k.toml")
            .to_owned();
        let readings_expr = match case.inputs.get("READINGS") {
            Some(CaseInput::Inline(val)) => val.clone(),
            _ => "readings{}()".to_owned(),
        };
        out.insert(
            doc_name,
            DerivedDocInfo {
                readings_expr,
                ends: derived.ruling.ends,
            },
        );
    }
    Ok(out)
}

fn resolve_readings_from_end_doc(
    end_doc: &toml::Table,
    doc_name: &str,
) -> Result<String, CheckError> {
    let Some(blocks) = end_doc.get("end").and_then(toml::Value::as_array) else {
        return Ok("readings{}()".to_owned());
    };
    let stem = doc_name
        .strip_prefix("kore-k.")
        .and_then(|s| s.strip_suffix(".toml"))
        .unwrap_or("");
    for block in blocks {
        let Some(tbl) = block.as_table() else {
            continue;
        };
        let Some(arr) = tbl.get("readings").and_then(toml::Value::as_array) else {
            continue;
        };
        let mut ids: Vec<String> = arr
            .iter()
            .filter_map(toml::Value::as_str)
            .map(str::to_owned)
            .collect();
        if ids.is_empty() {
            continue;
        }
        ids.sort();
        let derived_parts: Vec<String> = ids
            .iter()
            .map(|id| {
                let without_ns = id.split_once(':').map_or(id.as_str(), |(_, rest)| rest);
                without_ns.replace(['/', '#'], ".")
            })
            .collect();
        if derived_parts.join("+") == stem {
            return Ok(format_readings_pattern(&ids));
        }
    }
    Err(CheckError::Serialization(format!(
        "could not match reading document `{doc_name}` to any `[[end]]` block in `end.toml`"
    )))
}

fn format_readings_pattern(sorted_ids: &[String]) -> String {
    let pat = Pattern::Application {
        symbol: Identifier::new("readings"),
        sort_args: Box::new([]),
        args: sorted_ids
            .iter()
            .map(|id| Pattern::StringLiteral(id.clone()))
            .collect::<Vec<_>>()
            .into_boxed_slice(),
    };
    pat.to_kore_string()
}

// =============================================================================
// Extracting existing `[expect]` and `[inputs].READINGS`
// =============================================================================

fn curated_toml_error(path: &Path, detail: &str) -> CheckError {
    CheckError::Serialization(format!(
        "refusing to regenerate malformed curated `{}`: {detail}",
        path.display()
    ))
}

/// Returns `[inputs].READINGS` from an existing `kore-k*.toml`.
///
/// A document that does not parse, or a `READINGS` that is not a string, is an error rather
/// than "absent", so a damaged curated file is never silently replaced.
fn extract_existing_readings_input(content: &str) -> Result<Option<String>, String> {
    let table: toml::Table = toml::from_str(content).map_err(|e| e.to_string())?;
    let Some(inputs) = table.get("inputs") else {
        return Ok(None);
    };
    let inputs = inputs
        .as_table()
        .ok_or_else(|| "`inputs` is not a table".to_owned())?;
    match inputs.get("READINGS") {
        None => Ok(None),
        Some(toml::Value::String(s)) => Ok(Some(s.clone())),
        Some(_) => Err("`inputs.READINGS` is not a string".to_owned()),
    }
}

/// Extracts the verbatim `[expect]` section (starting at `[expect]`) from an existing `kore-k*.toml`.
///
/// The whole document must parse, and the sliced section must reproduce the document's entire
/// `expect` table; otherwise the curated content cannot be preserved verbatim and this is an
/// error. `Ok(None)` means the document has no (or an empty) `expect` table.
fn extract_valid_expect_section(content: &str) -> Result<Option<String>, String> {
    let document: toml::Table = toml::from_str(content).map_err(|e| e.to_string())?;
    let Some(doc_expect) = document.get("expect") else {
        return Ok(None);
    };
    let doc_expect = doc_expect
        .as_table()
        .ok_or_else(|| "`expect` is not a table".to_owned())?;
    if doc_expect.is_empty() {
        return Ok(None);
    }
    let section = slice_expect_section(content)
        .ok_or_else(|| "`expect` is not declared by a standalone `[expect]` header".to_owned())?;
    let parsed: toml::Table = toml::from_str(&section)
        .map_err(|e| format!("sliced `[expect]` section does not parse: {e}"))?;
    if parsed.get("expect").and_then(toml::Value::as_table) != Some(doc_expect) {
        return Err(
            "`[expect]` is not one contiguous section (sub-tables or keys elsewhere)".to_owned(),
        );
    }
    Ok(Some(section))
}

fn slice_expect_section(content: &str) -> Option<String> {
    let normalized = content.replace("\r\n", "\n");
    let lines: Vec<&str> = normalized.lines().collect();
    let start_idx = lines.iter().position(|line| line.trim() == "[expect]")?;

    let mut end_idx = lines.len();
    for (idx, line) in lines.iter().enumerate().skip(start_idx + 1) {
        let trimmed = line.trim();
        if trimmed.starts_with('[') && !trimmed.starts_with("[[") && trimmed.ends_with(']') {
            end_idx = idx;
            break;
        }
        if trimmed.starts_with("[[") && trimmed.ends_with("]]") {
            end_idx = idx;
            break;
        }
    }

    while end_idx > start_idx + 1 && lines[end_idx - 1].trim().is_empty() {
        end_idx -= 1;
    }

    let mut section = String::new();
    for line in &lines[start_idx..end_idx] {
        section.push_str(line);
        section.push('\n');
    }
    Some(section)
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CanonicalPattern {
    Wildcard,
    Var(String),
    String(String),
    Token { value: String, sort: String },
    Apply { label: String, args: Vec<Self> },
    Set(BTreeSet<Self>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CanonicalPredicate {
    SetIn {
        var: String,
        members: BTreeSet<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct CanonicalEnd {
    cells: BTreeMap<String, CanonicalPattern>,
    requires: Option<CanonicalPredicate>,
}

fn extract_kore_var_parts<'a>(
    pattern: &'a RulingPattern,
    expected_label: &str,
) -> Option<(&'a str, &'a str, &'a RulingPattern)> {
    let RulingPattern::Apply { label, args } = pattern else {
        return None;
    };
    if label != expected_label {
        return None;
    }
    let [
        RulingPattern::Token {
            value: var_name,
            sort: id_sort,
        },
        var_sort_arg,
    ] = args.as_slice()
    else {
        return None;
    };
    Some((var_name.as_str(), id_sort.as_str(), var_sort_arg))
}

struct AlphaCanonState {
    elem_env: Vec<(String, String)>,
    set_env: Vec<(String, String)>,
    next_elem: usize,
    next_set: usize,
}

impl AlphaCanonState {
    const fn new() -> Self {
        Self {
            elem_env: Vec::new(),
            set_env: Vec::new(),
            next_elem: 0,
            next_set: 0,
        }
    }

    fn canonicalize(&mut self, pattern: &RulingPattern) -> CanonicalPattern {
        match pattern {
            RulingPattern::Wildcard => CanonicalPattern::Wildcard,
            RulingPattern::Var(name) => CanonicalPattern::Var(name.clone()),
            RulingPattern::String(s) => CanonicalPattern::String(s.clone()),
            RulingPattern::Token { value, sort } => CanonicalPattern::Token {
                value: value.clone(),
                sort: sort.clone(),
            },
            RulingPattern::Set(elems) => {
                let mut set = BTreeSet::new();
                for elem in elems {
                    let canon = if self.elem_env.is_empty() && self.set_env.is_empty() {
                        Self::new().canonicalize(elem)
                    } else {
                        self.canonicalize(elem)
                    };
                    set.insert(canon);
                }
                CanonicalPattern::Set(set)
            }
            RulingPattern::Apply { label, args } => self.canonicalize_apply(label, args),
        }
    }

    fn canonicalize_apply(&mut self, label: &str, args: &[RulingPattern]) -> CanonicalPattern {
        if matches!(label, "kore'Exists" | "kore'Forall")
            && let [sort_arg, var_arg, body_arg] = args
            && let Some((var_name, id_sort, var_sort_arg)) =
                extract_kore_var_parts(var_arg, "kore'ElemVar")
        {
            let canon_sort = self.canonicalize(sort_arg);
            let canon_var_sort = self.canonicalize(var_sort_arg);
            let bound_name = format!("$E{}", self.next_elem);
            self.next_elem += 1;
            self.elem_env.push((var_name.to_owned(), bound_name.clone()));
            let canon_body = self.canonicalize(body_arg);
            self.elem_env.pop();
            let canon_var = CanonicalPattern::Apply {
                label: "kore'ElemVar".to_owned(),
                args: vec![
                    CanonicalPattern::Token {
                        value: bound_name,
                        sort: id_sort.to_owned(),
                    },
                    canon_var_sort,
                ],
            };
            return CanonicalPattern::Apply {
                label: label.to_owned(),
                args: vec![canon_sort, canon_var, canon_body],
            };
        }

        if matches!(label, "kore'Mu" | "kore'Nu")
            && let [var_arg, body_arg] = args
            && let Some((var_name, id_sort, var_sort_arg)) =
                extract_kore_var_parts(var_arg, "kore'SetVar")
        {
            let canon_var_sort = self.canonicalize(var_sort_arg);
            let bound_name = format!("$S{}", self.next_set);
            self.next_set += 1;
            self.set_env.push((var_name.to_owned(), bound_name.clone()));
            let canon_body = self.canonicalize(body_arg);
            self.set_env.pop();
            let canon_var = CanonicalPattern::Apply {
                label: "kore'SetVar".to_owned(),
                args: vec![
                    CanonicalPattern::Token {
                        value: bound_name,
                        sort: id_sort.to_owned(),
                    },
                    canon_var_sort,
                ],
            };
            return CanonicalPattern::Apply {
                label: label.to_owned(),
                args: vec![canon_var, canon_body],
            };
        }

        if matches!(label, "kore'ElemVar" | "kore'SetVar")
            && let [
                RulingPattern::Token {
                    value: var_name,
                    sort: id_sort,
                },
                var_sort_arg,
            ] = args
        {
            let env = if label == "kore'ElemVar" {
                &self.elem_env
            } else {
                &self.set_env
            };
            let resolved_name = env
                .iter()
                .rev()
                .find(|(orig, _)| orig == var_name)
                .map_or_else(|| var_name.clone(), |(_, canon)| canon.clone());
            let canon_var_sort = self.canonicalize(var_sort_arg);
            return CanonicalPattern::Apply {
                label: label.to_owned(),
                args: vec![
                    CanonicalPattern::Token {
                        value: resolved_name,
                        sort: id_sort.clone(),
                    },
                    canon_var_sort,
                ],
            };
        }

        CanonicalPattern::Apply {
            label: label.to_owned(),
            args: args.iter().map(|arg| self.canonicalize(arg)).collect(),
        }
    }
}

fn canonicalize_ruling_pattern(pattern: &RulingPattern) -> CanonicalPattern {
    AlphaCanonState::new().canonicalize(pattern)
}

fn canonicalize_ruling_predicate(predicate: &RulingPredicate) -> CanonicalPredicate {
    match predicate {
        RulingPredicate::SetIn { var, members } => CanonicalPredicate::SetIn {
            var: var.clone(),
            members: members.clone(),
        },
    }
}

fn canonicalize_ruling_end(end: &RulingEnd) -> CanonicalEnd {
    CanonicalEnd {
        cells: end
            .cells
            .iter()
            .map(|(cell, pat)| (cell.clone(), canonicalize_ruling_pattern(pat)))
            .collect(),
        requires: end.requires.as_ref().map(canonicalize_ruling_predicate),
    }
}

/// Parses the `ends` of a kept `[expect]` section.
///
/// `Ok(vec![])` means there is nothing curated to keep. Any structural or cell parse failure is
/// an error, so a curated section is never silently replaced by the derived one.
fn parse_expect_section_ends(expect_section: &str) -> Result<Vec<RulingEnd>, String> {
    let parsed: toml::Table = toml::from_str(expect_section).map_err(|e| e.to_string())?;
    let expect = parsed
        .get("expect")
        .and_then(toml::Value::as_table)
        .ok_or_else(|| "`expect` is not a table".to_owned())?;
    let Some(ends) = expect.get("ends") else {
        return Ok(Vec::new());
    };
    let ends = ends
        .as_array()
        .ok_or_else(|| "`expect.ends` is not an array".to_owned())?;

    let mut out = Vec::with_capacity(ends.len());
    for (idx, entry) in ends.iter().enumerate() {
        let end_tbl = entry
            .as_table()
            .ok_or_else(|| format!("`expect.ends[{idx}]` is not a table"))?;
        let cells_tbl = end_tbl
            .get("cells")
            .and_then(toml::Value::as_table)
            .filter(|cells| !cells.is_empty())
            .ok_or_else(|| format!("`expect.ends[{idx}].cells` is not a non-empty table"))?;
        let mut cells = BTreeMap::new();
        for (cell_name, cell_val) in cells_tbl {
            let cell_str = cell_val
                .as_str()
                .ok_or_else(|| format!("`expect.ends[{idx}].cells.{cell_name}` is not a string"))?;
            let pat = parse_ruling_pattern(cell_str).map_err(|e| {
                format!("`expect.ends[{idx}].cells.{cell_name}` = {cell_str:?} does not parse: {e}")
            })?;
            cells.insert(cell_name.clone(), pat);
        }
        let requires = match end_tbl.get("requires") {
            None => None,
            Some(val) => {
                let req_str = val
                    .as_str()
                    .ok_or_else(|| format!("`expect.ends[{idx}].requires` is not a string"))?;
                if req_str.trim().is_empty() {
                    None
                } else {
                    Some(parse_ruling_predicate(req_str).map_err(|e| {
                        format!("`expect.ends[{idx}].requires` = {req_str:?} does not parse: {e}")
                    })?)
                }
            }
        };
        out.push(RulingEnd { cells, requires });
    }
    Ok(out)
}

fn end_is_nomodel(end: &RulingEnd) -> bool {
    end.cells.len() == 1
        && matches!(
            end.cells.get("answer"),
            Some(RulingPattern::Apply { label, args }) if label == "nomodel" && args.len() == 1
        )
}

fn end_is_refused(end: &RulingEnd) -> bool {
    end.cells.len() == 1
        && matches!(
            end.cells.get("answer"),
            Some(RulingPattern::Apply { label, args }) if label == "refused" && args.len() == 1
        )
}

fn is_wildcard_unsupported_end(end: &RulingEnd) -> bool {
    end.requires.is_none()
        && end.cells.len() == 1
        && matches!(
            end.cells.get("answer"),
            Some(RulingPattern::Apply { label, args })
                if label == "unsupported"
                    && matches!(args.as_slice(), [RulingPattern::Wildcard])
        )
}

fn is_p3_only_beside_end(end: &RulingEnd) -> bool {
    if end.cells.len() != 1 {
        return false;
    }
    let Some(RulingPattern::Apply { label, args }) = end.cells.get("answer") else {
        return false;
    };
    match (label.as_str(), args.as_slice()) {
        ("done", [RulingPattern::Wildcard])
        | ("unwritable", [RulingPattern::Wildcard, RulingPattern::Wildcard])
        | ("undetermined", [_]) => true,
        ("unsupported", [RulingPattern::Var(_)]) => end.requires.is_some(),
        _ => false,
    }
}

fn is_beside_record_end(end: &RulingEnd, has_nomodel: bool) -> bool {
    if end.cells.len() != 1 {
        return false;
    }
    let Some(RulingPattern::Apply { label, args }) = end.cells.get("answer") else {
        return false;
    };
    match (label.as_str(), args.as_slice()) {
        ("unsupported", [RulingPattern::Wildcard | RulingPattern::Var(_)])
        | ("done", [RulingPattern::Wildcard])
        | ("unwritable", [RulingPattern::Wildcard, RulingPattern::Wildcard]) => true,
        ("undetermined", [_]) => has_nomodel,
        _ => false,
    }
}

fn partition_record_and_beside_ends(ends: &[RulingEnd]) -> (Vec<RulingEnd>, Vec<RulingEnd>) {
    let has_nomodel = ends.iter().any(end_is_nomodel);
    let mut records = Vec::new();
    let mut beside = Vec::new();
    for end in ends {
        if is_beside_record_end(end, has_nomodel) {
            beside.push(end.clone());
        } else {
            records.push(end.clone());
        }
    }
    (records, beside)
}

fn reconcile_expect_section(
    preserved_expect: &str,
    derived_ends: &[RulingEnd],
    has_matching_p3: bool,
) -> Result<(String, bool), String> {
    let existing_ends = parse_expect_section_ends(preserved_expect)?;
    if existing_ends.is_empty() {
        return Ok((render_expect_section_from_ends(derived_ends), true));
    }

    let (existing_records, existing_beside) = partition_record_and_beside_ends(&existing_ends);
    let (derived_records, derived_beside) = partition_record_and_beside_ends(derived_ends);

    let existing_canonical: BTreeSet<CanonicalEnd> =
        existing_records.iter().map(canonicalize_ruling_end).collect();
    let derived_canonical: BTreeSet<CanonicalEnd> =
        derived_records.iter().map(canonicalize_ruling_end).collect();

    let existing_had_nomodel = existing_records.iter().any(end_is_nomodel);
    let derived_is_p3_beside =
        has_matching_p3 || derived_beside.iter().any(is_p3_only_beside_end);
    let derived_is_refused = derived_records.iter().any(end_is_refused);

    // Compare beside cells (`done(_)`, `unwritable(_, _)`, `undetermined(_)`, `unsupported(...)`)
    // alongside record cells so tampered, smuggled, or dropped beside expectations are never
    // silently accepted by `kayo kore expect --check`.
    let beside_ok = if derived_is_p3_beside {
        // A P3 control may intentionally keep NO beside cells (strict `nomodel`-only, e.g. c9802)
        // OR keep valid P3 beside cells (`done(_)`, `unsupported(T)`/`unsupported(_)`,
        // `undetermined(...)`, optional `unwritable(_, _)`), never bogus or altered beside cells.
        if existing_beside.is_empty() {
            true
        } else {
            let is_unsupported_beside = |e: &RulingEnd| {
                is_wildcard_unsupported_end(e)
                    || (matches!(
                        e.cells.get("answer"),
                        Some(RulingPattern::Apply { label, args })
                            if label == "unsupported" && matches!(args.as_slice(), [RulingPattern::Var(_)])
                    ) && e.requires.is_some())
            };
            let is_optional_unwritable_beside = |e: &RulingEnd| {
                matches!(
                    e.cells.get("answer"),
                    Some(RulingPattern::Apply { label, args })
                        if label == "unwritable"
                            && matches!(args.as_slice(), [RulingPattern::Wildcard, RulingPattern::Wildcard])
                )
            };
            let existing_non_ticket: BTreeSet<CanonicalEnd> = existing_beside
                .iter()
                .filter(|e| !is_unsupported_beside(e) && !is_optional_unwritable_beside(e))
                .map(canonicalize_ruling_end)
                .collect();
            let derived_non_ticket: BTreeSet<CanonicalEnd> = derived_beside
                .iter()
                .filter(|e| !is_unsupported_beside(e) && !is_optional_unwritable_beside(e))
                .map(canonicalize_ruling_end)
                .collect();
            let all_derived_non_ticket_present = derived_non_ticket.is_subset(&existing_non_ticket);
            let no_bogus_extra_beside = existing_beside
                .iter()
                .all(|e| is_p3_only_beside_end(e) || is_wildcard_unsupported_end(e));
            let unsupported_presence_matches = derived_beside.iter().any(is_unsupported_beside)
                <= existing_beside.iter().any(is_unsupported_beside);
            all_derived_non_ticket_present
                && no_bogus_extra_beside
                && unsupported_presence_matches
                && existing_non_ticket.is_subset(&derived_non_ticket)
        }
    } else if derived_is_refused {
        existing_beside.is_empty()
    } else {
        let derived_beside_canonical: BTreeSet<CanonicalEnd> =
            derived_beside.iter().map(canonicalize_ruling_end).collect();
        let existing_beside_canonical: BTreeSet<CanonicalEnd> =
            existing_beside.iter().map(canonicalize_ruling_end).collect();
        derived_beside_canonical.is_subset(&existing_beside_canonical)
            && existing_beside.iter().all(|b| {
                is_wildcard_unsupported_end(b)
                    || derived_beside_canonical.contains(&canonicalize_ruling_end(b))
            })
    };

    if existing_canonical == derived_canonical && beside_ok {
        return Ok((preserved_expect.to_owned(), false));
    }

    let mut rebuilt = derived_records;
    if derived_is_p3_beside {
        if existing_had_nomodel && beside_ok {
            rebuilt.extend(existing_beside);
        } else {
            rebuilt.extend(derived_beside);
        }
    } else if !derived_is_refused {
        for beside in existing_beside {
            if is_wildcard_unsupported_end(&beside) {
                rebuilt.push(beside);
            }
        }
    }

    Ok((render_expect_section_from_ends(&rebuilt), true))
}

// =============================================================================
// Inspecting `end.toml` strict-end / `[[p3]]` metadata and kept `[expect]` cells
// =============================================================================

fn inspect_strict_end_info(end_doc: &toml::Table) -> StrictEndInfo {
    let default_tbl = end_doc.get("default_end").and_then(toml::Value::as_table);
    let has_default_end = default_tbl.is_some();

    let (effective_tbl, p3_under) = if let Some(tbl) = default_tbl {
        (Some(tbl), "default")
    } else if let Some(tbl) = end_doc.get("end").and_then(toml::Value::as_table) {
        (Some(tbl), "strict")
    } else {
        let strict_block = end_doc
            .get("end")
            .and_then(toml::Value::as_array)
            .and_then(|blocks| {
                blocks.iter().filter_map(toml::Value::as_table).find(|tbl| {
                    tbl.get("readings")
                        .and_then(toml::Value::as_array)
                        .is_none_or(Vec::is_empty)
                })
            });
        (strict_block, "strict")
    };

    let is_argued = effective_tbl.is_some_and(|tbl| {
        tbl.contains_key("finals")
            || tbl.contains_key("open")
            || tbl.contains_key("nomodel")
            || tbl.contains_key("refused")
            || tbl.contains_key("unwritable")
            || tbl.contains_key("undetermined")
    });

    let effective_nomodel_ids = effective_tbl
        .and_then(|tbl| tbl.get("nomodel"))
        .and_then(sorted_deduped_strings);

    let has_matching_p3 = effective_nomodel_ids.is_some_and(|eff_ids| {
        end_doc
            .get("p3")
            .and_then(toml::Value::as_array)
            .is_some_and(|records| {
                records
                    .iter()
                    .filter_map(toml::Value::as_table)
                    .any(|rec| {
                        rec.get("under").and_then(toml::Value::as_str) == Some(p3_under)
                            && rec
                                .get("nomodel")
                                .and_then(sorted_deduped_strings)
                                .is_some_and(|rec_ids| rec_ids == eff_ids)
                    })
            })
    });

    StrictEndInfo {
        has_default_end,
        is_argued,
        has_matching_p3,
    }
}

fn sorted_deduped_strings(val: &toml::Value) -> Option<Vec<String>> {
    let arr = val.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(item.as_str()?.to_owned());
    }
    out.sort();
    out.dedup();
    Some(out)
}

fn push_unique(list: &mut Vec<String>, item: String) {
    if !list.iter().any(|existing| existing == &item) {
        list.push(item);
    }
}

fn inspect_expect_section(expect_section: &str) -> KeptExpectSummary {
    let mut summary = KeptExpectSummary::default();
    let Ok(parsed) = toml::from_str::<toml::Table>(expect_section) else {
        return summary;
    };
    let Some(ends) = parsed
        .get("expect")
        .and_then(toml::Value::as_table)
        .and_then(|tbl| tbl.get("ends"))
        .and_then(toml::Value::as_array)
    else {
        return summary;
    };

    for entry in ends {
        let Some(end_tbl) = entry.as_table() else {
            continue;
        };
        let has_requires = end_tbl
            .get("requires")
            .and_then(toml::Value::as_str)
            .is_some_and(|req| !req.trim().is_empty());
        let Some(answer_src) = end_tbl
            .get("cells")
            .and_then(toml::Value::as_table)
            .and_then(|cells| cells.get("answer"))
            .and_then(toml::Value::as_str)
        else {
            continue;
        };

        match parse_ruling_pattern(answer_src) {
            Ok(RulingPattern::Apply { label, args }) => match (label.as_str(), args.as_slice()) {
                ("unsupported", [RulingPattern::Wildcard]) => {
                    summary.ticket_acceptance = KeptTicketAcceptance::Wildcard;
                    push_unique(&mut summary.widening_ticket_cells, "unsupported(_)".to_owned());
                }
                ("unsupported", [RulingPattern::Var(var)]) => {
                    if has_requires {
                        if summary.ticket_acceptance == KeptTicketAcceptance::None {
                            summary.ticket_acceptance = KeptTicketAcceptance::Guarded;
                        }
                        push_unique(
                            &mut summary.widening_ticket_cells,
                            format!("unsupported({var})"),
                        );
                    } else {
                        summary.ticket_acceptance = KeptTicketAcceptance::Wildcard;
                        push_unique(
                            &mut summary.widening_ticket_cells,
                            format!("unsupported({var})"),
                        );
                    }
                }
                ("done", [RulingPattern::Wildcard]) => {
                    summary.beside_kinds.insert(KeptBesideKind::DoneWildcard);
                }
                ("nomodel", [_]) => {
                    summary.has_nomodel = true;
                }
                ("undetermined", [_]) => {
                    summary.beside_kinds.insert(KeptBesideKind::Undetermined);
                }
                ("unwritable", [RulingPattern::Wildcard, RulingPattern::Wildcard]) => {
                    summary
                        .beside_kinds
                        .insert(KeptBesideKind::UnwritableWildcard);
                }
                _ => {}
            },
            Ok(_) => {}
            Err(_) => {
                if answer_src.trim() == "unsupported(_)" {
                    summary.ticket_acceptance = KeptTicketAcceptance::Wildcard;
                    push_unique(&mut summary.widening_ticket_cells, "unsupported(_)".to_owned());
                }
            }
        }
    }

    summary
}

fn detect_boundary_disagreement(
    path: &Path,
    control_id: &str,
    boundary: BoundaryVerdict,
    is_owed: bool,
    has_matching_p3: bool,
    kept: &KeptExpectSummary,
) -> Option<BoundaryExpectDisagreement> {
    if boundary != BoundaryVerdict::Inside || has_matching_p3 {
        return None;
    }
    if !kept.ticket_acceptance.widens_with_ticket() {
        return None;
    }

    let kept_ticket_cells = kept.widening_ticket_cells.clone();
    let cells_list = kept_ticket_cells.join(", ");
    let detail = if is_owed {
        format!(
            "Inside owed control keeps widening ticket cell(s) [{cells_list}] in [expect], hiding N3 debt"
        )
    } else {
        format!(
            "Inside control keeps widening ticket cell(s) [{cells_list}] in [expect], disagreeing with Inside boundary"
        )
    };

    Some(BoundaryExpectDisagreement {
        path: path.to_path_buf(),
        control_id: control_id.to_owned(),
        boundary,
        owed: is_owed,
        kept_ticket_cells,
        detail,
    })
}

fn format_english_list(items: &[&str]) -> String {
    match items {
        [] => String::new(),
        [only] => (*only).to_owned(),
        [first, second] => format!("{first} and {second}"),
        [head @ .., last] => format!("{}, and {last}", head.join(", ")),
    }
}

fn render_boundary_comments(
    out: &mut String,
    boundary: BoundaryVerdict,
    has_matching_p3: bool,
    kept: &KeptExpectSummary,
) {
    let verdict_label = match boundary {
        BoundaryVerdict::Inside => "Inside",
        BoundaryVerdict::Outside => "Outside",
        BoundaryVerdict::Unjudged => "Unjudged",
    };

    if has_matching_p3 && kept.has_p3_beside_cells() {
        let detail = match kept.ticket_acceptance {
            KeptTicketAcceptance::Wildcard => {
                "P3_BESIDE; unsupported(_) is accepted beside the recorded end"
            }
            KeptTicketAcceptance::Guarded => {
                "P3_BESIDE; unsupported(T) for admitted tickets is accepted beside the recorded end"
            }
            KeptTicketAcceptance::None => {
                "P3_BESIDE; beside-record answers are accepted without unsupported(_)"
            }
        };
        let _ = writeln!(out, "# Boundary: {verdict_label} ({detail}).");

        let mut beside_parts = Vec::new();
        if kept.beside_kinds.contains(&KeptBesideKind::DoneWildcard) {
            beside_parts.push("done(_)");
        }
        match kept.ticket_acceptance {
            KeptTicketAcceptance::Wildcard => beside_parts.push("unsupported(_)"),
            KeptTicketAcceptance::Guarded => {
                beside_parts.push("unsupported(T) for admitted tickets");
            }
            KeptTicketAcceptance::None => {}
        }
        if kept.beside_kinds.contains(&KeptBesideKind::Undetermined) {
            beside_parts.push("undetermined(...)");
        }
        if kept
            .beside_kinds
            .contains(&KeptBesideKind::UnwritableWildcard)
        {
            beside_parts.push("unwritable(_, _)");
        }
        let _ = writeln!(
            out,
            "# P3_BESIDE: nomodel beside [[p3]] accepts {} beside the record.",
            format_english_list(&beside_parts),
        );
        return;
    }

    let detail = match (boundary, kept.ticket_acceptance) {
        (BoundaryVerdict::Inside, KeptTicketAcceptance::Wildcard) => {
            "kept [expect] still accepts unsupported(_); disagrees with Inside boundary"
        }
        (BoundaryVerdict::Inside, KeptTicketAcceptance::Guarded) => {
            "kept [expect] still accepts unsupported(T); disagrees with Inside boundary"
        }
        (BoundaryVerdict::Outside | BoundaryVerdict::Unjudged, KeptTicketAcceptance::Wildcard) => {
            "unsupported(_) is accepted beside the recorded end"
        }
        (BoundaryVerdict::Outside | BoundaryVerdict::Unjudged, KeptTicketAcceptance::Guarded) => {
            "unsupported(T) for admitted tickets is accepted beside the recorded end"
        }
        (_, KeptTicketAcceptance::None) => "only the recorded end is accepted",
    };
    let _ = writeln!(out, "# Boundary: {verdict_label} ({detail}).");
}

// =============================================================================
// Canonical rendering
// =============================================================================

fn render_control_expect_toml(
    meta: &ControlMeta,
    is_strict: bool,
    has_matching_p3: bool,
    kept_summary: &KeptExpectSummary,
    readings_expr: &str,
    expect_section: &str,
) -> String {
    let mut out = String::with_capacity(meta.argument.len() + expect_section.len() + 512);
    let _ = writeln!(out, "# A kayo case for kore.k: controls/{}.", meta.control_id);
    out.push_str(
        "# Its text, its start, the module whose theory is read, the hypotheses, and the answer cell kore.k must end with.\n",
    );
    let _ = writeln!(
        out,
        "# Generated by `{GENERATOR_NAME}` from end.toml; do not edit by hand."
    );
    if is_strict && meta.strict_end.has_default_end {
        out.push_str(
            "# Uses end.toml's [default_end] (the end under its named registry defaults).\n",
        );
    }
    render_boundary_comments(&mut out, meta.boundary, has_matching_p3, kept_summary);

    let normalized_arg = meta.argument.replace("\r\n", "\n");
    let trimmed_arg = normalized_arg.trim_matches('\n');
    if !trimmed_arg.is_empty() {
        out.push_str("#\n");
        out.push_str("# Why this end (from end.toml's argument):\n");
        for line in trimmed_arg.lines() {
            let trimmed_end = line.trim_end();
            if trimmed_end.is_empty() {
                out.push_str("#\n");
            } else {
                let _ = writeln!(out, "#   {trimmed_end}");
            }
        }
    }

    out.push_str("\n[inputs]\n");
    let _ = writeln!(
        out,
        "DEF = {{ \"$file\" = {} }}",
        toml_quote_string(&meta.def_filename)
    );
    out.push_str("PGM = { \"$file\" = \"start.kore\" }\n");
    let _ = writeln!(out, "MODULE = {}", toml_quote_string(&meta.module));
    let _ = writeln!(out, "READINGS = {}", toml_quote_string(readings_expr));
    out.push('\n');

    out.push_str(expect_section);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// Renders a structural [`RulingPattern`] into canonical KAST `[expect]` cell syntax.
///
/// Ground patterns delegate directly to [`AnswerTerm::to_expect_cell`], while non-ground patterns
/// (such as `unsupported(_)`, `unsupported(T)`, `done(_)`, or `unwritable(_, _)`) render their
/// wildcards and pattern variables in round-trip-compatible KAST syntax.
#[must_use]
pub fn ruling_pattern_to_expect_cell(pattern: &RulingPattern) -> String {
    if let Some(ground) = pattern.to_ground_answer() {
        return ground.to_expect_cell();
    }
    let mut out = String::new();
    write_ruling_pattern_cell(pattern, &mut out);
    out
}

fn write_ruling_pattern_cell(pattern: &RulingPattern, out: &mut String) {
    if let Some(ground) = pattern.to_ground_answer() {
        out.push_str(&ground.to_expect_cell());
        return;
    }
    match pattern {
        RulingPattern::Wildcard => out.push('_'),
        RulingPattern::Var(name) => out.push_str(name),
        RulingPattern::String(s) => out.push_str(&AnswerTerm::String(s.clone()).to_expect_cell()),
        RulingPattern::Token { value, sort } => {
            out.push_str(
                &AnswerTerm::Token {
                    value: value.clone(),
                    sort: sort.clone(),
                }
                .to_expect_cell(),
            );
        }
        RulingPattern::Set(elems) => match elems.as_slice() {
            [] => out.push_str("`.Set`(.KList)"),
            [only] => {
                out.push_str("`SetItem`(");
                write_ruling_pattern_cell(only, out);
                out.push(')');
            }
            [head, rest @ ..] => {
                for _ in 0..rest.len() {
                    out.push_str("`_Set_`(");
                }
                out.push_str("`SetItem`(");
                write_ruling_pattern_cell(head, out);
                out.push(')');
                for elem in rest {
                    out.push_str(",`SetItem`(");
                    write_ruling_pattern_cell(elem, out);
                    out.push_str("))");
                }
            }
        },
        RulingPattern::Apply { label, args } => {
            write_kast_label(label, out);
            if args.is_empty() {
                out.push_str("(.KList)");
            } else {
                out.push('(');
                for (idx, arg) in args.iter().enumerate() {
                    if idx > 0 {
                        out.push(',');
                    }
                    write_ruling_pattern_cell(arg, out);
                }
                out.push(')');
            }
        }
    }
}

fn write_kast_label(label: &str, out: &mut String) {
    let bare_ok = label.starts_with(|c: char| c.is_ascii_lowercase())
        && label.chars().all(|c| c.is_ascii_alphanumeric());
    if bare_ok {
        out.push_str(label);
        return;
    }
    out.push('`');
    for ch in label.chars() {
        match ch {
            '`' => out.push_str("\\`"),
            '\\' => out.push_str("\\\\"),
            other => out.push(other),
        }
    }
    out.push('`');
}

fn ruling_predicate_to_kast(predicate: &RulingPredicate) -> String {
    match predicate {
        RulingPredicate::SetIn { var, members } => {
            let member_terms: Vec<AnswerTerm> = members
                .iter()
                .map(|m| AnswerTerm::String(m.clone()))
                .collect();
            let set_expr = AnswerTerm::set(member_terms).to_expect_cell();
            format!("`Set:in`({var}, {set_expr})")
        }
    }
}

/// Renders a single [`RulingEnd`] inline TOML table `{ cells = { ... }[, requires = "..."] }`.
#[must_use]
pub fn ruling_end_to_expect_toml(end: &RulingEnd) -> String {
    let mut out = String::from("{ cells = { ");
    for (idx, (cell, pat)) in end.cells.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        let rendered_cell = ruling_pattern_to_expect_cell(pat);
        let _ = write!(out, "{cell} = {}", toml_quote_string(&rendered_cell));
    }
    out.push_str(" }");
    if let Some(req) = &end.requires {
        let req_str = ruling_predicate_to_kast(req);
        let _ = write!(out, ", requires = {}", toml_quote_string(&req_str));
    }
    out.push_str(" }");
    out
}

fn render_expect_section_from_ends(ends: &[RulingEnd]) -> String {
    let rendered_ends: Vec<String> = ends.iter().map(ruling_end_to_expect_toml).collect();
    format!("[expect]\nends = [{}]\n", rendered_ends.join(", "))
}

fn toml_quote_string(value: &str) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    out.push('"');
    for ch in value.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{:04X}", c as u32);
            }
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

// =============================================================================
// Drift classification and concise line diff summary
// =============================================================================

struct SplitSections {
    header_meta: String,
    argument_block: String,
    inputs_block: String,
    expect_block: String,
}

fn split_kore_k_sections(content: &str) -> SplitSections {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Zone {
        HeaderMeta,
        Argument,
        Inputs,
        Expect,
    }

    let normalized = content.replace("\r\n", "\n");
    let mut header_meta = String::new();
    let mut argument_block = String::new();
    let mut inputs_block = String::new();
    let mut expect_block = String::new();
    let mut zone = Zone::HeaderMeta;

    for line in normalized.lines() {
        let trimmed = line.trim();
        if trimmed == "[inputs]" {
            zone = Zone::Inputs;
        } else if trimmed == "[expect]" {
            zone = Zone::Expect;
        } else if zone == Zone::HeaderMeta
            && (trimmed.starts_with("# Why this end") || trimmed.starts_with("#   "))
        {
            zone = Zone::Argument;
        }

        let target = match zone {
            Zone::HeaderMeta => &mut header_meta,
            Zone::Argument => &mut argument_block,
            Zone::Inputs => &mut inputs_block,
            Zone::Expect => &mut expect_block,
        };
        target.push_str(line);
        target.push('\n');
    }

    SplitSections {
        header_meta,
        argument_block,
        inputs_block,
        expect_block,
    }
}

fn extract_argument_prose_lines(argument_block: &str) -> Vec<&str> {
    argument_block
        .lines()
        .filter_map(|line| {
            let trimmed = line.trim();
            if trimmed.starts_with("# Why this end") {
                None
            } else if let Some(rest) = line.strip_prefix("#   ") {
                Some(rest.trim_end())
            } else if trimmed == "#" {
                Some("")
            } else {
                None
            }
        })
        .collect()
}

fn classify_and_diff(
    existing: Option<&str>,
    expected: &str,
    expect_cells_stale: bool,
) -> (Vec<String>, Option<usize>, usize, usize, String) {
    const MAX_PREVIEW_LINES: usize = 3;

    let Some(old_text) = existing else {
        let added = expected.lines().count();
        return (
            vec!["missing file".to_owned()],
            Some(1),
            added,
            0,
            format!("new file ({added} lines)"),
        );
    };

    let old_sections = split_kore_k_sections(old_text);
    let new_sections = split_kore_k_sections(expected);
    let mut reasons = BTreeSet::new();

    if old_text.contains("expect.ts")
        || old_sections.header_meta.trim() != new_sections.header_meta.trim()
    {
        reasons.insert("stale generator header".to_owned());
    }
    if extract_argument_prose_lines(&old_sections.argument_block)
        != extract_argument_prose_lines(&new_sections.argument_block)
    {
        reasons.insert("stale argument prose".to_owned());
    }
    if old_sections.inputs_block.trim() != new_sections.inputs_block.trim() {
        reasons.insert("inputs changed".to_owned());
    }
    if expect_cells_stale {
        reasons.insert("stale [expect] cells".to_owned());
    } else if old_sections.expect_block.trim() != new_sections.expect_block.trim() {
        reasons.insert("expect changed".to_owned());
    }
    if reasons.is_empty() {
        reasons.insert("formatting changed".to_owned());
    }

    let old_norm = old_text.replace("\r\n", "\n");
    let new_norm = expected.replace("\r\n", "\n");
    let old_vec: Vec<&str> = old_norm.lines().collect();
    let new_vec: Vec<&str> = new_norm.lines().collect();

    let mut prefix = 0_usize;
    while prefix < old_vec.len() && prefix < new_vec.len() && old_vec[prefix] == new_vec[prefix] {
        prefix += 1;
    }

    let mut suffix = 0_usize;
    while suffix < old_vec.len().saturating_sub(prefix)
        && suffix < new_vec.len().saturating_sub(prefix)
        && old_vec[old_vec.len() - 1 - suffix] == new_vec[new_vec.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let old_changed = &old_vec[prefix..old_vec.len() - suffix];
    let new_changed = &new_vec[prefix..new_vec.len() - suffix];
    let first_diff_line = if old_changed.is_empty() && new_changed.is_empty() {
        None
    } else {
        Some(prefix + 1)
    };

    let mut summary = String::new();
    let _ = write!(
        summary,
        "line {}: -{} / +{} lines",
        prefix + 1,
        old_changed.len(),
        new_changed.len()
    );
    for line in old_changed.iter().take(MAX_PREVIEW_LINES) {
        let _ = write!(summary, "\n  - {line}");
    }
    if old_changed.len() > MAX_PREVIEW_LINES {
        let _ = write!(
            summary,
            "\n  - ... ({} more removed lines)",
            old_changed.len() - MAX_PREVIEW_LINES
        );
    }
    for line in new_changed.iter().take(MAX_PREVIEW_LINES) {
        let _ = write!(summary, "\n  + {line}");
    }
    if new_changed.len() > MAX_PREVIEW_LINES {
        let _ = write!(
            summary,
            "\n  + ... ({} more added lines)",
            new_changed.len() - MAX_PREVIEW_LINES
        );
    }

    (
        reasons.into_iter().collect(),
        first_diff_line,
        new_changed.len(),
        old_changed.len(),
        summary,
    )
}

#[cfg(test)]
mod tests {
    use std::fs;

    use tempfile::TempDir;

    use kayo_check::flow_gate::parse_ruling_predicate;

    use super::*;

    const SAMPLE_OUTSIDE_KORE: &str = r#"[]
module C6295-SAMPLE
  hooked-sort SortN{} [hook{}("INT.Int")]
  sort SortKItem{} []
  hooked-sort SortL{} [hook{}("LIST.List")]
  sort SortS{} []
  symbol Lblgo{}() : SortS{} [constructor{}()]
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  hooked-symbol Lblmk2{}(SortN{}, SortKItem{}) : SortL{} [function{}(), hook{}("LIST.make"), hook{}("NOSUCH.hook")]
  axiom{} \rewrites{SortS{}}(Lblgo{}(), Lbld{}(Lbla{}())) []
endmodule []
"#;

    const SAMPLE_INSIDE_KORE: &str = r"[]
module MINI-CTRL
  sort SortS{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  axiom{} \rewrites{SortS{}}(Lblgo{}(), Lbld{}(Lbla{}())) []
endmodule []
";

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end test checking stale detection, byte-for-byte expect preservation, and idempotency"
    )]
    fn regenerates_stale_prose_and_preserves_expect_byte_for_byte_and_is_idempotent() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = dir
            .path()
            .join("controls/c6295-k224f-twohook-make-oneway-collapse");
        fs::create_dir_all(&ctrl_dir).expect("mkdir");
        fs::write(
            ctrl_dir.join("c6295-k224f-twohook-make-oneway-collapse.kore"),
            SAMPLE_OUTSIDE_KORE,
        )
        .expect("write kore");
        fs::write(ctrl_dir.join("start.kore"), "Lblgo{}()").expect("write start.kore");
        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "C6295-SAMPLE"
argument = '''
Updated argument prose:
hookOf names LIST.make at mk2 as well.
'''

[[end]]
finals = ['''Lbld{}(Lbla{}())''']
"#,
        )
        .expect("write end.toml");

        let original_expect_line = r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbld\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`kore'Patterns`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList)),`.List{\"kore'Patterns\"}`(.KList)))))" } }, { cells = { answer = "unsupported(_)" } }]"#;

        let stale_kore_k = format!(
            r#"# A kink case of the native kore.k (native/FLOW.toml): native/controls/c6295-k224f-twohook-make-oneway-collapse.
# Its text, its start, the module whose theory is read, the hypotheses, and the answer cell kore.k must end with.
# Written by native/tools/expect.ts from end.toml; do not edit it by hand.
# Outside the boundary (expect.ts's rule BOUNDARY; native/BOUNDARY.toml): unsupported(_) is accepted beside the recorded end.
#
# Why this end (end.toml's argument, by native/tools/expect.ts's rule CONTROLS_ARGUE_THEIR_END):
#   Stale argument prose before update:
#   hookOf answers "" where its hook attributes differ.

[inputs]
DEF = {{ "$file" = "c6295-k224f-twohook-make-oneway-collapse.kore" }}
PGM = {{ "$file" = "start.kore" }}
MODULE = "C6295-SAMPLE"
READINGS = "readings{{}}()"

[expect]
{original_expect_line}
"#
        );
        let expect_path = ctrl_dir.join("kore-k.toml");
        fs::write(&expect_path, &stale_kore_k).expect("write stale kore-k.toml");

        // 1. Check mode reports staleness without modifying disk.
        let check_before = regenerate_control_expect_files(&ctrl_dir, true).expect("check stale");
        assert!(!check_before.is_clean());
        assert_eq!(check_before.checked, 1);
        assert_eq!(check_before.outdated, 1);
        assert_eq!(check_before.updated, 0);
        assert!(
            check_before.changes[0]
                .reasons
                .iter()
                .any(|r| r == "stale generator header"),
            "reasons: {:?}",
            check_before.changes[0].reasons
        );
        assert!(
            check_before.changes[0]
                .reasons
                .iter()
                .any(|r| r == "stale argument prose"),
            "reasons: {:?}",
            check_before.changes[0].reasons
        );
        assert_eq!(
            fs::read_to_string(&expect_path).expect("read after check"),
            stale_kore_k,
            "--check must not touch disk"
        );

        // 2. Write mode updates header and argument prose while keeping `[expect]` byte-for-byte intact.
        let write_report = regenerate_control_expect_files(&ctrl_dir, false).expect("regenerate");
        assert_eq!(write_report.checked, 1);
        assert_eq!(write_report.updated, 1);
        assert_eq!(write_report.unchanged, 0);

        let updated_text = fs::read_to_string(&expect_path).expect("read regenerated kore-k.toml");
        assert!(
            !updated_text.contains("expect.ts"),
            "must not reference nonexistent expect.ts:\n{updated_text}"
        );
        assert!(updated_text.contains("Generated by `kayo kore expect` from end.toml"));
        assert!(updated_text.contains("#   Updated argument prose:"));
        assert!(updated_text.contains("#   hookOf names LIST.make at mk2 as well."));
        assert!(
            !updated_text.contains("Stale argument prose before update"),
            "stale prose must be replaced:\n{updated_text}"
        );
        let expected_expect_tail = format!("[expect]\n{original_expect_line}\n");
        assert!(
            updated_text.ends_with(&expected_expect_tail),
            "expected [expect] block byte-for-byte intact:\n{updated_text}"
        );

        // 3. Re-running `--check` immediately after regeneration reports 0 changes (100% idempotent)
        //    from both the single control dir AND the corpus root.
        let check_after_dir =
            regenerate_control_expect_files(&ctrl_dir, true).expect("re-check control dir");
        assert!(check_after_dir.is_clean(), "report: {check_after_dir:#?}");
        assert_eq!(check_after_dir.checked, 1);
        assert_eq!(check_after_dir.unchanged, 1);
        assert_eq!(check_after_dir.outdated, 0);

        let check_after_root =
            regenerate_control_expect_files(dir.path(), true).expect("re-check corpus root");
        assert!(check_after_root.is_clean(), "report: {check_after_root:#?}");
        assert_eq!(check_after_root.checked, 1);
        assert_eq!(check_after_root.unchanged, 1);
    }

    #[test]
    fn generates_fresh_kore_k_toml_from_end_toml_and_round_trips_expect_cells() {
        let dir = TempDir::new().expect("tempdir");
        fs::write(
            dir.path().join("READINGS.toml"),
            r#"[[hypothesis]]
id = "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"
entry = "t03-applied-rule-blocks"
reading = "undefined-rhs-does-not-block"
point = "t03-applied-rule-blocks"
"#,
        )
        .expect("write READINGS.toml");

        let ctrl_dir = dir.path().join("controls/c9999-fresh-sample");
        fs::create_dir_all(&ctrl_dir).expect("mkdir");
        fs::write(ctrl_dir.join("c9999-fresh-sample.kore"), SAMPLE_INSIDE_KORE)
            .expect("write kore");
        fs::write(ctrl_dir.join("start.kore"), "Lblgo{}()").expect("write start.kore");
        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "MINI-CTRL"
argument = '''
Fresh control with strict default_end and one reading variant.
'''

[[end]]
open = ["kk:t03-applied-rule-blocks"]

[default_end]
defaults = { applied-rule-blocks = "blocks" }
finals = ['Lbld{}(Lbla{}())']

[[end]]
readings = ["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]
finals = ['Lbld{}(Lbla{}())']
"#,
        )
        .expect("write end.toml");

        let check_missing = regenerate_control_expect_files(&ctrl_dir, true).expect("check fresh");
        assert!(!check_missing.is_clean());
        assert_eq!(check_missing.checked, 2);
        assert_eq!(check_missing.outdated, 2);
        assert!(!ctrl_dir.join("kore-k.toml").exists());

        let generated = regenerate_control_expect_files(&ctrl_dir, false).expect("generate fresh");
        assert_eq!(generated.checked, 2);
        assert_eq!(generated.updated, 2);

        let strict_path = ctrl_dir.join("kore-k.toml");
        let reading_path =
            ctrl_dir.join("kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml");
        assert!(strict_path.is_file());
        assert!(reading_path.is_file());

        let strict_text = fs::read_to_string(&strict_path).expect("read strict");
        assert!(strict_text.contains("[default_end]"));
        assert!(strict_text.contains(r#"READINGS = "readings{}()""#));

        let reading_text = fs::read_to_string(&reading_path).expect("read reading variant");
        assert!(
            reading_text.contains(
                r#"READINGS = "readings{}(\"kk:t03-applied-rule-blocks#undefined-rhs-does-not-block\")""#
            ),
            "reading_text:\n{reading_text}"
        );

        // Verify generated TOML parses and its `[expect]` cells round-trip through `parse_ruling_pattern`.
        for text in [&strict_text, &reading_text] {
            let doc: toml::Table = toml::from_str(text).expect("valid generated toml");
            let ends = doc["expect"]["ends"].as_array().expect("ends array");
            assert!(!ends.is_empty());
            for end in ends {
                let answer = end["cells"]["answer"].as_str().expect("answer string");
                parse_ruling_pattern(answer).expect("generated answer cell parses cleanly");
            }
        }

        // Immediately idempotent under `--check`.
        let recheck = regenerate_control_expect_files(&ctrl_dir, true).expect("recheck fresh");
        assert!(recheck.is_clean(), "recheck: {recheck:#?}");
    }

    #[test]
    fn ruling_pattern_and_predicate_renderers_round_trip() {
        let patterns = [
            RulingPattern::Apply {
                label: "unsupported".to_owned(),
                args: vec![RulingPattern::Wildcard],
            },
            RulingPattern::Apply {
                label: "unsupported".to_owned(),
                args: vec![RulingPattern::Var("T".to_owned())],
            },
            RulingPattern::Apply {
                label: "unwritable".to_owned(),
                args: vec![RulingPattern::Wildcard, RulingPattern::Wildcard],
            },
            RulingPattern::Apply {
                label: "done".to_owned(),
                args: vec![RulingPattern::Wildcard],
            },
        ];
        for pat in &patterns {
            let rendered = ruling_pattern_to_expect_cell(pat);
            let reparsed = parse_ruling_pattern(&rendered).expect("reparse rendered pattern");
            assert_eq!(&reparsed, pat, "rendered: {rendered}");
        }

        let pred = RulingPredicate::SetIn {
            var: "T".to_owned(),
            members: BTreeSet::from(["KK-A".to_owned(), "KK-B".to_owned()]),
        };
        let rendered_pred = ruling_predicate_to_kast(&pred);
        let reparsed_pred = parse_ruling_predicate(&rendered_pred).expect("reparse predicate");
        assert_eq!(reparsed_pred, pred);
    }

    fn write_test_control(
        root: &Path,
        control_id: &str,
        def_kore: &str,
        start_kore: &str,
        end_toml: &str,
        expect_ends_line: &str,
    ) -> PathBuf {
        let ctrl_dir = root.join("controls").join(control_id);
        fs::create_dir_all(&ctrl_dir).expect("mkdir control");
        fs::write(ctrl_dir.join(format!("{control_id}.kore")), def_kore).expect("write kore");
        fs::write(ctrl_dir.join("start.kore"), start_kore).expect("write start.kore");
        fs::write(ctrl_dir.join("end.toml"), end_toml).expect("write end.toml");
        let kore_k_path = ctrl_dir.join("kore-k.toml");
        fs::write(
            &kore_k_path,
            format!(
                "# stale header\n\n[inputs]\nDEF = {{ \"$file\" = \"{control_id}.kore\" }}\nPGM = {{ \"$file\" = \"start.kore\" }}\nMODULE = \"M\"\nREADINGS = \"readings{{}}()\"\n\n[expect]\n{expect_ends_line}\n"
            ),
        )
        .expect("write kore-k.toml");
        ctrl_dir
    }

    #[test]
    fn outside_without_unsupported_records_only_recorded_end_and_no_disagreement() {
        assert_eq!(
            evaluate_boundary(SAMPLE_OUTSIDE_KORE, "C6295-SAMPLE", "Lblgo{}()").0,
            BoundaryVerdict::Outside
        );
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c1332-outside-no-unsupported",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            r#"module = "C6295-SAMPLE"
argument = "Outside control whose kept [expect] only accepts the recorded end."
[[end]]
refused = "kk:t807-string-literal-control-character"
"#,
            r#"ends = [{ cells = { answer = "refused(#token(\"\\\"kk:t807-string-literal-control-character\\\"\",\"String\"))" } }]"#,
        );

        let write_report = regenerate_control_expect_files(&ctrl_dir, false).expect("write");
        assert!(
            write_report.boundary_disagreements.is_empty(),
            "tighter Outside control must not be flagged: {write_report:#?}"
        );
        let text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read");
        assert!(
            text.contains("# Boundary: Outside (only the recorded end is accepted).\n"),
            "unexpected header:\n{text}"
        );
        assert!(
            !text.contains("# P3_BESIDE:"),
            "non-P3 control must not emit P3_BESIDE:\n{text}"
        );

        let check_report = regenerate_control_expect_files(&ctrl_dir, true).expect("check");
        assert!(check_report.is_clean(), "report: {check_report:#?}");
    }

    fn assert_curated_file_refused(control_id: &str, expect_body: &str) {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            control_id,
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            r#"module = "C6295-SAMPLE"
argument = "Curated [expect] must never be replaced when it cannot be read."
[[end]]
refused = "kk:t807-string-literal-control-character"
"#,
            expect_body,
        );
        let kore_k = ctrl_dir.join("kore-k.toml");
        let before = fs::read_to_string(&kore_k).expect("read before");
        for check_mode in [true, false] {
            let err = regenerate_control_expect_files(&ctrl_dir, check_mode)
                .expect_err("malformed curated kore-k.toml must fail closed");
            assert!(
                err.to_string()
                    .contains("refusing to regenerate malformed curated"),
                "unexpected error: {err}"
            );
            assert_eq!(
                fs::read_to_string(&kore_k).expect("read after"),
                before,
                "curated file must be left untouched"
            );
        }
    }

    #[test]
    fn malformed_curated_expect_toml_fails_closed() {
        assert_curated_file_refused(
            "c1333-malformed-expect",
            r#"ends = [{ cells = { answer = "refused(_)" }"#,
        );
    }

    #[test]
    fn unparseable_curated_expect_cell_fails_closed() {
        assert_curated_file_refused(
            "c1336-bad-cell",
            r#"ends = [{ cells = { answer = "refused((" } }]"#,
        );
    }

    #[test]
    fn non_contiguous_curated_expect_fails_closed() {
        assert_curated_file_refused(
            "c1334-split-expect",
            "ends = [{ cells = { answer = \"refused(_)\" } }]\n[expect.extra]\nnote = 1",
        );
    }

    #[test]
    fn non_string_curated_readings_fails_closed() {
        let body = "ends = [{ cells = { answer = \"refused(_)\" } }]";
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c1335-bad-readings",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            "module = \"C6295-SAMPLE\"\nargument = \"READINGS must be a string.\"\n[[end]]\nrefused = \"kk:t807-string-literal-control-character\"\n",
            body,
        );
        let kore_k = ctrl_dir.join("kore-k.toml");
        let text = fs::read_to_string(&kore_k)
            .expect("read")
            .replace("READINGS = \"readings{}()\"", "READINGS = 7");
        fs::write(&kore_k, &text).expect("rewrite READINGS");
        let err = regenerate_control_expect_files(&ctrl_dir, false)
            .expect_err("non-string READINGS must fail closed");
        assert!(err.to_string().contains("READINGS"), "unexpected error: {err}");
        assert_eq!(fs::read_to_string(&kore_k).expect("read after"), text);
    }

    #[test]
    fn outside_with_unsupported_records_unsupported_accepted_and_no_disagreement() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c6295-outside-with-unsupported",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            r#"module = "C6295-SAMPLE"
argument = "Outside control keeping unsupported(_) beside the recorded end."
[[end]]
finals = ['Lbld{}(Lbla{}())']
"#,
            r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbld\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`kore'Patterns`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList)),`.List{\"kore'Patterns\"}`(.KList)))))" } }, { cells = { answer = "unsupported(_)" } }]"#,
        );

        let write_report = regenerate_control_expect_files(&ctrl_dir, false).expect("write");
        assert!(write_report.boundary_disagreements.is_empty());
        let text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read");
        assert!(
            text.contains(
                "# Boundary: Outside (unsupported(_) is accepted beside the recorded end).\n"
            ),
            "unexpected header:\n{text}"
        );

        let check_report = regenerate_control_expect_files(&ctrl_dir, true).expect("check");
        assert!(check_report.is_clean(), "report: {check_report:#?}");
    }

    #[test]
    fn outside_and_inside_p3_beside_preserve_p3_note_from_kept_cells() {
        let dir = TempDir::new().expect("tempdir");
        let p3_end_toml = r#"module = "C6295-SAMPLE"
argument = "Nomodel beside [[p3]] record (c102 shape)."
[[end]]
nomodel = ["kk:t35-set-concat-overlap"]
[[p3]]
nomodel = ["kk:t35-set-concat-overlap"]
under = "strict"
evidence = "argued"
"#;
        let p3_expect = r#"ends = [{ cells = { answer = "nomodel(`SetItem`(#token(\"\\\"kk:t35-set-concat-overlap\\\"\",\"String\")))" } }, { cells = { answer = "done(_)" } }, { cells = { answer = "unsupported(T)" }, requires = "`Set:in`(T,`SetItem`(#token(\"\\\"unsupported:outside-boundary\\\"\",\"String\")))" }, { cells = { answer = "undetermined(#token(\"\\\"kk:t423-unstated-fact-conditional-end (7)\\\"\",\"String\"))" } }]"#;

        // c102 shape: Outside + [[p3]] keeping done(_), guarded unsupported(T), undetermined(...).
        let c102_dir = write_test_control(
            dir.path(),
            "c102-p3-outside",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            p3_end_toml,
            p3_expect,
        );
        let c102_write = regenerate_control_expect_files(&c102_dir, false).expect("write c102");
        assert!(c102_write.boundary_disagreements.is_empty());
        let c102_text = fs::read_to_string(c102_dir.join("kore-k.toml")).expect("read c102");
        assert!(
            c102_text.contains("# Boundary: Outside (P3_BESIDE; unsupported(T) for admitted tickets is accepted beside the recorded end).\n"),
            "c102 header:\n{c102_text}"
        );
        assert!(
            c102_text.contains("# P3_BESIDE: nomodel beside [[p3]] accepts done(_), unsupported(T) for admitted tickets, and undetermined(...) beside the record.\n"),
            "c102 P3_BESIDE line:\n{c102_text}"
        );
        assert!(
            regenerate_control_expect_files(&c102_dir, true)
                .expect("check c102")
                .is_clean()
        );

        // c6288 shape: Outside + [[p3]] also keeping unwritable(_, _).
        let c6288_expect = r#"ends = [{ cells = { answer = "nomodel(`SetItem`(#token(\"\\\"kk:t35-set-concat-overlap\\\"\",\"String\")))" } }, { cells = { answer = "done(_)" } }, { cells = { answer = "unsupported(T)" }, requires = "`Set:in`(T,`SetItem`(#token(\"\\\"unsupported:outside-boundary\\\"\",\"String\")))" }, { cells = { answer = "undetermined(#token(\"\\\"kk:t423-unstated-fact-conditional-end (7)\\\"\",\"String\"))" } }, { cells = { answer = "unwritable(_,_)" } }]"#;
        let c6288_dir = write_test_control(
            dir.path(),
            "c6288-p3-unwritable",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            p3_end_toml,
            c6288_expect,
        );
        regenerate_control_expect_files(&c6288_dir, false).expect("write c6288");
        let c6288_text = fs::read_to_string(c6288_dir.join("kore-k.toml")).expect("read c6288");
        assert!(
            c6288_text.contains("# P3_BESIDE: nomodel beside [[p3]] accepts done(_), unsupported(T) for admitted tickets, undetermined(...), and unwritable(_, _) beside the record.\n"),
            "c6288 P3_BESIDE line:\n{c6288_text}"
        );

        // c106 shape: Inside + [[p3]] is ruled (not owed), so guarded unsupported(T) is NOT a disagreement.
        let c106_end_toml = r#"module = "MINI-CTRL"
argument = "Inside nomodel beside [[p3]] record (c106 shape)."
[[end]]
nomodel = ["kk:t35-set-concat-overlap"]
[[p3]]
nomodel = ["kk:t35-set-concat-overlap"]
under = "strict"
evidence = "argued"
"#;
        let c106_dir = write_test_control(
            dir.path(),
            "c106-p3-inside",
            SAMPLE_INSIDE_KORE,
            "Lblgo{}()",
            c106_end_toml,
            p3_expect,
        );
        let c106_write = regenerate_control_expect_files(&c106_dir, false).expect("write c106");
        assert!(
            c106_write.boundary_disagreements.is_empty(),
            "Inside P3_BESIDE control is not owed and must not disagree: {c106_write:#?}"
        );
        let c106_text = fs::read_to_string(c106_dir.join("kore-k.toml")).expect("read c106");
        assert!(
            c106_text.contains("# Boundary: Inside (P3_BESIDE; unsupported(T) for admitted tickets is accepted beside the recorded end).\n"),
            "c106 header:\n{c106_text}"
        );
        assert!(
            regenerate_control_expect_files(&c106_dir, true)
                .expect("check c106")
                .is_clean()
        );

        // c9802 shape: [[p3]] in end.toml, but kept [expect] only keeps nomodel(...) with no beside cells.
        let c9802_dir = write_test_control(
            dir.path(),
            "c9802-p3-nomodel-only",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            p3_end_toml,
            r#"ends = [{ cells = { answer = "nomodel(`SetItem`(#token(\"\\\"kk:t35-set-concat-overlap\\\"\",\"String\")))" } }]"#,
        );
        regenerate_control_expect_files(&c9802_dir, false).expect("write c9802");
        let c9802_text = fs::read_to_string(c9802_dir.join("kore-k.toml")).expect("read c9802");
        assert!(
            c9802_text.contains("# Boundary: Outside (only the recorded end is accepted).\n"),
            "c9802 header:\n{c9802_text}"
        );
        assert!(
            !c9802_text.contains("# P3_BESIDE:"),
            "c9802 keeps no beside cells so must not claim P3_BESIDE:\n{c9802_text}"
        );
    }

    #[test]
    fn inside_owed_with_unsupported_flags_disagreement_and_fails_check_even_when_up_to_date() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c9660-inside-with-unsupported",
            SAMPLE_INSIDE_KORE,
            "Lblgo{}()",
            r#"module = "MINI-CTRL"
argument = "Inside owed control whose kept [expect] still accepts unsupported(_) (c9660 shape)."
[[end]]
open = ["kk:t197-overload-ctor"]
[default_end]
finals = ['Lbld{}(Lbla{}())']
defaults = { overload-covered-arguments = "overload-equal" }
"#,
            r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbld\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`kore'Patterns`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList)),`.List{\"kore'Patterns\"}`(.KList)))))" } }, { cells = { answer = "unsupported(_)" } }]"#,
        );

        // Write mode updates the # Boundary: line truthfully AND reports the disagreement.
        let write_report = regenerate_control_expect_files(&ctrl_dir, false).expect("write");
        assert_eq!(write_report.updated, 1);
        assert_eq!(write_report.boundary_disagreements.len(), 1);
        let d = &write_report.boundary_disagreements[0];
        assert_eq!(d.control_id, "c9660-inside-with-unsupported");
        assert_eq!(d.boundary, BoundaryVerdict::Inside);
        assert!(d.owed, "expected Inside strict default_end finals to be owed");
        assert_eq!(d.kept_ticket_cells, vec!["unsupported(_)"]);
        assert!(d.detail.contains("hiding N3 debt"), "detail: {}", d.detail);
        assert!(!write_report.is_clean());

        let text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read");
        assert!(
            text.contains("# Boundary: Inside (kept [expect] still accepts unsupported(_); disagrees with Inside boundary).\n"),
            "unexpected header:\n{text}"
        );

        // Re-running `--check`: file bytes are up to date (outdated == 0), YET is_clean() MUST be false!
        let check_report = regenerate_control_expect_files(&ctrl_dir, true).expect("check");
        assert_eq!(check_report.unchanged, 1);
        assert_eq!(check_report.outdated, 0);
        assert_eq!(check_report.boundary_disagreements.len(), 1);
        assert!(
            !check_report.is_clean(),
            "Inside owed control accepting unsupported(_) must fail --check"
        );
    }

    #[test]
    fn inside_owed_without_unsupported_is_clean_and_has_no_disagreement() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c1000-inside-clean",
            SAMPLE_INSIDE_KORE,
            "Lblgo{}()",
            r#"module = "MINI-CTRL"
argument = "Inside owed control accepting only the recorded end."
[[end]]
finals = ['Lbld{}(Lbla{}())']
"#,
            r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbld\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`kore'Patterns`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList)),`.List{\"kore'Patterns\"}`(.KList)))))" } }]"#,
        );

        let write_report = regenerate_control_expect_files(&ctrl_dir, false).expect("write");
        assert!(write_report.boundary_disagreements.is_empty());
        let text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read");
        assert!(
            text.contains("# Boundary: Inside (only the recorded end is accepted).\n"),
            "unexpected header:\n{text}"
        );

        let check_report = regenerate_control_expect_files(&ctrl_dir, true).expect("check");
        assert!(check_report.is_clean(), "report: {check_report:#?}");
        assert!(check_report.boundary_disagreements.is_empty());
    }

    #[test]
    fn unjudged_derives_boundary_comment_from_kept_cells() {
        let dir = TempDir::new().expect("tempdir");
        // Unreadable start pattern causes evaluate_boundary -> BoundaryVerdict::Unjudged.
        let with_unsup = write_test_control(
            dir.path(),
            "c1-unjudged-with-unsup",
            SAMPLE_INSIDE_KORE,
            "(((",
            r#"module = "MINI-CTRL"
argument = "Unjudged control keeping unsupported(_)."
[[end]]
finals = ['Lbla{}()']
"#,
            r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList))))" } }, { cells = { answer = "unsupported(_)" } }]"#,
        );
        regenerate_control_expect_files(&with_unsup, false).expect("write with_unsup");
        let text_with = fs::read_to_string(with_unsup.join("kore-k.toml")).expect("read");
        assert!(
            text_with.contains(
                "# Boundary: Unjudged (unsupported(_) is accepted beside the recorded end).\n"
            ),
            "unexpected header:\n{text_with}"
        );
        assert!(
            regenerate_control_expect_files(&with_unsup, true)
                .expect("check with_unsup")
                .is_clean()
        );

        let without_unsup = write_test_control(
            dir.path(),
            "c8841-unjudged-without-unsup",
            SAMPLE_INSIDE_KORE,
            "(((",
            r#"module = "MINI-CTRL"
argument = "Unjudged control accepting only the recorded end."
[[end]]
finals = ['Lbla{}()']
"#,
            r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList))))" } }]"#,
        );
        regenerate_control_expect_files(&without_unsup, false).expect("write without_unsup");
        let text_without = fs::read_to_string(without_unsup.join("kore-k.toml")).expect("read");
        assert!(
            text_without.contains("# Boundary: Unjudged (only the recorded end is accepted).\n"),
            "unexpected header:\n{text_without}"
        );
        assert!(
            regenerate_control_expect_files(&without_unsup, true)
                .expect("check without_unsup")
                .is_clean()
        );
    }

    #[test]
    fn report_json_round_trips_and_deserializes_legacy_payload_without_disagreements() {
        let legacy_json = r#"{
            "target": "/tmp/controls",
            "check_mode": true,
            "controls_scanned": 1,
            "checked": 1,
            "unchanged": 1,
            "updated": 0,
            "outdated": 0,
            "changes": []
        }"#;
        let parsed: ControlGenReport =
            serde_json::from_str(legacy_json).expect("legacy report JSON must deserialize");
        assert!(parsed.boundary_disagreements.is_empty());
        assert!(parsed.is_clean());
    }

    #[test]
    fn nomodel_id_list_edit_detected_by_check_and_fixed_by_write_preserving_p3_beside() {
        let dir = TempDir::new().expect("tempdir");
        let old_end_toml = r#"module = "MINI-CTRL"
argument = "c9472 before edit: nomodel names t836 alone."
[[end]]
nomodel = ["kk:t836-written-facts-no-denotation"]
[[p3]]
nomodel = ["kk:t836-written-facts-no-denotation"]
under = "strict"
evidence = "argued"
"#;
        let old_expect = r#"ends = [{ cells = { answer = "nomodel(`SetItem`(#token(\"\\\"kk:t836-written-facts-no-denotation\\\"\",\"String\")))" } }, { cells = { answer = "done(_)" } }, { cells = { answer = "unsupported(T)" }, requires = "`Set:in`(T,`SetItem`(#token(\"\\\"unsupported:outside-boundary\\\"\",\"String\")))" }, { cells = { answer = "undetermined(#token(\"\\\"kk:t423-unstated-fact-conditional-end (7)\\\"\",\"String\"))" } }]"#;

        let ctrl_dir = write_test_control(
            dir.path(),
            "c9472-nomodel-id-edit",
            SAMPLE_INSIDE_KORE,
            "Lblgo{}()",
            old_end_toml,
            old_expect,
        );
        regenerate_control_expect_files(&ctrl_dir, false).expect("normalize initial");
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("initial clean")
                .is_clean()
        );

        let updated_end_toml = r#"module = "MINI-CTRL"
argument = "c9472 after edit: nomodel names both t396 and t836."
[[end]]
nomodel = ["kk:t396-ctor-attribute-alone", "kk:t836-written-facts-no-denotation"]
[[p3]]
nomodel = ["kk:t396-ctor-attribute-alone", "kk:t836-written-facts-no-denotation"]
under = "strict"
evidence = "argued"
"#;
        fs::write(ctrl_dir.join("end.toml"), updated_end_toml).expect("edit end.toml");
        let before_kore_k = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read before");

        let check_stale = regenerate_control_expect_files(&ctrl_dir, true).expect("check stale");
        assert!(!check_stale.is_clean(), "report: {check_stale:#?}");
        assert_eq!(check_stale.outdated, 1);
        assert_eq!(check_stale.updated, 0);
        assert!(
            check_stale.changes[0]
                .reasons
                .iter()
                .any(|r| r == "stale [expect] cells"),
            "reasons: {:?}",
            check_stale.changes[0].reasons
        );
        assert_eq!(
            fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read unchanged"),
            before_kore_k
        );

        let fixed = regenerate_control_expect_files(&ctrl_dir, false).expect("write fix");
        assert_eq!((fixed.outdated, fixed.updated), (1, 1));
        assert!(fixed.boundary_disagreements.is_empty());

        let after_kore_k = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read after");
        let parsed_ends = parse_expect_section_ends(
            &extract_valid_expect_section(&after_kore_k)
                .expect("well-formed kore-k.toml")
                .expect("expect section"),
        )
        .expect("parse updated ends");
        assert!(
            after_kore_k.contains("kk:t396-ctor-attribute-alone")
                && after_kore_k.contains("kk:t836-written-facts-no-denotation")
                && after_kore_k.contains("unsupported:outside-boundary"),
            "updated [expect] must include both nomodel ids and preserved ticket set:\n{after_kore_k}"
        );
        let (records, beside) = partition_record_and_beside_ends(&parsed_ends);
        assert_eq!((records.len(), beside.len()), (3, 3));

        let recheck = regenerate_control_expect_files(&ctrl_dir, true).expect("recheck after fix");
        assert!(recheck.is_clean(), "report: {recheck:#?}");
        assert_eq!((recheck.outdated, recheck.unchanged), (0, 1));

        fs::write(ctrl_dir.join("end.toml"), old_end_toml).expect("revert end.toml");
        let check_reverted =
            regenerate_control_expect_files(&ctrl_dir, true).expect("check reverted");
        assert_eq!(check_reverted.outdated, 1);
        assert!(
            check_reverted.changes[0]
                .reasons
                .iter()
                .any(|r| r == "stale [expect] cells")
        );
        regenerate_control_expect_files(&ctrl_dir, false).expect("fix reverted");
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("clean after revert")
                .is_clean()
        );
    }

    #[test]
    fn finals_edit_on_outside_control_regenerates_done_and_preserves_unsupported() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c6295-finals-edit",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            r#"module = "C6295-SAMPLE"
argument = "Initial final Lbld(Lbla)."
[[end]]
finals = ['Lbld{}(Lbla{}())']
"#,
            r#"ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbld\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`kore'Patterns`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList)),`.List{\"kore'Patterns\"}`(.KList)))))" } }, { cells = { answer = "unsupported(_)" } }]"#,
        );
        regenerate_control_expect_files(&ctrl_dir, false).expect("normalize");
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("clean initial")
                .is_clean()
        );

        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "C6295-SAMPLE"
argument = "Updated final Lbla."
[[end]]
finals = ['Lbla{}()']
"#,
        )
        .expect("edit end.toml");

        let check = regenerate_control_expect_files(&ctrl_dir, true).expect("check stale finals");
        assert!(!check.is_clean());
        assert_eq!(check.outdated, 1);
        assert!(
            check.changes[0]
                .reasons
                .iter()
                .any(|r| r == "stale [expect] cells"),
            "reasons: {:?}",
            check.changes[0].reasons
        );

        let fixed = regenerate_control_expect_files(&ctrl_dir, false).expect("write fix");
        assert_eq!(fixed.updated, 1);
        let text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read");
        assert!(
            text.contains(r#"#token(\"Lbla\",\"KoreId\")"#) && !text.contains("Lbld"),
            "done(...) must reflect edited finals:\n{text}"
        );
        assert!(
            text.contains(r#"answer = "unsupported(_)""#),
            "Outside unsupported(_) beside cell must be preserved:\n{text}"
        );

        let recheck = regenerate_control_expect_files(&ctrl_dir, true).expect("recheck");
        assert!(recheck.is_clean(), "recheck: {recheck:#?}");
    }

    #[test]
    fn p3_beside_c102_shape_edit_preserves_p3_beside_and_unwritable_cells() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c6288-p3-edit-preserves-beside",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            r#"module = "C6295-SAMPLE"
argument = "P3_BESIDE with unwritable(_, _)."
[[end]]
nomodel = ["kk:t35-set-concat-overlap"]
[[p3]]
nomodel = ["kk:t35-set-concat-overlap"]
under = "strict"
evidence = "argued"
"#,
            r#"ends = [{ cells = { answer = "nomodel(`SetItem`(#token(\"\\\"kk:t35-set-concat-overlap\\\"\",\"String\")))" } }, { cells = { answer = "done(_)" } }, { cells = { answer = "unsupported(T)" }, requires = "`Set:in`(T,`SetItem`(#token(\"\\\"unsupported:outside-boundary\\\"\",\"String\")))" }, { cells = { answer = "undetermined(#token(\"\\\"kk:t423-unstated-fact-conditional-end (7)\\\"\",\"String\"))" } }, { cells = { answer = "unwritable(_,_)" } }]"#,
        );
        regenerate_control_expect_files(&ctrl_dir, false).expect("normalize");
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("clean")
                .is_clean()
        );

        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "C6295-SAMPLE"
argument = "P3_BESIDE with updated nomodel ids."
[[end]]
nomodel = ["kk:t35-set-concat-overlap", "kk:t396-ctor-attribute-alone"]
[[p3]]
nomodel = ["kk:t35-set-concat-overlap", "kk:t396-ctor-attribute-alone"]
under = "strict"
evidence = "argued"
"#,
        )
        .expect("edit end.toml");

        let check = regenerate_control_expect_files(&ctrl_dir, true).expect("check");
        assert_eq!(check.outdated, 1);
        assert!(
            check.changes[0]
                .reasons
                .iter()
                .any(|r| r == "stale [expect] cells")
        );

        regenerate_control_expect_files(&ctrl_dir, false).expect("write");
        let text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read");
        let parsed_ends =
            parse_expect_section_ends(
                &extract_valid_expect_section(&text)
                    .expect("well-formed kore-k.toml")
                    .expect("expect"),
            )
            .expect("parse ends");
        let (records, beside) = partition_record_and_beside_ends(&parsed_ends);
        assert_eq!(records.len(), 3, "records: {records:#?}");
        assert_eq!(beside.len(), 4, "beside: {beside:#?}");
        assert!(text.contains(r#"answer = "done(_)""#));
        assert!(text.contains(r#"answer = "unsupported(T)""#));
        assert!(text.contains("kk:t423-unstated-fact-conditional-end (7)"));
        assert!(text.contains(r#"answer = "unwritable(_,_)"#));
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("recheck")
                .is_clean()
        );
    }

    #[test]
    fn kind_transitions_and_set_order_and_alpha_invariance_work_cleanly() {
        let dir = TempDir::new().expect("tempdir");
        let ctrl_dir = write_test_control(
            dir.path(),
            "c9001-transitions",
            SAMPLE_OUTSIDE_KORE,
            "Lblgo{}()",
            r#"module = "C6295-SAMPLE"
argument = "Starts as two finals."
[[end]]
finals = ['Lbla{}()', 'Lbld{}(Lbla{}())']
"#,
            r#"ends = [{ cells = { answer = "done(`_Set_`(`SetItem`(`kore'App`(#token(\"Lbld\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`kore'Patterns`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList)),`.List{\"kore'Patterns\"}`(.KList)))),`SetItem`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList)))))" } }, { cells = { answer = "unsupported(_)" } }]"#,
        );
        regenerate_control_expect_files(&ctrl_dir, false).expect("normalize");
        // Reversed finals order in end.toml vs kore-k.toml is semantically equal -> clean.
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("order-invariant check")
                .is_clean()
        );

        // Switching from finals + unsupported(_) to refused drops unsupported(_).
        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "C6295-SAMPLE"
argument = "Now refused."
[[end]]
refused = "kk:t807-string-literal-control-character"
"#,
        )
        .expect("switch to refused");
        let check_ref = regenerate_control_expect_files(&ctrl_dir, true).expect("check refused");
        assert_eq!(check_ref.outdated, 1);
        assert!(
            check_ref.changes[0]
                .reasons
                .iter()
                .any(|r| r == "stale [expect] cells")
        );
        regenerate_control_expect_files(&ctrl_dir, false).expect("write refused");
        let ref_text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read refused");
        assert!(ref_text.contains("refused("));
        assert!(
            !ref_text.contains("unsupported(_)"),
            "refused control must not keep unsupported(_):\n{ref_text}"
        );
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("clean refused")
                .is_clean()
        );

        // Switching to nomodel + [[p3]] and then back to finals drops stale P3-only beside cells.
        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "C6295-SAMPLE"
argument = "Now nomodel with p3."
[[end]]
nomodel = ["kk:t35-set-concat-overlap"]
[[p3]]
nomodel = ["kk:t35-set-concat-overlap"]
under = "strict"
evidence = "argued"
"#,
        )
        .expect("switch to nomodel");
        regenerate_control_expect_files(&ctrl_dir, false).expect("write nomodel");
        let nomodel_text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read nomodel");
        assert!(nomodel_text.contains("nomodel("));
        assert!(nomodel_text.contains("done(_)"));

        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "C6295-SAMPLE"
argument = "Back to finals without p3."
[[end]]
finals = ['Lbla{}()']
"#,
        )
        .expect("switch back to finals");
        regenerate_control_expect_files(&ctrl_dir, false).expect("write finals");
        let finals_text = fs::read_to_string(ctrl_dir.join("kore-k.toml")).expect("read finals");
        assert!(
            !finals_text.contains("done(_)"),
            "stale P3 done(_) cell must not remain on finals control:\n{finals_text}"
        );
        assert!(
            !finals_text.contains("undetermined("),
            "stale P3 undetermined cell must not remain on finals control:\n{finals_text}"
        );
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("clean finals")
                .is_clean()
        );
    }

    #[test]
    fn default_end_reading_variant_and_alpha_equivalence_are_handled() {
        let dir = TempDir::new().expect("tempdir");
        fs::write(
            dir.path().join("READINGS.toml"),
            r#"[[hypothesis]]
id = "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"
entry = "t03-applied-rule-blocks"
reading = "undefined-rhs-does-not-block"
point = "t03-applied-rule-blocks"
"#,
        )
        .expect("write READINGS.toml");

        let ctrl_dir = dir.path().join("controls/c9002-variants-and-alpha");
        fs::create_dir_all(&ctrl_dir).expect("mkdir");
        fs::write(ctrl_dir.join("c9002-variants-and-alpha.kore"), SAMPLE_INSIDE_KORE)
            .expect("write kore");
        fs::write(ctrl_dir.join("start.kore"), "Lblgo{}()").expect("write start.kore");
        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "MINI-CTRL"
argument = "Strict default_end + reading variant."

[[end]]
open = ["kk:t03-applied-rule-blocks"]

[default_end]
defaults = { applied-rule-blocks = "blocks" }
finals = ['\exists{SortS{}}(X:SortS{}, Lbld{}(X:SortS{}))']

[[end]]
readings = ["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]
finals = ['Lbla{}()']
"#,
        )
        .expect("write end.toml");

        regenerate_control_expect_files(&ctrl_dir, false).expect("generate fresh");
        let strict_path = ctrl_dir.join("kore-k.toml");
        let reading_path =
            ctrl_dir.join("kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml");

        // Replacing alpha-normalized bound var `VarAlpha0` with `X` in kore-k.toml is alpha-equivalent -> clean.
        let strict_text = fs::read_to_string(&strict_path).expect("read strict");
        assert!(strict_text.contains("VarAlpha0"));
        let renamed_bound = strict_text.replace("VarAlpha0", "X");
        fs::write(&strict_path, &renamed_bound).expect("write renamed bound var");
        let alpha_check = regenerate_control_expect_files(&ctrl_dir, true).expect("check alpha");
        assert!(alpha_check.is_clean(), "alpha-equivalent bound var must not drift: {alpha_check:#?}");

        // Editing the reading variant's finals AND removing [default_end] (falling back to open) are both caught.
        fs::write(
            ctrl_dir.join("end.toml"),
            r#"module = "MINI-CTRL"
argument = "Strict open (no default_end) + updated reading variant."

[[end]]
open = ["kk:t03-applied-rule-blocks"]

[[end]]
readings = ["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]
finals = ['Lbld{}(Lbla{}())']
"#,
        )
        .expect("edit end.toml");

        let stale = regenerate_control_expect_files(&ctrl_dir, true).expect("check stale");
        assert_eq!(stale.outdated, 2, "both strict and reading files must be stale: {stale:#?}");
        for ch in &stale.changes {
            assert!(
                ch.reasons.iter().any(|r| r == "stale [expect] cells"),
                "change reasons: {:?}",
                ch.reasons
            );
        }

        let fixed = regenerate_control_expect_files(&ctrl_dir, false).expect("fix both");
        assert_eq!(fixed.updated, 2);
        let new_strict = fs::read_to_string(&strict_path).expect("read new strict");
        let new_reading = fs::read_to_string(&reading_path).expect("read new reading");
        assert!(new_strict.contains("open("), "strict must now be open:\n{new_strict}");
        assert!(new_reading.contains("Lbld"), "reading must now reflect Lbld:\n{new_reading}");
        assert!(
            regenerate_control_expect_files(&ctrl_dir, true)
                .expect("clean after fix")
                .is_clean()
        );
    }

    #[test]
    fn real_c9472_control_passes_check_cleanly() {
        let c9472_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kore/controls/c9472-owise-value-conclusion-wrapped-fact-first");
        if !c9472_dir.is_dir() {
            return;
        }
        let report =
            regenerate_control_expect_files(&c9472_dir, true).expect("check real c9472 control");
        assert!(report.is_clean(), "c9472 report: {report:#?}");
        assert_eq!(report.checked, 1);
        assert_eq!(report.unchanged, 1);
        assert_eq!(report.outdated, 0);
    }
}

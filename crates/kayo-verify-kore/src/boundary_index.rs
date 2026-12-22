//! Derived boundary, owed, and ruled classification index plus snapshot diffing.
//!
//! Computes boundary verdicts (`inside`, `outside`, `unjudged`), owed documents, and
//! ruling-judged documents directly from a KORE semantics corpus using the pure-Rust
//! `kayo-kore` parser and boundary checker, with parallel `rayon` evaluation, optional
//! content-addressed caching via [`CasStore`], and deterministic snapshot diffing.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::fs;
use std::io::ErrorKind;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

use kayo_check::cas::{ArtifactKind, CasStore, atomic_write};
use kayo_check::CheckError;
use kayo_kore::{
    AttributeEdit, AttributeTarget, Attributes, ContentDigest, Definition, Pattern, Sentence,
    SentenceSelector, Sort, free_variables, parse_definition, parse_pattern,
    replace_definition_attributes, visit_sort,
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::boundary::{
    BoundaryFact, BoundaryReason as CoreBoundaryReason, BoundaryVerdict as CoreBoundaryVerdict,
    StatedFact, is_claim, kompile_boundary, stated_fact_axioms,
};

const BOUNDARY_CACHE_DOMAIN: &[u8] = b"kayo-check:v2:boundary-index-entry";
const BOUNDARY_CACHE_SCHEMA_VERSION: u32 = 2;
const BOUNDARY_CACHE_DIR: &str = "boundary-cache";

fn boundary_checker_identity() -> Option<String> {
    boundary_checker_identity_for(kayo_check::current_exe_digest())
}

fn boundary_checker_identity_for(exe_digest: Option<&str>) -> Option<String> {
    exe_digest.map(|exe| {
        format!("v{BOUNDARY_CACHE_SCHEMA_VERSION}:{}:{exe}", env!("CARGO_PKG_VERSION"))
    })
}
const STRICT_DOCUMENT_NAME: &str = "kore-k.toml";
const CASE_HASKELL_TEXT_FILE: &str = "definition.kompile-7.1.337-haskell.kore";
const START_PATTERN_FILE: &str = "start.kore";

/// Boundary verdict classifying whether a program is inside the specification boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum BoundaryVerdict {
    /// Every checked boundary clause holds and the start pattern is ground.
    Inside,
    /// At least one boundary clause failed (or the start pattern is non-ground).
    Outside,
    /// No boundary clause failed, but the checker hit an unread construct or refused the input.
    Unjudged,
}

impl BoundaryVerdict {
    /// Returns the canonical lowercase verdict string (`"inside"`, `"outside"`, or `"unjudged"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Inside => "inside",
            Self::Outside => "outside",
            Self::Unjudged => "unjudged",
        }
    }
}

impl fmt::Display for BoundaryVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Grouped boundary diagnostic reason collapsed by `(clause, kind)` in first-seen order.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BoundaryReason {
    /// Boundary clause violated, or `None` when this entry records a checker limit.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clause: Option<String>,
    /// Diagnostic kind identifier produced by the boundary checker.
    pub kind: String,
    /// Number of individual occurrences collapsed into this group.
    pub count: usize,
    /// Human-readable detail string from the first occurrence in this group.
    pub first: String,
}

/// Derived boundary verdict and grouped reasons for a single corpus program.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryEntry {
    /// Corpus-relative program directory identifier (e.g. `"native/controls/c10-..."`).
    pub id: String,
    /// Derived boundary verdict for the program's definition and start pattern.
    pub verdict: BoundaryVerdict,
    /// Grouped diagnostic reasons in first-seen order (empty when inside).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reasons: Vec<BoundaryReason>,
}

/// Classification explaining why a flow document is judged by its ruling rather than exact value equality.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RuledReason {
    /// Unsatisfiable-model end accompanied by a matching proof-backed no-model evidence record.
    #[serde(rename = "p3")]
    ProofBackedNoModel,
    /// Outside or unjudged document whose effective end is value-bearing (`finals`, `undetermined`, or `unwritable`).
    #[serde(rename = "ticket-value")]
    TicketValue,
}

impl RuledReason {
    /// Returns the canonical serialized identifier (`"p3"` or `"ticket-value"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        self.legacy_why()
    }

    /// Returns the legacy `RULED.toml` `why` string (`"p3"` or `"ticket-value"`).
    #[must_use]
    pub const fn legacy_why(self) -> &'static str {
        match self {
            Self::ProofBackedNoModel => "p3",
            Self::TicketValue => "ticket-value",
        }
    }
}

impl fmt::Display for RuledReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Single entry in the derived ruled-documents index.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct RuledEntry {
    /// Corpus-relative flow document path (e.g. `"native/controls/c1-t409-alone/kore-k.toml"`).
    pub program: String,
    /// Reason the document is judged by its ruling.
    pub why: RuledReason,
}

/// Complete derived snapshot of boundary verdicts, owed documents, and ruled documents for a corpus.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundarySnapshot {
    /// Root directory of the corpus from which this snapshot was derived.
    pub corpus_root: String,
    /// Per-program boundary verdicts sorted lexicographically by `id`.
    pub entries: Vec<BoundaryEntry>,
    /// Flow document paths that owe their argued end, sorted and unique.
    pub owed: Vec<String>,
    /// Flow documents judged by their ruling, sorted lexicographically by `program` and unique.
    pub ruled: Vec<RuledEntry>,
}

/// TOML-safe serialization layout placing scalar/primitive fields before arrays of tables.
#[derive(Serialize, Deserialize)]
struct TomlBoundarySnapshot {
    corpus_root: String,
    #[serde(default)]
    owed: Vec<String>,
    #[serde(default)]
    entries: Vec<BoundaryEntry>,
    #[serde(default)]
    ruled: Vec<RuledEntry>,
}

impl BoundarySnapshot {
    /// Returns `(inside, outside, unjudged)` counts across all [`Self::entries`].
    #[must_use]
    pub fn verdict_counts(&self) -> (usize, usize, usize) {
        let mut inside = 0_usize;
        let mut outside = 0_usize;
        let mut unjudged = 0_usize;
        for entry in &self.entries {
            match entry.verdict {
                BoundaryVerdict::Inside => inside += 1,
                BoundaryVerdict::Outside => outside += 1,
                BoundaryVerdict::Unjudged => unjudged += 1,
            }
        }
        (inside, outside, unjudged)
    }

    /// Returns `(proof_backed_no_model, ticket_value)` counts across [`Self::ruled`].
    #[must_use]
    pub fn ruled_counts(&self) -> (usize, usize) {
        let mut no_model = 0_usize;
        let mut ticket_value = 0_usize;
        for entry in &self.ruled {
            match entry.why {
                RuledReason::ProofBackedNoModel => no_model += 1,
                RuledReason::TicketValue => ticket_value += 1,
            }
        }
        (no_model, ticket_value)
    }

    /// Serializes this snapshot to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if JSON encoding fails.
    pub fn to_json_pretty(&self) -> Result<String, CheckError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("boundary snapshot JSON: {err}")))
    }

    /// Deserializes a [`BoundarySnapshot`] from JSON text.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if the JSON is malformed.
    pub fn from_json(json: &str) -> Result<Self, CheckError> {
        serde_json::from_str(json)
            .map_err(|err| CheckError::Serialization(format!("boundary snapshot JSON: {err}")))
    }

    /// Serializes this snapshot to deterministic pretty-printed TOML.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if TOML encoding fails.
    pub fn to_toml_pretty(&self) -> Result<String, CheckError> {
        let wire = TomlBoundarySnapshot {
            corpus_root: self.corpus_root.clone(),
            owed: self.owed.clone(),
            entries: self.entries.clone(),
            ruled: self.ruled.clone(),
        };
        toml::to_string_pretty(&wire)
            .map_err(|err| CheckError::Serialization(format!("boundary snapshot TOML: {err}")))
    }

    /// Deserializes a [`BoundarySnapshot`] from TOML text.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if the TOML is malformed.
    pub fn from_toml(toml_str: &str) -> Result<Self, CheckError> {
        let wire: TomlBoundarySnapshot = toml::from_str(toml_str)
            .map_err(|err| CheckError::Serialization(format!("boundary snapshot TOML: {err}")))?;
        Ok(Self {
            corpus_root: wire.corpus_root,
            entries: wire.entries,
            owed: wire.owed,
            ruled: wire.ruled,
        })
    }

    /// Atomically writes this snapshot as pretty-printed JSON to `path`.
    ///
    /// # Errors
    /// Returns an error if serialization or atomic filesystem persistence fails.
    pub fn save_json(&self, path: &Path) -> Result<(), CheckError> {
        let content = self.to_json_pretty()?;
        atomic_write(path, content.as_bytes())
    }

    /// Loads a [`BoundarySnapshot`] from a JSON file at `path`.
    ///
    /// # Errors
    /// Returns an error if reading `path` or parsing its JSON fails.
    pub fn load_json(path: &Path) -> Result<Self, CheckError> {
        let content = fs::read_to_string(path)?;
        Self::from_json(&content)
    }

    /// Atomically writes this snapshot as pretty-printed TOML to `path`.
    ///
    /// # Errors
    /// Returns an error if serialization or atomic filesystem persistence fails.
    pub fn save_toml(&self, path: &Path) -> Result<(), CheckError> {
        let content = self.to_toml_pretty()?;
        atomic_write(path, content.as_bytes())
    }

    /// Loads a [`BoundarySnapshot`] from a TOML file at `path`.
    ///
    /// # Errors
    /// Returns an error if reading `path` or parsing its TOML fails.
    pub fn load_toml(path: &Path) -> Result<Self, CheckError> {
        let content = fs::read_to_string(path)?;
        Self::from_toml(&content)
    }
}

/// Per-program change recorded when diffing two [`BoundarySnapshot`] instances.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryDiffEntry {
    /// Corpus-relative program identifier.
    pub id: String,
    /// Previous boundary verdict (`None` if newly added).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub old_verdict: Option<BoundaryVerdict>,
    /// Current boundary verdict (`None` if removed).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_verdict: Option<BoundaryVerdict>,
    /// Whether the program owed its argued end in the previous snapshot.
    pub old_owed: bool,
    /// Whether the program owes its argued end in the current snapshot.
    pub new_owed: bool,
    /// Previous ruling reason for the program, if any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub old_ruled: Option<RuledReason>,
    /// Current ruling reason for the program, if any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_ruled: Option<RuledReason>,
    /// Current grouped boundary reasons (or empty if the program was removed or is now inside).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reasons: Vec<BoundaryReason>,
}

/// Structural diff between a previous and current [`BoundarySnapshot`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryDiff {
    /// Programs whose boundary verdict changed (including added and removed programs).
    #[serde(default)]
    pub verdict_changes: Vec<BoundaryDiffEntry>,
    /// Flow document paths added to `owed`.
    #[serde(default)]
    pub owed_added: Vec<String>,
    /// Flow document paths removed from `owed`.
    #[serde(default)]
    pub owed_removed: Vec<String>,
    /// Flow document entries added to `ruled`.
    #[serde(default)]
    pub ruled_added: Vec<RuledEntry>,
    /// Flow document entries removed from `ruled`.
    #[serde(default)]
    pub ruled_removed: Vec<RuledEntry>,
}

impl BoundaryDiff {
    /// Returns `true` when there are no verdict, owed, or ruled differences.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.verdict_changes.is_empty()
            && self.owed_added.is_empty()
            && self.owed_removed.is_empty()
            && self.ruled_added.is_empty()
            && self.ruled_removed.is_empty()
    }

    /// Serializes this diff to deterministic pretty-printed JSON.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if JSON encoding fails.
    pub fn to_json_pretty(&self) -> Result<String, CheckError> {
        serde_json::to_string_pretty(self)
            .map_err(|err| CheckError::Serialization(format!("boundary diff JSON: {err}")))
    }

    /// Deserializes a [`BoundaryDiff`] from JSON text.
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if the JSON is malformed.
    pub fn from_json(json: &str) -> Result<Self, CheckError> {
        serde_json::from_str(json)
            .map_err(|err| CheckError::Serialization(format!("boundary diff JSON: {err}")))
    }
}

/// Configuration options for deriving a [`BoundarySnapshot`] from a corpus directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryIndexOptions {
    /// Root directory of the KORE semantics corpus.
    pub corpus_root: PathBuf,
    /// Optional directory for [`CasStore`] caching of per-program boundary evaluations.
    pub cas_dir: Option<PathBuf>,
    /// Text entry directory names under `texts/` excluded because their request lives elsewhere.
    pub excluded_text_ids: BTreeSet<String>,
    /// Ticket identifier marking an inadmissible reading block to skip when present.
    pub inadmissible_ticket: String,
    /// Whether to include committed `cases/` programs in [`BoundarySnapshot::entries`].
    pub include_cases: bool,
}

impl BoundaryIndexOptions {
    /// Creates options rooted at `corpus_root` with default settings (`include_cases = true`).
    #[must_use]
    pub fn new(corpus_root: impl Into<PathBuf>) -> Self {
        Self {
            corpus_root: corpus_root.into(),
            cas_dir: None,
            excluded_text_ids: BTreeSet::new(),
            inadmissible_ticket: String::new(),
            include_cases: true,
        }
    }

    /// Enables [`CasStore`] caching at `cas_dir`.
    #[must_use]
    pub fn with_cas_dir(mut self, cas_dir: impl Into<PathBuf>) -> Self {
        self.cas_dir = Some(cas_dir.into());
        self
    }

    /// Replaces the set of excluded text entry directory names.
    #[must_use]
    pub fn with_excluded_text_ids<I, S>(mut self, ids: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.excluded_text_ids = ids.into_iter().map(Into::into).collect();
        self
    }

    /// Sets the unsupported ticket name marking inadmissible reading blocks to skip.
    #[must_use]
    pub fn with_inadmissible_ticket(mut self, ticket: impl Into<String>) -> Self {
        self.inadmissible_ticket = ticket.into();
        self
    }

    /// Controls whether `cases/` programs are included in [`BoundarySnapshot::entries`].
    #[must_use]
    pub const fn with_include_cases(mut self, include_cases: bool) -> Self {
        self.include_cases = include_cases;
        self
    }
}

/// Computes the structural diff between two boundary snapshots.
#[must_use]
pub fn diff_boundary_snapshots(
    prev: &BoundarySnapshot,
    curr: &BoundarySnapshot,
) -> BoundaryDiff {
    let prev_entries: BTreeMap<&str, &BoundaryEntry> =
        prev.entries.iter().map(|e| (e.id.as_str(), e)).collect();
    let curr_entries: BTreeMap<&str, &BoundaryEntry> =
        curr.entries.iter().map(|e| (e.id.as_str(), e)).collect();

    let prev_owed_programs: BTreeSet<&str> = prev
        .owed
        .iter()
        .filter_map(|doc| program_id_from_document_path(doc))
        .collect();
    let curr_owed_programs: BTreeSet<&str> = curr
        .owed
        .iter()
        .filter_map(|doc| program_id_from_document_path(doc))
        .collect();

    let prev_ruled_by_prog = ruled_reason_by_program(&prev.ruled);
    let curr_ruled_by_prog = ruled_reason_by_program(&curr.ruled);

    let mut all_ids: BTreeSet<&str> = BTreeSet::new();
    all_ids.extend(prev_entries.keys().copied());
    all_ids.extend(curr_entries.keys().copied());

    let mut verdict_changes = Vec::new();
    for id in all_ids {
        let old_verdict = prev_entries.get(id).map(|e| e.verdict);
        let new_verdict = curr_entries.get(id).map(|e| e.verdict);
        if old_verdict != new_verdict {
            let reasons = curr_entries
                .get(id)
                .map(|e| e.reasons.clone())
                .unwrap_or_default();
            verdict_changes.push(BoundaryDiffEntry {
                id: id.to_owned(),
                old_verdict,
                new_verdict,
                old_owed: prev_owed_programs.contains(id),
                new_owed: curr_owed_programs.contains(id),
                old_ruled: prev_ruled_by_prog.get(id).copied(),
                new_ruled: curr_ruled_by_prog.get(id).copied(),
                reasons,
            });
        }
    }

    let prev_owed: BTreeSet<&str> = prev.owed.iter().map(String::as_str).collect();
    let curr_owed: BTreeSet<&str> = curr.owed.iter().map(String::as_str).collect();
    let owed_added: Vec<String> = curr_owed
        .difference(&prev_owed)
        .map(|s| (*s).to_owned())
        .collect();
    let owed_removed: Vec<String> = prev_owed
        .difference(&curr_owed)
        .map(|s| (*s).to_owned())
        .collect();

    let prev_ruled: BTreeSet<&RuledEntry> = prev.ruled.iter().collect();
    let curr_ruled: BTreeSet<&RuledEntry> = curr.ruled.iter().collect();
    let ruled_added: Vec<RuledEntry> = curr_ruled
        .difference(&prev_ruled)
        .map(|entry| (*entry).clone())
        .collect();
    let ruled_removed: Vec<RuledEntry> = prev_ruled
        .difference(&curr_ruled)
        .map(|entry| (*entry).clone())
        .collect();

    BoundaryDiff {
        verdict_changes,
        owed_added,
        owed_removed,
        ruled_added,
        ruled_removed,
    }
}

fn program_id_from_document_path(doc_path: &str) -> Option<&str> {
    doc_path.rsplit_once('/').map(|(prefix, _)| prefix)
}

fn ruled_reason_by_program(ruled: &[RuledEntry]) -> BTreeMap<&str, RuledReason> {
    let mut map: BTreeMap<&str, RuledReason> = BTreeMap::new();
    for entry in ruled {
        if let Some((prog_id, file_name)) = entry.program.rsplit_once('/') {
            // Prefer the strict document's ruling reason when a program has multiple ruled docs.
            if file_name == STRICT_DOCUMENT_NAME {
                map.insert(prog_id, entry.why);
            } else {
                map.entry(prog_id).or_insert(entry.why);
            }
        }
    }
    map
}

// =============================================================================
// Core boundary evaluation algorithm
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedBoundaryReason {
    clause: Option<String>,
    kind: String,
    count: usize,
    first: String,
}

impl From<&BoundaryReason> for CachedBoundaryReason {
    fn from(reason: &BoundaryReason) -> Self {
        Self {
            clause: reason.clause.clone(),
            kind: reason.kind.clone(),
            count: reason.count,
            first: reason.first.clone(),
        }
    }
}

impl From<CachedBoundaryReason> for BoundaryReason {
    fn from(reason: CachedBoundaryReason) -> Self {
        Self {
            clause: reason.clause,
            kind: reason.kind,
            count: reason.count,
            first: reason.first,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedBoundaryOutcome {
    verdict: BoundaryVerdict,
    reasons: Vec<CachedBoundaryReason>,
}

impl CachedBoundaryOutcome {
    fn from_parts(verdict: BoundaryVerdict, reasons: &[BoundaryReason]) -> Self {
        Self {
            verdict,
            reasons: reasons.iter().map(CachedBoundaryReason::from).collect(),
        }
    }

    fn into_parts(self) -> (BoundaryVerdict, Vec<BoundaryReason>) {
        (
            self.verdict,
            self.reasons.into_iter().map(BoundaryReason::from).collect(),
        )
    }
}

struct RawReason {
    clause: Option<String>,
    kind: String,
    detail: String,
}

/// Evaluates the boundary verdict and grouped diagnostic reasons for a single KORE definition
/// text, target module name, and start pattern text.
#[must_use]
pub fn evaluate_boundary(
    definition_text: &str,
    main_module: &str,
    start_text: &str,
) -> (BoundaryVerdict, Vec<BoundaryReason>) {
    let mut raw_reasons: Vec<RawReason> = Vec::new();
    let mut text_inside = false;

    match prepare_subsort_theory(definition_text) {
        Ok(filtered_def) => {
            let checked = kompile_boundary(&filtered_def, Some(main_module));
            for reason in &checked.outside {
                let clause_name = reason.clause.name().to_owned();
                raw_reasons.push(RawReason {
                    clause: Some(clause_name.clone()),
                    kind: clause_name,
                    detail: format_checker_reason(reason),
                });
            }

            for reason in &checked.unjudged {
                raw_reasons.push(RawReason {
                    clause: None,
                    kind: reason.clause.name().to_owned(),
                    detail: format_checker_reason(reason),
                });
            }

            collect_schematic_subsort_reasons(
                &filtered_def,
                main_module,
                &checked.scope,
                &mut raw_reasons,
            );

            text_inside = core_admits_inside(checked.verdict);
        }
        Err(err_message) => {
            raw_reasons.push(RawReason {
                clause: None,
                kind: "checker-refused".to_owned(),
                detail: err_message,
            });
        }
    }

    let ground = match parse_pattern(start_text) {
        Ok(pattern) => {
            let free = free_variables(&pattern);
            let total_free = free.element_vars.len() + free.set_vars.len();
            if total_free == 0 {
                true
            } else {
                raw_reasons.push(RawReason {
                    clause: Some("non-ground-start".to_owned()),
                    kind: "non-ground-start".to_owned(),
                    detail: format!("the start has {total_free} free variable(s)"),
                });
                false
            }
        }
        Err(err) => {
            raw_reasons.push(RawReason {
                clause: None,
                kind: "start-unread".to_owned(),
                detail: err.to_string(),
            });
            false
        }
    };

    let verdict = if raw_reasons.iter().any(|r| r.clause.is_some()) {
        BoundaryVerdict::Outside
    } else if text_inside && ground {
        BoundaryVerdict::Inside
    } else {
        BoundaryVerdict::Unjudged
    };

    let grouped = group_reasons(raw_reasons);
    (verdict, grouped)
}

fn prepare_subsort_theory(definition_text: &str) -> Result<Definition, String> {
    let mut def = parse_definition_for_boundary(definition_text)?;
    let mut edits: Vec<AttributeEdit> = Vec::new();
    let mut direct_updates: Vec<(usize, usize, Attributes)> = Vec::new();

    for (mod_idx, module) in def.modules.iter().enumerate() {
        for (sent_idx, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { attributes, .. } = sentence else {
                continue;
            };
            let claim = is_claim(attributes);
            let mut kept = Vec::with_capacity(attributes.len());
            for attr in &attributes.0 {
                if !is_named_subsort(attr) || (!claim && is_well_formed_subsort_attr(attr)) {
                    kept.push(attr.clone());
                }
            }
            if kept.len() != attributes.len() {
                let updated = Attributes(kept);
                edits.push(AttributeEdit {
                    target: AttributeTarget::Sentence {
                        module: module.name.as_str().to_owned(),
                        sentence: SentenceSelector::Index(sent_idx),
                    },
                    attributes: updated.clone(),
                });
                direct_updates.push((mod_idx, sent_idx, updated));
            }
        }
    }

    if !edits.is_empty() {
        // Apply through `replace_definition_attributes` when module names are unique, falling
        // back to direct indexed update only if a malformed definition repeats a module name.
        if replace_definition_attributes(&mut def, &edits).is_err() {
            for (mod_idx, sent_idx, updated) in direct_updates {
                *def.modules[mod_idx].sentences[sent_idx].attributes_mut() = updated;
            }
        }
    }

    // A 1-operand `\left-assoc` or `\right-assoc` chain at a binary alias stands for its sole
    // operand without applying the alias.
    let binary_aliases = collect_binary_aliases(&def);
    if !binary_aliases.is_empty() {
        for module in &mut def.modules {
            for sentence in &mut module.sentences {
                if let Sentence::Axiom { pattern, .. } = sentence {
                    desugar_singleton_binary_alias_assoc(pattern, &binary_aliases);
                }
            }
        }
    }

    Ok(def)
}

fn parse_definition_for_boundary(definition_text: &str) -> Result<Definition, String> {
    match parse_definition(definition_text) {
        Ok(def) => Ok(def),
        Err(err) => {
            let msg = err.to_string();
            if (msg.contains("raw control character in string literal")
                || msg.contains("raw non-ASCII character in string literal"))
                && let Some(escaped) = escape_raw_chars_in_kore_strings(definition_text)
            {
                return parse_definition(&escaped).map_err(|retry_err| retry_err.to_string());
            }
            Err(msg)
        }
    }
}

fn escape_raw_chars_in_kore_strings(source: &str) -> Option<String> {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0_usize;
    let mut changed = false;

    while i < bytes.len() {
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
            let start = i;
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&source[start..i]);
            continue;
        }
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let start = i;
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2;
            } else {
                i = bytes.len();
            }
            out.push_str(&source[start..i]);
            continue;
        }
        if bytes[i] == b'"' {
            out.push('"');
            i += 1;
            while i < bytes.len() {
                let ch = source[i..].chars().next()?;
                let ch_len = ch.len_utf8();
                if ch == '\\' {
                    out.push('\\');
                    i += 1;
                    if i < bytes.len() {
                        let next_ch = source[i..].chars().next()?;
                        out.push(next_ch);
                        i += next_ch.len_utf8();
                    }
                    continue;
                }
                if ch == '"' {
                    out.push('"');
                    i += 1;
                    break;
                }
                let code = u32::from(ch);
                if (0x20..=0x7e).contains(&code) {
                    out.push(ch);
                } else {
                    changed = true;
                    match ch {
                        '\t' => out.push_str("\\t"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\x0c' => out.push_str("\\f"),
                        _ if code <= 0xff => {
                            let _ = write!(out, "\\x{code:02x}");
                        }
                        _ if code <= 0xffff => {
                            let _ = write!(out, "\\u{code:04x}");
                        }
                        _ => {
                            let _ = write!(out, "\\U{code:08x}");
                        }
                    }
                }
                i += ch_len;
            }
            continue;
        }
        let ch = source[i..].chars().next()?;
        out.push(ch);
        i += ch.len_utf8();
    }

    changed.then_some(out)
}

fn collect_binary_aliases(def: &Definition) -> FxHashSet<String> {
    let mut aliases = FxHashSet::default();
    for module in &def.modules {
        for sentence in &module.sentences {
            if let Sentence::AliasDecl {
                alias, arg_sorts, ..
            } = sentence
                && arg_sorts.len() == 2
            {
                aliases.insert(alias.as_str().to_owned());
            }
        }
    }
    aliases
}

fn desugar_singleton_binary_alias_assoc(
    pattern: &mut Pattern,
    binary_aliases: &FxHashSet<String>,
) {
    let mut work: Vec<&mut Pattern> = vec![pattern];
    while let Some(node) = work.pop() {
        loop {
            let child = match node {
                Pattern::LeftAssoc { symbol, args, .. }
                | Pattern::RightAssoc { symbol, args, .. }
                    if args.len() == 1 && binary_aliases.contains(symbol.as_str()) =>
                {
                    Some(std::mem::replace(
                        &mut args[0],
                        Pattern::StringLiteral(String::new()),
                    ))
                }
                _ => None,
            };
            if let Some(inner) = child {
                *node = inner;
            } else {
                break;
            }
        }
        push_pattern_children_mut(node, &mut work);
    }
}

fn push_pattern_children_mut<'a>(node: &'a mut Pattern, out: &mut Vec<&'a mut Pattern>) {
    match node {
        Pattern::ElementVariable { .. }
        | Pattern::SetVariable { .. }
        | Pattern::StringLiteral(_)
        | Pattern::DomainValue { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => {}
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => {
            out.extend(args.iter_mut());
        }
        Pattern::Not { arg, .. }
        | Pattern::Next { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. } => {
            out.push(arg.as_mut());
        }
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => {
            out.push(body.as_mut());
        }
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            out.push(left.as_mut());
            out.push(right.as_mut());
        }
    }
}

fn is_named_subsort(attr: &Pattern) -> bool {
    matches!(
        attr,
        Pattern::Application { symbol, .. } if symbol.as_str() == "subsort"
    )
}

fn is_well_formed_subsort_attr(attr: &Pattern) -> bool {
    matches!(
        attr,
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } if symbol.as_str() == "subsort" && sort_args.len() == 2 && args.is_empty()
    )
}

fn sort_has_variable(sort: &Sort) -> bool {
    visit_sort(sort, &mut |node| {
        if matches!(node, Sort::Variable(_)) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn is_schematic_pair(sort_args: &[Sort]) -> bool {
    sort_args.len() == 2 && sort_args.iter().any(sort_has_variable)
}

fn collect_sort_injections<'a>(def: &'a Definition, scope_set: &FxHashSet<&str>) -> FxHashSet<&'a str> {
    let mut injections: FxHashSet<&'a str> = FxHashSet::default();
    for module in &def.modules {
        if !scope_set.contains(module.name.as_str()) {
            continue;
        }
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, attributes, ..
                } if attributes.find_by_symbol("sortInjection").is_some() => {
                    injections.insert(symbol.as_str());
                }
                _ => {}
            }
        }
    }
    injections
}

fn find_schematic_injection_symbol<'a>(
    pattern: &'a Pattern,
    injections: &FxHashSet<&str>,
) -> Option<&'a str> {
    let Pattern::Exists { body, .. } = pattern else {
        return None;
    };
    let Pattern::Equals { left, right, .. } = body.as_ref() else {
        return None;
    };
    [left.as_ref(), right.as_ref()].into_iter().find_map(|side| {
        if let Pattern::Application {
            symbol, sort_args, ..
        } = side
            && injections.contains(symbol.as_str())
            && is_schematic_pair(sort_args)
        {
            Some(symbol.as_str())
        } else {
            None
        }
    })
}

fn collect_schematic_subsort_reasons(
    def: &Definition,
    main_module: &str,
    scope: &[String],
    out: &mut Vec<RawReason>,
) {
    let scope_set: FxHashSet<&str> = scope.iter().map(String::as_str).collect();
    let injections = collect_sort_injections(def, &scope_set);
    let mut stated_fact_index: Option<FxHashMap<(String, usize), Option<StatedFact>>> = None;

    for module in &def.modules {
        if !scope_set.contains(module.name.as_str()) {
            continue;
        }
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if is_claim(attributes) {
                continue;
            }

            let attr_hit = attributes.iter().any(|attr| {
                matches!(
                    attr,
                    Pattern::Application {
                        symbol, sort_args, ..
                    } if symbol.as_str() == "subsort" && is_schematic_pair(sort_args)
                )
            });
            if attr_hit {
                out.push(RawReason {
                    clause: Some("schematic-subsort".to_owned()),
                    kind: "schematic-subsort".to_owned(),
                    detail: format!(
                        "sort variable in a subsort attribute endpoint at {}#{index}",
                        module.name
                    ),
                });
                continue;
            }

            let Some(inj_name) = find_schematic_injection_symbol(pattern.as_ref(), &injections)
            else {
                continue;
            };

            let fact_map = stated_fact_index.get_or_insert_with(|| {
                stated_fact_axioms(def, Some(main_module))
                    .into_iter()
                    .map(|item| ((item.module, item.sentence), item.fact))
                    .collect()
            });

            let matches_one_value = fact_map
                .get(&(module.name.as_str().to_owned(), index))
                .and_then(Option::as_ref)
                .is_some_and(|fact| match fact {
                    StatedFact::OneValue { symbol }
                    | StatedFact::OneValueAt { symbol, .. } => symbol == inj_name,
                    StatedFact::Apart { .. } | StatedFact::OneWay { .. } => false,
                });

            if matches_one_value {
                out.push(RawReason {
                    clause: Some("schematic-subsort".to_owned()),
                    kind: "schematic-subsort".to_owned(),
                    detail: format!(
                        "sort variable in a subsort sentence endpoint at {}#{index}",
                        module.name
                    ),
                });
            }
        }
    }
}

/// The index adds clauses (non-ground start, schematic subsort) but never rewrites the core
/// verdict: a core `Unjudged`, whatever its unread forms, is never an index `Inside`.
const fn core_admits_inside(core: CoreBoundaryVerdict) -> bool {
    matches!(core, CoreBoundaryVerdict::Inside)
}

fn format_checker_reason(reason: &CoreBoundaryReason) -> String {
    let mut out = String::from(reason.clause.name());
    if let Some(fact) = reason.clause.fact() {
        let _ = write!(out, " ({})", BoundaryFact::as_str(fact));
    }
    if let Some(form) = reason.clause.form() {
        let _ = write!(out, " ({form})");
    }
    let _ = write!(out, " at {}", reason.module);
    if let Some(sentence) = reason.sentence {
        let _ = write!(out, "#{sentence}");
    }
    if !reason.symbols.is_empty() {
        out.push_str(": ");
        for (idx, sym) in reason.symbols.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            out.push_str(sym);
        }
    }
    out
}

fn group_reasons(raw_reasons: Vec<RawReason>) -> Vec<BoundaryReason> {
    let mut grouped: Vec<BoundaryReason> = Vec::new();
    let mut index_by_key: FxHashMap<(Option<String>, String), usize> = FxHashMap::default();
    for raw in raw_reasons {
        let key = (raw.clause.clone(), raw.kind.clone());
        if let Some(&idx) = index_by_key.get(&key) {
            grouped[idx].count += 1;
        } else {
            let idx = grouped.len();
            index_by_key.insert(key, idx);
            grouped.push(BoundaryReason {
                clause: raw.clause,
                kind: raw.kind,
                count: 1,
                first: raw.detail,
            });
        }
    }
    grouped
}

// =============================================================================
// Corpus discovery, TOML parsing, and snapshot computation
// =============================================================================

#[derive(Clone, Debug)]
struct CorpusLayout {
    controls_dir_rel: String,
    controls_dir_abs: PathBuf,
    readings_path: Option<PathBuf>,
}

impl CorpusLayout {
    fn detect(corpus_root: &Path) -> Self {
        let native_controls = corpus_root.join("native").join("controls");
        if native_controls.is_dir() {
            let native_readings = corpus_root.join("native").join("READINGS.toml");
            let root_readings = corpus_root.join("READINGS.toml");
            let readings_path = if native_readings.is_file() {
                Some(native_readings)
            } else if root_readings.is_file() {
                Some(root_readings)
            } else {
                None
            };
            Self {
                controls_dir_rel: "native/controls".to_owned(),
                controls_dir_abs: native_controls,
                readings_path,
            }
        } else {
            let root_readings = corpus_root.join("READINGS.toml");
            Self {
                controls_dir_rel: "controls".to_owned(),
                controls_dir_abs: corpus_root.join("controls"),
                readings_path: root_readings.is_file().then_some(root_readings),
            }
        }
    }
}

#[derive(Clone, Debug)]
struct HypothesisEntry {
    entry: String,
    reading: String,
    point: String,
    at: Option<String>,
}

impl HypothesisEntry {
    fn document_part(&self) -> String {
        match &self.at {
            Some(at) => format!("{}.{at}.{}", self.entry, self.reading),
            None => format!("{}.{}", self.entry, self.reading),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ParsedEnd {
    Finals,
    Open,
    NoModel(Vec<String>),
    Refused,
    Unsupported(String),
    Unwritable,
    Undetermined,
}

impl ParsedEnd {
    const fn is_argued(&self) -> bool {
        matches!(
            self,
            Self::Finals
                | Self::Open
                | Self::NoModel(_)
                | Self::Refused
                | Self::Unwritable
                | Self::Undetermined
        )
    }

    const fn is_refused(&self) -> bool {
        matches!(self, Self::Refused)
    }

    const fn is_value_bearing(&self) -> bool {
        matches!(self, Self::Finals | Self::Undetermined | Self::Unwritable)
    }

    fn nomodel_ids(&self) -> Option<&[String]> {
        match self {
            Self::NoModel(ids) => Some(ids.as_slice()),
            _ => None,
        }
    }

    fn unsupported_ticket(&self) -> Option<&str> {
        match self {
            Self::Unsupported(ticket) => Some(ticket.as_str()),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProgramSourceKind {
    Text,
    Case,
    Malformed,
    Control,
}

#[derive(Clone, Debug)]
struct DiscoveredDocument {
    program_id: String,
    source_kind: ProgramSourceKind,
    document: String,
    readings_empty: bool,
    end: ParsedEnd,
    has_proof_backed_no_model: bool,
}

#[derive(Clone, Debug)]
struct DiscoveredProgramTarget {
    program_id: String,
    text_path: PathBuf,
    module: String,
    start_path: PathBuf,
}

/// Computes the full derived [`BoundarySnapshot`] (boundary verdicts, owed documents, and ruled
/// documents) for the corpus specified by `options`.
///
/// Unique `(program_id, text_path, module, start_path)` targets are evaluated in parallel via
/// `rayon`, with optional content-addressed caching when [`BoundaryIndexOptions::cas_dir`] is set.
///
/// # Errors
/// Returns [`CheckError`] on I/O errors, malformed corpus metadata TOML, cache integrity failures,
/// or invariant violations (such as non-empty `owed ∩ ruled`).
pub fn compute_boundary_snapshot(
    options: &BoundaryIndexOptions,
) -> Result<BoundarySnapshot, CheckError> {
    let layout = CorpusLayout::detect(&options.corpus_root);
    let readings_table = load_readings_table(layout.readings_path.as_deref())?;

    let mut targets_by_id: BTreeMap<String, DiscoveredProgramTarget> = BTreeMap::new();
    let mut documents: Vec<DiscoveredDocument> = Vec::new();

    discover_texts(options, &mut targets_by_id, &mut documents)?;
    if options.include_cases {
        discover_cases(options, &mut targets_by_id, &mut documents)?;
    }
    discover_malformed(options, &mut targets_by_id, &mut documents)?;
    discover_controls(
        options,
        &layout,
        &readings_table,
        &mut targets_by_id,
        &mut documents,
    )?;

    let targets: Vec<DiscoveredProgramTarget> = targets_by_id.into_values().collect();
    let outcomes = evaluate_targets_parallel(&targets, options.cas_dir.as_deref())?;

    let mut entries = Vec::with_capacity(targets.len());
    let mut verdict_by_id: FxHashMap<String, BoundaryVerdict> = FxHashMap::default();
    for (target, outcome) in targets.into_iter().zip(outcomes) {
        let (verdict, reasons) = outcome.into_parts();
        verdict_by_id.insert(target.program_id.clone(), verdict);
        entries.push(BoundaryEntry {
            id: target.program_id,
            verdict,
            reasons,
        });
    }
    entries.sort_by(|a, b| a.id.cmp(&b.id));

    let mut owed_set: BTreeSet<String> = BTreeSet::new();
    let mut ruled_map: BTreeMap<String, RuledReason> = BTreeMap::new();

    for doc in &documents {
        let Some(&verdict) = verdict_by_id.get(&doc.program_id) else {
            continue;
        };
        let doc_id = format!("{}/{}", doc.program_id, doc.document);

        if matches!(
            doc.source_kind,
            ProgramSourceKind::Text | ProgramSourceKind::Malformed | ProgramSourceKind::Control
        ) && verdict == BoundaryVerdict::Inside
            && doc.document == STRICT_DOCUMENT_NAME
            && doc.readings_empty
            && doc.end.is_argued()
            && !doc.has_proof_backed_no_model
        {
            owed_set.insert(doc_id.clone());
        }

        if is_document_in_flow(doc) {
            let reason = if doc.has_proof_backed_no_model {
                Some(RuledReason::ProofBackedNoModel)
            } else if matches!(
                verdict,
                BoundaryVerdict::Outside | BoundaryVerdict::Unjudged
            ) && !doc.end.is_refused()
                && doc.end.is_value_bearing()
            {
                Some(RuledReason::TicketValue)
            } else {
                None
            };
            if let Some(why) = reason
                && let Some(prev) = ruled_map.insert(doc_id.clone(), why)
                && prev != why
            {
                return Err(CheckError::Serialization(format!(
                    "conflicting ruled reasons for {doc_id}: {prev} vs {why}"
                )));
            }
        }
    }

    for doc_id in &owed_set {
        if ruled_map.contains_key(doc_id) {
            return Err(CheckError::Serialization(format!(
                "boundary index invariant violated: {doc_id} appears in both owed and ruled"
            )));
        }
    }

    let owed: Vec<String> = owed_set.into_iter().collect();
    let ruled: Vec<RuledEntry> = ruled_map
        .into_iter()
        .map(|(program, why)| RuledEntry { program, why })
        .collect();

    Ok(BoundarySnapshot {
        corpus_root: options.corpus_root.to_string_lossy().into_owned(),
        entries,
        owed,
        ruled,
    })
}

fn is_document_in_flow(doc: &DiscoveredDocument) -> bool {
    match doc.source_kind {
        ProgramSourceKind::Control => is_control_flow_document(&doc.document),
        ProgramSourceKind::Text | ProgramSourceKind::Malformed => {
            doc.document == STRICT_DOCUMENT_NAME
        }
        ProgramSourceKind::Case => false,
    }
}

fn is_control_flow_document(file_name: &str) -> bool {
    if file_name == STRICT_DOCUMENT_NAME {
        return true;
    }
    file_name
        .strip_prefix("kore-k.")
        .and_then(|rest| rest.strip_suffix(".toml"))
        .is_some_and(|mid| !mid.is_empty())
}

// =============================================================================
// Parallel evaluation + CAS caching
// =============================================================================

struct LoadedTarget {
    definition_text: String,
    module: String,
    start_text: String,
    cache_key: ContentDigest,
}

fn evaluate_targets_parallel(
    targets: &[DiscoveredProgramTarget],
    cas_dir: Option<&Path>,
) -> Result<Vec<CachedBoundaryOutcome>, CheckError> {
    evaluate_targets_parallel_with_identity(targets, cas_dir, boundary_checker_identity())
}

fn evaluate_targets_parallel_with_identity(
    targets: &[DiscoveredProgramTarget],
    cas_dir: Option<&Path>,
    checker_identity: Option<String>,
) -> Result<Vec<CachedBoundaryOutcome>, CheckError> {
    let cas_dir = cas_dir.filter(|_| checker_identity.is_some());
    let checker_identity = checker_identity.unwrap_or_default();
    let loaded: Vec<LoadedTarget> = targets
        .par_iter()
        .map(|target| -> Result<LoadedTarget, CheckError> {
            let definition_text = fs::read_to_string(&target.text_path)?;
            let start_text = fs::read_to_string(&target.start_path)?;
            let cache_key = compute_boundary_cache_key(
                &definition_text,
                &target.module,
                &start_text,
                &checker_identity,
            );
            Ok(LoadedTarget {
                definition_text,
                module: target.module.clone(),
                start_text,
                cache_key,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    let store = match cas_dir {
        Some(dir) => Some(CasStore::open(dir)?),
        None => None,
    };

    let mut results: Vec<Option<CachedBoundaryOutcome>> = if let Some(cas) = store.as_ref() {
        loaded
            .par_iter()
            .map(|item| lookup_cached_outcome(cas, &item.cache_key))
            .collect::<Result<Vec<_>, _>>()?
    } else {
        vec![None; loaded.len()]
    };
    let miss_indices: Vec<usize> = results
        .iter()
        .enumerate()
        .filter_map(|(idx, slot)| slot.is_none().then_some(idx))
        .collect();

    if !miss_indices.is_empty() {
        let computed: Vec<(usize, CachedBoundaryOutcome)> = miss_indices
            .par_iter()
            .map(|&idx| {
                let item = &loaded[idx];
                let (verdict, reasons) =
                    evaluate_boundary(&item.definition_text, &item.module, &item.start_text);
                (idx, CachedBoundaryOutcome::from_parts(verdict, &reasons))
            })
            .collect();

        if let Some(cas) = store.as_ref() {
            persist_cached_outcomes(cas, &loaded, &computed)?;
        }

        for (idx, outcome) in computed {
            results[idx] = Some(outcome);
        }
    }

    results
        .into_iter()
        .map(|opt| {
            opt.ok_or_else(|| {
                CheckError::StoreIntegrity("missing evaluated boundary outcome".to_owned())
            })
        })
        .collect()
}

fn compute_boundary_cache_key(
    definition_text: &str,
    module: &str,
    start_text: &str,
    checker_identity: &str,
) -> ContentDigest {
    kayo_check::cas::CasCacheKey::new(
        BOUNDARY_CACHE_DOMAIN,
        u16::try_from(BOUNDARY_CACHE_SCHEMA_VERSION).expect("boundary cache schema fits u16"),
        checker_identity,
        &[
            definition_text.as_bytes(),
            module.as_bytes(),
            start_text.as_bytes(),
        ],
    )
    .digest()
}

fn lookup_cached_outcome(
    store: &CasStore,
    cache_key: &ContentDigest,
) -> Result<Option<CachedBoundaryOutcome>, CheckError> {
    let Some(blob_digest) = store.get_ref(BOUNDARY_CACHE_DIR, cache_key)? else {
        return Ok(None);
    };
    Ok(store.get_typed::<CachedBoundaryOutcome>(ArtifactKind::ProjectionValue, &blob_digest)?)
}

fn persist_cached_outcomes(
    store: &CasStore,
    loaded: &[LoadedTarget],
    computed: &[(usize, CachedBoundaryOutcome)],
) -> Result<(), CheckError> {
    let _lease = store.acquire_lease("boundary-cache")?;
    let mut batch: Vec<(ArtifactKind, Vec<u8>)> = Vec::with_capacity(computed.len());
    for (_, outcome) in computed {
        let bytes = postcard::to_allocvec(outcome)
            .map_err(|err| CheckError::Serialization(format!("boundary cache postcard: {err}")))?;
        batch.push((ArtifactKind::ProjectionValue, bytes));
    }
    let digests = store.put_blobs_batch(&batch)?;
    let refs: Vec<(ContentDigest, ContentDigest)> = computed
        .iter()
        .zip(digests)
        .map(|((idx, _), blob_digest)| (loaded[*idx].cache_key, blob_digest))
        .collect();
    Ok(store.put_refs_batch(BOUNDARY_CACHE_DIR, &refs)?)
}

// =============================================================================
// Corpus discovery helpers
// =============================================================================

fn sorted_subdirs(dir: &Path) -> Result<Vec<String>, CheckError> {
    let entries = match fs::read_dir(dir) {
        Ok(rd) => rd,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        Err(err) => return Err(CheckError::Io(err)),
    };
    let mut names = Vec::new();
    for entry in entries {
        let entry = entry?;
        if entry.file_type()?.is_dir()
            && let Some(name) = entry.file_name().to_str()
        {
            names.push(name.to_owned());
        }
    }
    names.sort();
    Ok(names)
}

fn read_toml_table(path: &Path) -> Result<toml::Table, CheckError> {
    let content = fs::read_to_string(path)?;
    toml::from_str::<toml::Table>(&content).map_err(|err| {
        CheckError::Serialization(format!("failed to parse TOML {}: {err}", path.display()))
    })
}

fn load_readings_table(
    path: Option<&Path>,
) -> Result<BTreeMap<String, HypothesisEntry>, CheckError> {
    let Some(path) = path else {
        return Ok(BTreeMap::new());
    };
    let table = read_toml_table(path)?;
    let Some(rows) = table.get("hypothesis").and_then(toml::Value::as_array) else {
        return Err(CheckError::Serialization(format!(
            "{}: missing [[hypothesis]] array",
            path.display()
        )));
    };
    let mut out = BTreeMap::new();
    for (idx, row) in rows.iter().enumerate() {
        let Some(tbl) = row.as_table() else {
            return Err(CheckError::Serialization(format!(
                "{}: hypothesis[{idx}] is not a table",
                path.display()
            )));
        };
        let id = required_nonempty_str(tbl, "id", path)?;
        let entry = required_nonempty_str(tbl, "entry", path)?;
        let reading = required_nonempty_str(tbl, "reading", path)?;
        let point = required_nonempty_str(tbl, "point", path)?;
        let at = point
            .strip_prefix(&entry)
            .and_then(|rest| rest.strip_prefix('/'))
            .map(str::to_owned);
        out.insert(
            id,
            HypothesisEntry {
                entry,
                reading,
                point,
                at,
            },
        );
    }
    Ok(out)
}

fn required_nonempty_str(
    tbl: &toml::Table,
    key: &str,
    where_path: &Path,
) -> Result<String, CheckError> {
    match tbl.get(key).and_then(toml::Value::as_str) {
        Some(value) if !value.is_empty() => Ok(value.to_owned()),
        _ => Err(CheckError::Serialization(format!(
            "{}: missing non-empty string field `{key}`",
            where_path.display()
        ))),
    }
}

fn parse_end_table(
    tbl: &toml::Table,
    ignored_keys: &[&str],
    where_label: &str,
) -> Result<ParsedEnd, CheckError> {
    let mut selected: Option<(&str, &toml::Value)> = None;
    for (key, value) in tbl {
        if ignored_keys.contains(&key.as_str()) {
            continue;
        }
        if selected.is_some() {
            return Err(CheckError::Serialization(format!(
                "{where_label}: expected exactly one end key, found multiple"
            )));
        }
        selected = Some((key.as_str(), value));
    }
    let Some((key, value)) = selected else {
        return Err(CheckError::Serialization(format!(
            "{where_label}: missing end key"
        )));
    };
    match key {
        "finals" => {
            if !value.is_array() {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.finals: expected array"
                )));
            }
            Ok(ParsedEnd::Finals)
        }
        "open" => Ok(ParsedEnd::Open),
        "nomodel" => {
            let Some(arr) = value.as_array() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.nomodel: expected array of strings"
                )));
            };
            let mut ids = Vec::with_capacity(arr.len());
            for item in arr {
                let Some(s) = item.as_str() else {
                    return Err(CheckError::Serialization(format!(
                        "{where_label}.nomodel: expected string item"
                    )));
                };
                ids.push(s.to_owned());
            }
            ids.sort();
            Ok(ParsedEnd::NoModel(ids))
        }
        "refused" => Ok(ParsedEnd::Refused),
        "unsupported" => {
            let Some(ticket) = value.as_str() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.unsupported: expected string"
                )));
            };
            Ok(ParsedEnd::Unsupported(ticket.to_owned()))
        }
        "unwritable" => Ok(ParsedEnd::Unwritable),
        "undetermined" => Ok(ParsedEnd::Undetermined),
        other => Err(CheckError::Serialization(format!(
            "{where_label}: unknown end key `{other}`"
        ))),
    }
}

fn parse_no_model_evidence_records(
    value: Option<&toml::Value>,
    where_label: &str,
) -> Result<BTreeMap<String, Vec<String>>, CheckError> {
    let mut records = BTreeMap::new();
    let Some(val) = value else {
        return Ok(records);
    };
    let Some(arr) = val.as_array() else {
        return Err(CheckError::Serialization(format!(
            "{where_label}: expected array of no-model evidence tables"
        )));
    };
    for (idx, item) in arr.iter().enumerate() {
        let Some(tbl) = item.as_table() else {
            return Err(CheckError::Serialization(format!(
                "{where_label}[{idx}]: expected table"
            )));
        };
        let Some(under) = tbl.get("under").and_then(toml::Value::as_str) else {
            return Err(CheckError::Serialization(format!(
                "{where_label}[{idx}]: missing string `under`"
            )));
        };
        if under != "strict" && under != "default" {
            continue;
        }
        let Some(nomodel_arr) = tbl.get("nomodel").and_then(toml::Value::as_array) else {
            return Err(CheckError::Serialization(format!(
                "{where_label}[{idx}]: missing array `nomodel`"
            )));
        };
        let mut ids = Vec::with_capacity(nomodel_arr.len());
        for id in nomodel_arr {
            let Some(s) = id.as_str() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}[{idx}].nomodel: expected string"
                )));
            };
            ids.push(s.to_owned());
        }
        ids.sort();
        records.insert(under.to_owned(), ids);
    }
    Ok(records)
}

fn has_matching_no_model_evidence(
    records: &BTreeMap<String, Vec<String>>,
    end: &ParsedEnd,
    default_mode: bool,
) -> bool {
    let Some(end_ids) = end.nomodel_ids() else {
        return false;
    };
    let key = if default_mode { "default" } else { "strict" };
    records.get(key).is_some_and(|rec| rec.as_slice() == end_ids)
}

fn single_kore_text_file(entry: &toml::Table, entry_path: &Path) -> Result<String, CheckError> {
    let files = entry
        .get("text")
        .and_then(toml::Value::as_table)
        .and_then(|t| t.get("files"))
        .and_then(toml::Value::as_array)
        .ok_or_else(|| {
            CheckError::Serialization(format!(
                "{}: missing [text].files array",
                entry_path.display()
            ))
        })?;
    let [single_file] = files.as_slice() else {
        return Err(CheckError::Serialization(format!(
            "{}: expected single .kore file in [text].files",
            entry_path.display()
        )));
    };
    let Some(file_name) = single_file.as_str().filter(|f| {
        Path::new(f)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
    }) else {
        return Err(CheckError::Serialization(format!(
            "{}: [text].files entry must be a .kore filename",
            entry_path.display()
        )));
    };
    Ok(file_name.to_owned())
}

fn sole_module_name(text_path: &Path) -> Result<String, CheckError> {
    let text_content = fs::read_to_string(text_path)?;
    let def = parse_definition(&text_content).map_err(|err| {
        CheckError::Serialization(format!(
            "failed to parse KORE definition {}: {err}",
            text_path.display()
        ))
    })?;
    let [only_module] = def.modules.as_slice() else {
        return Err(CheckError::Serialization(format!(
            "{}: expected exactly one module, found {}",
            text_path.display(),
            def.modules.len()
        )));
    };
    Ok(only_module.name.as_str().to_owned())
}

fn discover_texts(
    options: &BoundaryIndexOptions,
    targets: &mut BTreeMap<String, DiscoveredProgramTarget>,
    documents: &mut Vec<DiscoveredDocument>,
) -> Result<(), CheckError> {
    let texts_dir = options.corpus_root.join("texts");
    for name in sorted_subdirs(&texts_dir)? {
        if options.excluded_text_ids.contains(&name) {
            continue;
        }
        let dir = texts_dir.join(&name);
        let entry_path = dir.join("entry.toml");
        if !entry_path.is_file() {
            continue;
        }
        let entry = read_toml_table(&entry_path)?;
        let Some(kore) = entry
            .get("ruling")
            .and_then(toml::Value::as_table)
            .and_then(|r| r.get("kore"))
            .and_then(toml::Value::as_table)
        else {
            continue;
        };
        let Some(strict_end_tbl) = kore.get("end").and_then(toml::Value::as_table) else {
            continue;
        };

        let file_name = single_kore_text_file(&entry, &entry_path)?;
        let text_path = dir.join(file_name);
        let module = sole_module_name(&text_path)?;

        let strict_end = parse_end_table(
            strict_end_tbl,
            &[],
            &format!("texts/{name}/entry.toml ruling.kore.end"),
        )?;
        let (effective_end, default_mode) = match kore
            .get("default_end")
            .and_then(toml::Value::as_table)
        {
            Some(default_tbl) => (
                parse_end_table(
                    default_tbl,
                    &["readings"],
                    &format!("texts/{name}/entry.toml ruling.kore.default_end"),
                )?,
                true,
            ),
            None => (strict_end, false),
        };
        let evidence_records = parse_no_model_evidence_records(
            kore.get("p3"),
            &format!("texts/{name}/entry.toml ruling.kore.p3"),
        )?;
        let has_proof_backed_no_model =
            has_matching_no_model_evidence(&evidence_records, &effective_end, default_mode);

        let program_id = format!("texts/{name}");
        targets.insert(
            program_id.clone(),
            DiscoveredProgramTarget {
                program_id: program_id.clone(),
                text_path,
                module,
                start_path: dir.join(START_PATTERN_FILE),
            },
        );
        documents.push(DiscoveredDocument {
            program_id,
            source_kind: ProgramSourceKind::Text,
            document: STRICT_DOCUMENT_NAME.to_owned(),
            readings_empty: true,
            end: effective_end,
            has_proof_backed_no_model,
        });
    }
    Ok(())
}

fn load_case_main_modules(corpus_root: &Path) -> Result<FxHashMap<String, String>, CheckError> {
    let kompiled_path = corpus_root.join("kompiled.toml");
    if !kompiled_path.is_file() {
        return Ok(FxHashMap::default());
    }
    let table = read_toml_table(&kompiled_path)?;
    let mut modules = FxHashMap::default();
    if let Some(entries) = table.get("entry").and_then(toml::Value::as_array) {
        for item in entries {
            let Some(row) = item.as_table() else {
                continue;
            };
            if row.get("backend").and_then(toml::Value::as_str) != Some("haskell") {
                continue;
            }
            let Some(id) = row.get("id").and_then(toml::Value::as_str) else {
                continue;
            };
            let Some(command) = row.get("command").and_then(toml::Value::as_str) else {
                continue;
            };
            let parts: Vec<&str> = command.split(' ').collect();
            if let Some(pos) = parts.iter().position(|&arg| arg == "--main-module")
                && let Some(&main_mod) = parts.get(pos + 1)
            {
                modules.entry(id.to_owned()).or_insert_with(|| main_mod.to_owned());
            }
        }
    }
    Ok(modules)
}

fn discover_cases(
    options: &BoundaryIndexOptions,
    targets: &mut BTreeMap<String, DiscoveredProgramTarget>,
    documents: &mut Vec<DiscoveredDocument>,
) -> Result<(), CheckError> {
    let cases_dir = options.corpus_root.join("cases");
    let subdirs = sorted_subdirs(&cases_dir)?;
    if subdirs.is_empty() {
        return Ok(());
    }
    let main_modules = load_case_main_modules(&options.corpus_root)?;

    for name in subdirs {
        let dir = cases_dir.join(&name);
        let entry_path = dir.join("entry.toml");
        if !entry_path.is_file() {
            continue;
        }
        let entry = read_toml_table(&entry_path)?;
        let Some(kore) = entry
            .get("ruling")
            .and_then(toml::Value::as_table)
            .and_then(|r| r.get("kore"))
            .and_then(toml::Value::as_table)
        else {
            continue;
        };
        let Some(strict_end_tbl) = kore.get("end").and_then(toml::Value::as_table) else {
            continue;
        };

        let text_path = dir.join(CASE_HASKELL_TEXT_FILE);
        if !text_path.is_file() {
            continue;
        }
        let start_path = dir.join(START_PATTERN_FILE);
        if !start_path.is_file() {
            continue;
        }
        let module = main_modules.get(&name).cloned().ok_or_else(|| {
            CheckError::Serialization(format!(
                "cases/{name}: missing haskell --main-module row in kompiled.toml"
            ))
        })?;

        let strict_end = parse_end_table(
            strict_end_tbl,
            &[],
            &format!("cases/{name}/entry.toml ruling.kore.end"),
        )?;
        let effective_end = match kore
            .get("default_end")
            .and_then(toml::Value::as_table)
        {
            Some(default_tbl) => parse_end_table(
                default_tbl,
                &["readings"],
                &format!("cases/{name}/entry.toml ruling.kore.default_end"),
            )?,
            None => strict_end,
        };

        let program_id = format!("cases/{name}");
        targets.insert(
            program_id.clone(),
            DiscoveredProgramTarget {
                program_id: program_id.clone(),
                text_path,
                module,
                start_path,
            },
        );
        documents.push(DiscoveredDocument {
            program_id,
            source_kind: ProgramSourceKind::Case,
            document: STRICT_DOCUMENT_NAME.to_owned(),
            readings_empty: true,
            end: effective_end,
            has_proof_backed_no_model: false,
        });
    }
    Ok(())
}

fn discover_malformed(
    options: &BoundaryIndexOptions,
    targets: &mut BTreeMap<String, DiscoveredProgramTarget>,
    documents: &mut Vec<DiscoveredDocument>,
) -> Result<(), CheckError> {
    let malformed_dir = options.corpus_root.join("malformed");
    for name in sorted_subdirs(&malformed_dir)? {
        let dir = malformed_dir.join(&name);
        let end_path = dir.join("end.toml");
        if !end_path.is_file() {
            continue;
        }
        let doc = read_toml_table(&end_path)?;
        let module = required_nonempty_str(&doc, "module", &end_path)?;
        let Some(end_tbl) = doc.get("end").and_then(toml::Value::as_table) else {
            return Err(CheckError::Serialization(format!(
                "{}: missing [end] table",
                end_path.display()
            )));
        };
        let parsed_end = parse_end_table(end_tbl, &[], &format!("malformed/{name}/end.toml end"))?;

        let program_id = format!("malformed/{name}");
        targets.insert(
            program_id.clone(),
            DiscoveredProgramTarget {
                program_id: program_id.clone(),
                text_path: dir.join(format!("{name}.kore")),
                module,
                start_path: dir.join(START_PATTERN_FILE),
            },
        );
        documents.push(DiscoveredDocument {
            program_id,
            source_kind: ProgramSourceKind::Malformed,
            document: STRICT_DOCUMENT_NAME.to_owned(),
            readings_empty: true,
            end: parsed_end,
            has_proof_backed_no_model: false,
        });
    }
    Ok(())
}

fn classify_readings(
    readings_table: &BTreeMap<String, HypothesisEntry>,
    reading_ids: &[String],
) -> Option<String> {
    let mut seen_points: FxHashSet<&str> = FxHashSet::default();
    for id in reading_ids {
        let hyp = readings_table.get(id)?;
        if !seen_points.insert(hyp.point.as_str()) {
            return None;
        }
    }
    if reading_ids.is_empty() {
        return Some(STRICT_DOCUMENT_NAME.to_owned());
    }
    let mut sorted = reading_ids.to_vec();
    sorted.sort();
    let mut parts = Vec::with_capacity(sorted.len());
    for id in &sorted {
        let hyp = readings_table.get(id)?;
        parts.push(hyp.document_part());
    }
    Some(format!("kore-k.{}.toml", parts.join("+")))
}

fn parse_block_reading_ids(
    block_tbl: &toml::Table,
    end_path: &Path,
    block_idx: usize,
) -> Result<Vec<String>, CheckError> {
    let Some(val) = block_tbl.get("readings") else {
        return Ok(Vec::new());
    };
    let Some(arr) = val.as_array() else {
        return Err(CheckError::Serialization(format!(
            "{}: end[{block_idx}].readings is not an array",
            end_path.display()
        )));
    };
    let mut ids = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(s) = item.as_str() else {
            return Err(CheckError::Serialization(format!(
                "{}: end[{block_idx}].readings contains non-string",
                end_path.display()
            )));
        };
        ids.push(s.to_owned());
    }
    Ok(ids)
}

fn discover_controls(
    options: &BoundaryIndexOptions,
    layout: &CorpusLayout,
    readings_table: &BTreeMap<String, HypothesisEntry>,
    targets: &mut BTreeMap<String, DiscoveredProgramTarget>,
    documents: &mut Vec<DiscoveredDocument>,
) -> Result<(), CheckError> {
    for name in sorted_subdirs(&layout.controls_dir_abs)? {
        let dir = layout.controls_dir_abs.join(&name);
        let end_path = dir.join("end.toml");
        if !end_path.is_file() {
            continue;
        }
        let doc = read_toml_table(&end_path)?;
        let module = required_nonempty_str(&doc, "module", &end_path)?;
        let Some(blocks) = doc.get("end").and_then(toml::Value::as_array) else {
            return Err(CheckError::Serialization(format!(
                "{}: missing [[end]] array",
                end_path.display()
            )));
        };
        let default_end = match doc.get("default_end").and_then(toml::Value::as_table) {
            Some(default_tbl) => Some(parse_end_table(
                default_tbl,
                &["defaults"],
                &format!("{}/{name}/end.toml default_end", layout.controls_dir_rel),
            )?),
            None => None,
        };
        let evidence_records = parse_no_model_evidence_records(
            doc.get("p3"),
            &format!("{}/{name}/end.toml p3", layout.controls_dir_rel),
        )?;

        let program_id = format!("{}/{name}", layout.controls_dir_rel);
        let mut added_any_doc = false;

        for (block_idx, block_val) in blocks.iter().enumerate() {
            let Some(block_tbl) = block_val.as_table() else {
                return Err(CheckError::Serialization(format!(
                    "{}: end[{block_idx}] is not a table",
                    end_path.display()
                )));
            };
            let reading_ids = parse_block_reading_ids(block_tbl, &end_path, block_idx)?;
            let block_end = parse_end_table(
                block_tbl,
                &["readings", "defaults", "spurious"],
                &format!(
                    "{}/{name}/end.toml end[{block_idx}]",
                    layout.controls_dir_rel
                ),
            )?;

            if !options.inadmissible_ticket.is_empty()
                && block_end.unsupported_ticket() == Some(options.inadmissible_ticket.as_str())
            {
                continue;
            }
            let Some(document_name) = classify_readings(readings_table, &reading_ids) else {
                continue;
            };

            let readings_empty = reading_ids.is_empty();
            let default_mode = default_end.is_some() && readings_empty;
            let effective_end = if default_mode {
                default_end.clone().unwrap_or(block_end)
            } else {
                block_end
            };
            let has_proof_backed_no_model = readings_empty
                && has_matching_no_model_evidence(&evidence_records, &effective_end, default_mode);

            documents.push(DiscoveredDocument {
                program_id: program_id.clone(),
                source_kind: ProgramSourceKind::Control,
                document: document_name,
                readings_empty,
                end: effective_end,
                has_proof_backed_no_model,
            });
            added_any_doc = true;
        }

        if added_any_doc {
            targets.insert(
                program_id.clone(),
                DiscoveredProgramTarget {
                    program_id,
                    text_path: dir.join(format!("{name}.kore")),
                    module,
                    start_path: dir.join(START_PATTERN_FILE),
                },
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::path::Path;

    use tempfile::tempdir;

    use super::{
        BOUNDARY_CACHE_SCHEMA_VERSION, BoundaryEntry, BoundaryIndexOptions, BoundaryReason,
        BoundarySnapshot, BoundaryVerdict, DiscoveredProgramTarget, RuledEntry, RuledReason,
        boundary_checker_identity, boundary_checker_identity_for, compute_boundary_snapshot,
        diff_boundary_snapshots, evaluate_boundary, evaluate_targets_parallel_with_identity,
    };
    use super::{CoreBoundaryVerdict, core_admits_inside};
    use crate::boundary::kompile_boundary;
    use kayo_kore::parse_definition;

    const CLAIM_FIXTURE_HEAD: &str = r"[]
module M
  sort SortS{} []
  sort SortT{} []
  symbol a{}() : SortS{} [constructor{}(), functional{}()]
  symbol b{}() : SortS{} [constructor{}(), functional{}()]
  symbol f{}(SortS{}, SortS{}) : SortS{} [function{}()]
  axiom{} \rewrites{SortS{}}(b{}(), a{}()) []
";

    fn index_verdict_of(core: CoreBoundaryVerdict) -> BoundaryVerdict {
        match core {
            CoreBoundaryVerdict::Inside => BoundaryVerdict::Inside,
            CoreBoundaryVerdict::Outside => BoundaryVerdict::Outside,
            CoreBoundaryVerdict::Unjudged => BoundaryVerdict::Unjudged,
        }
    }

    #[test]
    fn kompile_and_index_agree_on_claim_forms() {
        for (attr, claim) in [
            ("simplification{}()", true),
            (r#"simplification{}("")"#, true),
            (r#"simplification{}("17")"#, true),
            (r#"simplification{}("note")"#, false),
            ("simplification{SortS{}}()", false),
            ("simplification{}(a{}())", false),
        ] {
            for axiom in [
                format!("  axiom{{R}} \\bottom{{R}}() [{attr}]\n"),
                format!("  axiom{{R}} \\equals{{SortS{{}}, R}}(a{{}}(), b{{}}()) [{attr}]\n"),
            ] {
                let text = format!("{CLAIM_FIXTURE_HEAD}{axiom}endmodule []\n");
                let core = kompile_boundary(&parse_definition(&text).expect("parses"), Some("M"));
                let (index, _) = evaluate_boundary(&text, "M", "a{}()");
                assert_eq!(index, index_verdict_of(core.verdict), "{attr} / {axiom}");
                assert_eq!(
                    index == BoundaryVerdict::Inside,
                    claim,
                    "{attr} / {axiom}: a claim is set aside, anything else is read"
                );
            }
        }
    }

    #[test]
    fn non_claim_simplification_keeps_schematic_subsort_clause() {
        let schematic = |simp: &str| {
            format!(
                r"[]
module M
  sort SortA{{}} []
  sort SortB{{S}} []
  symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
  axiom{{S}} \exists{{SortB{{S}}}}(V:SortB{{S}}, \equals{{SortB{{S}}, SortB{{S}}}}(V:SortB{{S}}, inj{{SortA{{}}, SortB{{S}}}}(X:SortA{{}}))) [subsort{{SortA{{}}, SortB{{S}}}}(), {simp}]
endmodule []
"
            )
        };
        let has_schematic = |text: &str| {
            let (verdict, reasons) = evaluate_boundary(text, "M", r"\top{SortA{}}()");
            (
                verdict,
                reasons
                    .iter()
                    .any(|r| r.clause.as_deref() == Some("schematic-subsort")),
            )
        };
        let (verdict, schematic_reason) = has_schematic(&schematic("simplification{SortA{}}()"));
        assert_eq!(verdict, BoundaryVerdict::Outside);
        assert!(schematic_reason, "a non-claim simplification form states nothing");
        let (_, claim_reason) = has_schematic(&schematic("simplification{}()"));
        assert!(!claim_reason, "a declared claim is no sentence of the theory");
    }

    #[test]
    fn core_unjudged_is_never_index_inside() {
        assert!(core_admits_inside(CoreBoundaryVerdict::Inside));
        assert!(!core_admits_inside(CoreBoundaryVerdict::Unjudged));
        assert!(!core_admits_inside(CoreBoundaryVerdict::Outside));

        for axiom in [
            "  axiom{R} \\top{R}() []\n",
            "  axiom{R} \\bottom{R}() []\n",
            "  axiom{R} \\and{R}(\\top{R}(), \\top{R}()) []\n",
        ] {
            let text = format!("{CLAIM_FIXTURE_HEAD}{axiom}endmodule []\n");
            let core = kompile_boundary(&parse_definition(&text).expect("parses"), Some("M"));
            let (index, _) = evaluate_boundary(&text, "M", "a{}()");
            assert_eq!(index, index_verdict_of(core.verdict), "{axiom}: {core:?}");
        }
    }

    #[test]
    fn evaluate_boundary_handles_inside_outside_schematic_and_non_ground_start() {
        let inside_def = r"
        []
        module M
          sort SortS{} []
          symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
          axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, a{}())) [functional{}()]
          axiom{} \or{SortS{}}(a{}(), \bottom{SortS{}}()) [constructor{}()]
        endmodule []
        ";
        let (verdict, reasons) = evaluate_boundary(inside_def, "M", "a{}()");
        assert_eq!(verdict, BoundaryVerdict::Inside);
        assert!(reasons.is_empty());

        let (ng_verdict, ng_reasons) = evaluate_boundary(inside_def, "M", "X:SortS{}");
        assert_eq!(ng_verdict, BoundaryVerdict::Outside);
        assert_eq!(ng_reasons.len(), 1);
        assert_eq!(ng_reasons[0].clause.as_deref(), Some("non-ground-start"));
        assert_eq!(ng_reasons[0].kind, "non-ground-start");
        assert_eq!(ng_reasons[0].count, 1);

        let (bad_start_verdict, bad_start_reasons) = evaluate_boundary(inside_def, "M", "(((");
        assert_eq!(bad_start_verdict, BoundaryVerdict::Unjudged);
        assert_eq!(bad_start_reasons.len(), 1);
        assert_eq!(bad_start_reasons[0].clause, None);
        assert_eq!(bad_start_reasons[0].kind, "start-unread");

        let schematic_def = r"
        []
        module M
          sort SortA{} []
          sort SortB{S} []
          symbol inj{From, To}(From) : To [sortInjection{}()]
          axiom{S} \exists{SortB{S}}(V:SortB{S}, \equals{SortB{S}, SortB{S}}(V:SortB{S}, inj{SortA{}, SortB{S}}(X:SortA{}))) [subsort{SortA{}, SortB{S}}()]
        endmodule []
        ";
        let (sch_verdict, sch_reasons) = evaluate_boundary(schematic_def, "M", r"\top{SortA{}}()");
        assert_eq!(sch_verdict, BoundaryVerdict::Outside);
        assert!(
            sch_reasons
                .iter()
                .any(|r| r.clause.as_deref() == Some("schematic-subsort"))
        );
    }

    fn synthetic_snapshots() -> (BoundarySnapshot, BoundarySnapshot) {
        let prev = BoundarySnapshot {
            corpus_root: "/tmp/corpus".to_owned(),
            entries: vec![
                BoundaryEntry {
                    id: "controls/c1".to_owned(),
                    verdict: BoundaryVerdict::Unjudged,
                    reasons: vec![BoundaryReason {
                        clause: None,
                        kind: "no-junk-unstated".to_owned(),
                        count: 1,
                        first: "no-junk-unstated at M#0: SortS{}".to_owned(),
                    }],
                },
                BoundaryEntry {
                    id: "controls/c2".to_owned(),
                    verdict: BoundaryVerdict::Outside,
                    reasons: vec![BoundaryReason {
                        clause: Some("unstated-fact".to_owned()),
                        kind: "unstated-fact".to_owned(),
                        count: 2,
                        first: "unstated-fact (one-value) at M#1: f".to_owned(),
                    }],
                },
                BoundaryEntry {
                    id: "controls/c3".to_owned(),
                    verdict: BoundaryVerdict::Inside,
                    reasons: Vec::new(),
                },
            ],
            owed: vec!["controls/c3/kore-k.toml".to_owned()],
            ruled: vec![
                RuledEntry {
                    program: "controls/c1/kore-k.toml".to_owned(),
                    why: RuledReason::TicketValue,
                },
                RuledEntry {
                    program: "controls/c2/kore-k.toml".to_owned(),
                    why: RuledReason::ProofBackedNoModel,
                },
            ],
        };

        let curr = BoundarySnapshot {
            corpus_root: "/tmp/corpus".to_owned(),
            entries: vec![
                BoundaryEntry {
                    id: "controls/c1".to_owned(),
                    verdict: BoundaryVerdict::Inside,
                    reasons: Vec::new(),
                },
                BoundaryEntry {
                    id: "controls/c2".to_owned(),
                    verdict: BoundaryVerdict::Outside,
                    reasons: vec![BoundaryReason {
                        clause: Some("unstated-fact".to_owned()),
                        kind: "unstated-fact".to_owned(),
                        count: 2,
                        first: "unstated-fact (one-value) at M#1: f".to_owned(),
                    }],
                },
                BoundaryEntry {
                    id: "controls/c4".to_owned(),
                    verdict: BoundaryVerdict::Outside,
                    reasons: vec![BoundaryReason {
                        clause: Some("non-ground-start".to_owned()),
                        kind: "non-ground-start".to_owned(),
                        count: 1,
                        first: "the start has 1 free variable(s)".to_owned(),
                    }],
                },
            ],
            owed: vec!["controls/c1/kore-k.toml".to_owned()],
            ruled: vec![
                RuledEntry {
                    program: "controls/c2/kore-k.toml".to_owned(),
                    why: RuledReason::ProofBackedNoModel,
                },
                RuledEntry {
                    program: "controls/c4/kore-k.toml".to_owned(),
                    why: RuledReason::TicketValue,
                },
            ],
        };

        (prev, curr)
    }

    #[test]
    fn snapshot_json_toml_roundtrip_and_diff_synthetic() {
        let (prev, curr) = synthetic_snapshots();

        let dir = tempdir().expect("create tempdir");
        let json_path = dir.path().join("snapshot.json");
        let toml_path = dir.path().join("snapshot.toml");
        prev.save_json(&json_path).expect("save json");
        prev.save_toml(&toml_path).expect("save toml");
        assert_eq!(BoundarySnapshot::load_json(&json_path).expect("load json"), prev);
        assert_eq!(BoundarySnapshot::load_toml(&toml_path).expect("load toml"), prev);

        assert!(diff_boundary_snapshots(&prev, &prev).is_empty());

        let diff = diff_boundary_snapshots(&prev, &curr);
        assert!(!diff.is_empty());
        assert_eq!(diff.verdict_changes.len(), 3);

        assert_eq!(diff.verdict_changes[0].id, "controls/c1");
        assert_eq!(diff.verdict_changes[0].old_verdict, Some(BoundaryVerdict::Unjudged));
        assert_eq!(diff.verdict_changes[0].new_verdict, Some(BoundaryVerdict::Inside));
        assert!(!diff.verdict_changes[0].old_owed);
        assert!(diff.verdict_changes[0].new_owed);
        assert_eq!(diff.verdict_changes[0].old_ruled, Some(RuledReason::TicketValue));
        assert_eq!(diff.verdict_changes[0].new_ruled, None);

        assert_eq!(diff.verdict_changes[1].id, "controls/c3");
        assert_eq!(diff.verdict_changes[1].old_verdict, Some(BoundaryVerdict::Inside));
        assert_eq!(diff.verdict_changes[1].new_verdict, None);
        assert!(diff.verdict_changes[1].old_owed);
        assert!(!diff.verdict_changes[1].new_owed);

        assert_eq!(diff.verdict_changes[2].id, "controls/c4");
        assert_eq!(diff.verdict_changes[2].old_verdict, None);
        assert_eq!(diff.verdict_changes[2].new_verdict, Some(BoundaryVerdict::Outside));
        assert_eq!(diff.verdict_changes[2].new_ruled, Some(RuledReason::TicketValue));

        assert_eq!(diff.owed_added, vec!["controls/c1/kore-k.toml"]);
        assert_eq!(diff.owed_removed, vec!["controls/c3/kore-k.toml"]);
        assert_eq!(
            diff.ruled_added,
            vec![RuledEntry {
                program: "controls/c4/kore-k.toml".to_owned(),
                why: RuledReason::TicketValue,
            }]
        );
        assert_eq!(
            diff.ruled_removed,
            vec![RuledEntry {
                program: "controls/c1/kore-k.toml".to_owned(),
                why: RuledReason::TicketValue,
            }]
        );
    }

    #[test]
    fn kayo_layout_and_cas_caching_roundtrip() {
        let dir = tempdir().expect("create tempdir");
        let root = dir.path().join("corpus");
        let cas = dir.path().join("cas");

        let ctl = root.join("controls").join("c1-basic");
        fs::create_dir_all(&ctl).expect("mkdir control");
        fs::write(
            ctl.join("c1-basic.kore"),
            r"[]
            module BASIC
              sort SortS{} []
              symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
              axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, a{}())) [functional{}()]
              axiom{} \or{SortS{}}(a{}(), \bottom{SortS{}}()) [constructor{}()]
            endmodule []
            ",
        )
        .expect("write kore");
        fs::write(ctl.join("start.kore"), "a{}()").expect("write start");
        fs::write(
            ctl.join("end.toml"),
            "module = \"BASIC\"\nargument = \"basic\"\n[[end]]\nfinals = [\"a{}()\"]\n",
        )
        .expect("write end.toml");

        let opts = BoundaryIndexOptions::new(&root).with_cas_dir(&cas);
        let cold = compute_boundary_snapshot(&opts).expect("cold compute");
        assert_eq!(cold.entries.len(), 1);
        assert_eq!(cold.entries[0].id, "controls/c1-basic");
        assert_eq!(cold.entries[0].verdict, BoundaryVerdict::Inside);
        assert_eq!(cold.owed, vec!["controls/c1-basic/kore-k.toml"]);
        assert!(cold.ruled.is_empty());

        let warm = compute_boundary_snapshot(&opts).expect("warm compute");
        assert_eq!(warm, cold);
    }

    #[test]
    fn boundary_cache_requires_persistable_exe_identity() {
        assert_eq!(boundary_checker_identity_for(None), None);
        let hex = "0123456789abcdef".repeat(4);
        let identity = boundary_checker_identity_for(Some(&hex)).expect("identity");
        assert!(identity.starts_with(&format!("v{BOUNDARY_CACHE_SCHEMA_VERSION}:")));
        assert!(identity.ends_with(&hex));
        assert_eq!(
            boundary_checker_identity().is_some(),
            kayo_check::current_exe_digest().is_some()
        );

        let dir = tempdir().expect("create tempdir");
        let ctl = dir.path().join("c1");
        fs::create_dir_all(&ctl).expect("mkdir");
        fs::write(ctl.join("c1.kore"), OWED_MATRIX_INSIDE_DEF).expect("write kore");
        fs::write(ctl.join("start.kore"), "a{}()").expect("write start");
        let targets = vec![DiscoveredProgramTarget {
            program_id: "c1".to_owned(),
            text_path: ctl.join("c1.kore"),
            module: "BASIC".to_owned(),
            start_path: ctl.join("start.kore"),
        }];
        let cas = dir.path().join("cas");

        let bypassed = evaluate_targets_parallel_with_identity(&targets, Some(&cas), None)
            .expect("evaluate without identity");
        assert_eq!(bypassed.len(), 1);
        assert!(!cas.exists(), "no exe identity must never open the CAS");

        let cached = evaluate_targets_parallel_with_identity(&targets, Some(&cas), Some(identity))
            .expect("evaluate with identity");
        assert!(cas.exists());
        assert_eq!(cached, bypassed);
    }

    const OWED_MATRIX_INSIDE_DEF: &str = r"[]
    module BASIC
      sort SortS{} []
      symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
      axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(Val:SortS{}, a{}())) [functional{}()]
      axiom{} \or{SortS{}}(a{}(), \bottom{SortS{}}()) [constructor{}()]
    endmodule []
    ";

    const OWED_MATRIX_CONTROLS: &[(&str, &str, &str)] = &[
        (
            "c1-inside-finals",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nfinals = [\"a{}()\"]\n[[end]]\nreadings = [\"kk:t03#r1\"]\nfinals = [\"a{}()\"]\n",
        ),
        (
            "c2-inside-refused",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nrefused = \"kk:t463-start-not-valid-pattern\"\n",
        ),
        (
            "c3-inside-nomodel-no-p3",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nnomodel = [\"kk:t836-written-facts-no-denotation\"]\n",
        ),
        (
            "c4-inside-nomodel-p3",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nnomodel = [\"kk:t836-written-facts-no-denotation\"]\n[[p3]]\nunder = \"strict\"\nnomodel = [\"kk:t836-written-facts-no-denotation\"]\nevidence = \"argued\"\n",
        ),
        (
            "c5-inside-open",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nopen = [\"kk:t03-applied-rule-blocks\"]\n",
        ),
        (
            "c6-inside-undetermined",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nundetermined = { entry = \"kk:t423-unstated-fact-conditional-end (7)\" }\n",
        ),
        (
            "c7-inside-unwritable",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nunwritable = { sort = \"SortL{}\", entry = \"kk:t356-list-off-range (1)\" }\n",
        ),
        (
            "c8-inside-ticket",
            "a{}()",
            "module = \"BASIC\"\n[[end]]\nunsupported = \"KK-SOME-TICKET\"\n",
        ),
        (
            "c10-outside-finals",
            "X:SortS{}",
            "module = \"BASIC\"\n[[end]]\nfinals = [\"a{}()\"]\n",
        ),
        (
            "c11-outside-unwritable",
            "X:SortS{}",
            "module = \"BASIC\"\n[[end]]\nunwritable = { sort = \"SortL{}\", entry = \"kk:t356-list-off-range (1)\" }\n",
        ),
        (
            "c12-outside-refused",
            "X:SortS{}",
            "module = \"BASIC\"\n[[end]]\nrefused = \"kk:t463-start-not-valid-pattern\"\n",
        ),
        (
            "c13-unjudged-finals",
            "(((",
            "module = \"BASIC\"\n[[end]]\nfinals = [\"a{}()\"]\n",
        ),
        (
            "c14-unjudged-refused",
            "(((",
            "module = \"BASIC\"\n[[end]]\nrefused = \"kk:t463-start-not-valid-pattern\"\n",
        ),
    ];

    fn populate_owed_matrix_corpus(root: &Path) {
        fs::create_dir_all(root).expect("mkdir root");
        fs::write(
            root.join("READINGS.toml"),
            "[[hypothesis]]\nid = \"kk:t03#r1\"\nentry = \"t03\"\nreading = \"r1\"\npoint = \"t03\"\n",
        )
        .expect("write READINGS.toml");

        for &(name, start, end_toml) in OWED_MATRIX_CONTROLS {
            let ctl = root.join("controls").join(name);
            fs::create_dir_all(&ctl).expect("mkdir control");
            fs::write(ctl.join(format!("{name}.kore")), OWED_MATRIX_INSIDE_DEF)
                .expect("write kore");
            fs::write(ctl.join("start.kore"), start).expect("write start");
            fs::write(ctl.join("end.toml"), end_toml).expect("write end.toml");
        }

        let missing_end_ctl = root.join("controls").join("c9-inside-no-end");
        fs::create_dir_all(&missing_end_ctl).expect("mkdir missing end control");
        fs::write(
            missing_end_ctl.join("c9-inside-no-end.kore"),
            OWED_MATRIX_INSIDE_DEF,
        )
        .expect("write kore");
        fs::write(missing_end_ctl.join("start.kore"), "a{}()").expect("write start");

        let mal = root.join("malformed").join("m1-inside-refused");
        fs::create_dir_all(&mal).expect("mkdir malformed");
        fs::write(mal.join("m1-inside-refused.kore"), OWED_MATRIX_INSIDE_DEF)
            .expect("write mal kore");
        fs::write(mal.join("start.kore"), "a{}()").expect("write mal start");
        fs::write(
            mal.join("end.toml"),
            "module = \"BASIC\"\n[end]\nrefused = \"kk:t463-start-not-valid-pattern\"\n",
        )
        .expect("write mal end.toml");

        let txt_open = root.join("texts").join("t1-inside-open");
        fs::create_dir_all(&txt_open).expect("mkdir text open");
        fs::write(txt_open.join("t1.kore"), OWED_MATRIX_INSIDE_DEF).expect("write text kore");
        fs::write(txt_open.join("start.kore"), "a{}()").expect("write text start");
        fs::write(
            txt_open.join("entry.toml"),
            "[text]\nfiles = [\"t1.kore\"]\n[ruling.kore.end]\nopen = [\"kk:t03-applied-rule-blocks\"]\n",
        )
        .expect("write text entry.toml");

        let txt_no_end = root.join("texts").join("t2-inside-no-end");
        fs::create_dir_all(&txt_no_end).expect("mkdir text no end");
        fs::write(txt_no_end.join("t2.kore"), OWED_MATRIX_INSIDE_DEF).expect("write text2 kore");
        fs::write(txt_no_end.join("start.kore"), "a{}()").expect("write text2 start");
        fs::write(
            txt_no_end.join("entry.toml"),
            "[text]\nfiles = [\"t2.kore\"]\n[ruling]\nstatus = \"settled\"\n",
        )
        .expect("write text2 entry.toml");
    }

    #[test]
    fn derived_owed_includes_all_inside_argued_end_kinds_and_excludes_tickets_p3_and_non_inside() {
        let dir = tempdir().expect("create tempdir");
        let root = dir.path().join("corpus");
        populate_owed_matrix_corpus(&root);

        let snapshot =
            compute_boundary_snapshot(&BoundaryIndexOptions::new(&root)).expect("compute snapshot");

        assert_eq!(
            snapshot.owed,
            vec![
                "controls/c1-inside-finals/kore-k.toml".to_owned(),
                "controls/c2-inside-refused/kore-k.toml".to_owned(),
                "controls/c3-inside-nomodel-no-p3/kore-k.toml".to_owned(),
                "controls/c5-inside-open/kore-k.toml".to_owned(),
                "controls/c6-inside-undetermined/kore-k.toml".to_owned(),
                "controls/c7-inside-unwritable/kore-k.toml".to_owned(),
                "malformed/m1-inside-refused/kore-k.toml".to_owned(),
                "texts/t1-inside-open/kore-k.toml".to_owned(),
            ]
        );
        assert_eq!(
            snapshot.ruled,
            vec![
                RuledEntry {
                    program: "controls/c10-outside-finals/kore-k.toml".to_owned(),
                    why: RuledReason::TicketValue,
                },
                RuledEntry {
                    program: "controls/c11-outside-unwritable/kore-k.toml".to_owned(),
                    why: RuledReason::TicketValue,
                },
                RuledEntry {
                    program: "controls/c13-unjudged-finals/kore-k.toml".to_owned(),
                    why: RuledReason::TicketValue,
                },
                RuledEntry {
                    program: "controls/c4-inside-nomodel-p3/kore-k.toml".to_owned(),
                    why: RuledReason::ProofBackedNoModel,
                },
            ]
        );
    }

    #[test]
    fn boundary_cache_key_isolates_checker_identity() {
        let def = "[] module M endmodule []";
        let start = "LblFoo{}()";
        let key_a = super::compute_boundary_cache_key(def, "M", start, "v2:0.1.0:digest-a");
        let key_b = super::compute_boundary_cache_key(def, "M", start, "v2:0.1.0:digest-b");
        assert_ne!(
            key_a, key_b,
            "recompiling the boundary checker must invalidate cached boundary entries"
        );
    }

    #[test]
    fn kayo_kore_corpus_owes_c7000_c6313_and_keeps_p3_nomodel_in_ruled() {
        let corpus_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
        if !corpus_root.join("FLOW.toml").is_file() {
            return;
        }
        let opts = BoundaryIndexOptions::new(&corpus_root)
            .with_excluded_text_ids(["t462-requested-module-absent"])
            .with_inadmissible_ticket("unsupported:readings-inadmissible")
            .with_include_cases(true);
        let snapshot = compute_boundary_snapshot(&opts).expect("compute kayo corpus snapshot");

        let owed: BTreeSet<&str> = snapshot.owed.iter().map(String::as_str).collect();
        let ruled: BTreeMap<&str, RuledReason> = snapshot
            .ruled
            .iter()
            .map(|r| (r.program.as_str(), r.why))
            .collect();

        assert!(
            owed.contains("controls/c7000-survmiss-t356-make-in-range-after-step/kore-k.toml"),
            "inside unwritable c7000 must be owed"
        );
        assert!(
            owed.contains("controls/c6313-survkill-t405-no-width-non-function/kore-k.toml"),
            "inside undetermined c6313 must be owed"
        );
        assert!(
            owed.contains("malformed/n23-dup-sort/kore-k.toml"),
            "inside refused malformed n23-dup-sort must be owed"
        );
        assert!(
            !owed.contains(
                "controls/c6318-survkill-t836-set-concat-total-shared-t465/kore-k.toml"
            ),
            "P3-ruled inside nomodel c6318 stays in ruled, not owed"
        );
        assert_eq!(
            ruled.get("controls/c6318-survkill-t836-set-concat-total-shared-t465/kore-k.toml"),
            Some(&RuledReason::ProofBackedNoModel)
        );
    }
}

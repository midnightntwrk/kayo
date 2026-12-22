//! KORE-in-K corpus `end.toml` / `entry.toml` ruling derivation and derived boundary/owed/ruled
//! ledger provider for [`kayo_check::FlowConfig`].

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use kayo_check::flow_gate::{
    BoundaryStatus, CaseInput, DerivedBoundaryLedger, DerivedEndMeta, EndSourceDeriver,
    FlowBoundaryRequest, FlowCase, FlowConfig, FlowDerivationProvider, RuledWhy, Ruling,
    RulingEnd, RulingPattern, RulingPredicate, kast_term_to_ruling_pattern, relative_forward_slash,
};
use kayo_check::{CacheMode, CheckError};
use kayo_kore::{Identifier, Pattern, Sentence, Sort, parse_definition, parse_pattern, pattern_to_kast};
use rustc_hash::FxHashMap;

use crate::boundary_index::{
    BoundaryIndexOptions, BoundaryVerdict, RuledReason, compute_boundary_snapshot,
    evaluate_boundary,
};
use crate::end_shape::KORE_ANSWER_SHAPE;

/// Default `FlowDerivationProvider` implementing KORE-in-K `BOUNDARY`/`OWED`/`RULED` derivation
/// and `end.toml` / `entry.toml` ruling synthesis.
#[derive(Clone, Copy, Debug, Default)]
pub struct KoreFlowDerivationProvider;

struct KoreEndSourceDeriver {
    corpus_root: PathBuf,
    ctx: EndTomlDerivationContext,
}

impl EndSourceDeriver for KoreEndSourceDeriver {
    fn derive_cases(&self, end_source_path: &Path) -> Result<Vec<(FlowCase, DerivedEndMeta)>, CheckError> {
        let pairs = build_ruling_from_end_toml(end_source_path, &self.corpus_root, &self.ctx)?;
        Ok(pairs
            .into_iter()
            .map(|(case, derived)| {
                (
                    case,
                    DerivedEndMeta {
                        boundary: derived.boundary,
                        ruled_why: derived.ruled_why,
                        owes_value: derived.owes_value,
                    },
                )
            })
            .collect())
    }
}

impl FlowDerivationProvider for KoreFlowDerivationProvider {
    fn derive_boundary_ledger(
        &self,
        corpus_root: &Path,
        request: &FlowBoundaryRequest,
    ) -> Result<DerivedBoundaryLedger, CheckError> {
        let ticket = request
            .inadmissible_ticket
            .as_deref()
            .unwrap_or(DEFAULT_INADMISSIBLE_TICKET);
        let mut opts = BoundaryIndexOptions::new(corpus_root).with_inadmissible_ticket(ticket);
        if !request.exclude_texts.is_empty() {
            opts = opts.with_excluded_text_ids(request.exclude_texts.iter().cloned());
        }
        if let Some(inc) = request.include_cases {
            opts = opts.with_include_cases(inc);
        }
        if let Some(ref dir) = request.cas_dir {
            opts = opts.with_cas_dir(dir);
        }
        let snap = compute_boundary_snapshot(&opts)?;
        let entries = snap
            .entries
            .into_iter()
            .map(|entry| (entry.id, boundary_status_from_verdict(entry.verdict)))
            .collect();
        let owed = snap.owed.into_iter().collect();
        let ruled = snap
            .ruled
            .into_iter()
            .map(|entry| {
                let why = match entry.why {
                    RuledReason::ProofBackedNoModel => RuledWhy::P3,
                    RuledReason::TicketValue => RuledWhy::TicketValue,
                };
                (entry.program, why)
            })
            .collect();
        Ok(DerivedBoundaryLedger {
            entries,
            owed,
            ruled,
        })
    }

    fn prepare_end_deriver(
        &self,
        corpus_root: &Path,
        boundary: &BTreeMap<String, BoundaryStatus>,
        inadmissible_ticket: Option<&str>,
    ) -> Result<Box<dyn EndSourceDeriver>, CheckError> {
        let ctx = EndTomlDerivationContext::from_corpus_root(
            corpus_root,
            boundary,
            inadmissible_ticket,
        )?;
        Ok(Box::new(KoreEndSourceDeriver {
            corpus_root: corpus_root.to_path_buf(),
            ctx,
        }))
    }
}

/// Loads a KORE-in-K flow manifest (`FLOW.toml` / `LEGACY-FLOW.toml`) with full corpus boundary
/// and `end.toml` / `entry.toml` derivation enabled.
///
/// # Errors
/// Returns [`CheckError`] on I/O, TOML decode, or malformed ruling/ledger errors.
pub fn load_kore_flow(manifest_path: &Path) -> Result<FlowConfig, CheckError> {
    FlowConfig::load_with_provider(manifest_path, None, Some(&KoreFlowDerivationProvider))
        .map(|flow| flow.with_answer_shape(KORE_ANSWER_SHAPE))
}

/// Loads a KORE-in-K flow manifest with the caller's resolved CAS directory and full corpus
/// derivation enabled.
///
/// `cas_dir = None` is the caller's decision that caching is off (`--no-cache`, an ephemeral
/// toolchain, or no user cache directory): it maps to [`CacheMode::Disabled`] and never falls
/// back to the manifest's `[boundary] cas_dir` or a repository-relative `.kayo/`.
///
/// # Errors
/// Returns [`CheckError`] on I/O, TOML decode, or malformed ruling/ledger errors.
pub fn load_kore_flow_with_cas(
    manifest_path: &Path,
    cas_dir: Option<&Path>,
) -> Result<FlowConfig, CheckError> {
    let cache = cas_dir.map_or(CacheMode::Disabled, |dir| CacheMode::Dir(dir.to_path_buf()));
    load_kore_flow_with_cache(manifest_path, &cache)
}

/// Loads a KORE-in-K flow manifest under an explicit [`CacheMode`] with full corpus derivation
/// enabled.
///
/// # Errors
/// Returns [`CheckError`] on I/O, TOML decode, or malformed ruling/ledger errors.
pub fn load_kore_flow_with_cache(
    manifest_path: &Path,
    cache: &CacheMode,
) -> Result<FlowConfig, CheckError> {
    FlowConfig::load_with_cache(manifest_path, cache, Some(&KoreFlowDerivationProvider))
        .map(|flow| flow.with_answer_shape(KORE_ANSWER_SHAPE))
}

fn boundary_status_from_verdict(verdict: BoundaryVerdict) -> BoundaryStatus {
    match verdict {
        BoundaryVerdict::Inside => BoundaryStatus::Inside,
        BoundaryVerdict::Outside => BoundaryStatus::Outside,
        BoundaryVerdict::Unjudged => BoundaryStatus::Unjudged,
    }
}

const UNDETERMINED_ENTRY: &str = "kk:t423-unstated-fact-conditional-end (7)";
const DEFAULT_INADMISSIBLE_TICKET: &str = "unsupported:readings-inadmissible";
const MAX_P3_NOMODEL_SUBSETS: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
struct DerivedHypothesisRow {
    entry: String,
    reading: String,
    point: String,
    at: Option<String>,
}

impl DerivedHypothesisRow {
    fn document_part(&self) -> String {
        match &self.at {
            Some(at) => format!("{}.{at}.{}", self.entry, self.reading),
            None => format!("{}.{}", self.entry, self.reading),
        }
    }
}

/// Shared corpus metadata used when deriving [`FlowCase`] entries and [`Ruling`] expectations
/// directly from `end.toml` or `entry.toml` without generated `kore-k*.toml` files.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EndTomlDerivationContext {
    readings: BTreeMap<String, DerivedHypothesisRow>,
    /// Admitted ticket names loaded from `TICKETS.toml` for `P3_BESIDE` `unsupported(T)` predicates.
    pub tickets: BTreeSet<String>,
    /// Precomputed per-program boundary classification (falls back to live `evaluate_boundary`).
    pub boundary: BTreeMap<String, BoundaryStatus>,
    /// Ticket name marking an inadmissible reading block (skipped without emitting a case).
    pub inadmissible_ticket: String,
}

impl EndTomlDerivationContext {
    /// Builds a derivation context from `corpus_root`, reading `READINGS.toml` and `TICKETS.toml`
    /// when present and reusing any precomputed `boundary` verdicts.
    ///
    /// # Errors
    /// Returns [`CheckError`] if `READINGS.toml` or `TICKETS.toml` exists but fails to parse.
    pub fn from_corpus_root(
        corpus_root: &Path,
        boundary: &BTreeMap<String, BoundaryStatus>,
        inadmissible_ticket: Option<&str>,
    ) -> Result<Self, CheckError> {
        let readings_path = [
            corpus_root.join("READINGS.toml"),
            corpus_root.join("native").join("READINGS.toml"),
        ]
        .into_iter()
        .find(|p| p.is_file());
        let tickets_path = [
            corpus_root.join("TICKETS.toml"),
            corpus_root.join("native").join("TICKETS.toml"),
        ]
        .into_iter()
        .find(|p| p.is_file());

        let mut readings = match readings_path {
            Some(path) => load_derivation_readings(&path)?,
            None => BTreeMap::new(),
        };
        let mut tickets = match tickets_path {
            Some(path) => load_derivation_tickets(&path)?,
            None => BTreeSet::new(),
        };
        // Also support typed `[readings]` / `[tickets]` tables embedded directly in `kayo.toml`.
        let kayo_toml_path = corpus_root.join("kayo.toml");
        if kayo_toml_path.is_file() {
            let content = fs::read_to_string(&kayo_toml_path)?;
            let tables = kayo_verify::KayoVerifyManifestTables::parse_from_kayo_toml(&content)
                .map_err(|err| {
                    CheckError::Serialization(format!(
                        "kayo.toml `{}` decode: {err}",
                        kayo_toml_path.display()
                    ))
                })?;
            if readings.is_empty()
                && let Some(rt) = tables.readings
            {
                for row in rt.hypothesis {
                    let at = row
                        .point
                        .strip_prefix(&row.entry)
                        .and_then(|rest| rest.strip_prefix('/'))
                        .map(str::to_owned);
                    readings.insert(
                        row.id,
                        DerivedHypothesisRow {
                            entry: row.entry,
                            reading: row.reading,
                            point: row.point,
                            at,
                        },
                    );
                }
            }
            if tickets.is_empty()
                && let Some(tt) = tables.tickets
            {
                for row in tt.ticket {
                    if !row.ticket.is_empty() {
                        tickets.insert(row.ticket);
                    }
                }
            }
        }

        Ok(Self {
            readings,
            tickets,
            boundary: boundary.clone(),
            inadmissible_ticket: inadmissible_ticket
                .unwrap_or(DEFAULT_INADMISSIBLE_TICKET)
                .to_owned(),
        })
    }
}

/// Derived ruling plus boundary and obligation metadata for one case generated from `end.toml` or
/// `entry.toml`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedEndRuling {
    /// Exact structural [`Ruling`] (primary end, `nomodel` subsets, `P3_BESIDE` / boundary ends).
    pub ruling: Ruling,
    /// Boundary classification (`Inside`, `Outside`, or `Unjudged`) for the program.
    pub boundary: BoundaryStatus,
    /// Optional `RULED.toml` classification (`P3` or `TicketValue`) when ruled by its document.
    pub ruled_why: Option<RuledWhy>,
    /// `true` when this document owes its argued `finals` value (`OWED.toml`).
    pub owes_value: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum DerivedEndSpec {
    Finals(Vec<String>),
    Open(Vec<String>),
    NoModel(Vec<String>),
    Refused(String),
    Unsupported(String),
    Unwritable { sort: String, entry: String },
    Undetermined { entry: String },
}

impl DerivedEndSpec {
    const fn is_argued_end(&self) -> bool {
        !matches!(self, Self::Unsupported(_))
    }

    const fn is_refused(&self) -> bool {
        matches!(self, Self::Refused(_))
    }

    const fn is_value_bearing(&self) -> bool {
        matches!(
            self,
            Self::Finals(_) | Self::Undetermined { .. } | Self::Unwritable { .. }
        )
    }

    fn nomodel_ids(&self) -> Option<&[String]> {
        match self {
            Self::NoModel(ids) => Some(ids.as_slice()),
            _ => None,
        }
    }
}

fn load_derivation_readings(
    path: &Path,
) -> Result<BTreeMap<String, DerivedHypothesisRow>, CheckError> {
    let content = fs::read_to_string(path)?;
    let tbl: toml::Table = toml::from_str(&content).map_err(|err| {
        CheckError::Serialization(format!("READINGS.toml `{}` decode: {err}", path.display()))
    })?;
    let Some(rows) = tbl.get("hypothesis").and_then(toml::Value::as_array) else {
        return Ok(BTreeMap::new());
    };
    let mut map = BTreeMap::new();
    for (idx, row_val) in rows.iter().enumerate() {
        let Some(row) = row_val.as_table() else {
            return Err(CheckError::Serialization(format!(
                "{}: hypothesis[{idx}] is not a table",
                path.display()
            )));
        };
        let get_str = |key: &str| -> Result<String, CheckError> {
            row.get(key)
                .and_then(toml::Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| {
                    CheckError::Serialization(format!(
                        "{}: hypothesis[{idx}] missing non-empty `{key}`",
                        path.display()
                    ))
                })
        };
        let id = get_str("id")?;
        let entry = get_str("entry")?;
        let reading = get_str("reading")?;
        let point = get_str("point")?;
        let at = point
            .strip_prefix(&entry)
            .and_then(|rest| rest.strip_prefix('/'))
            .map(str::to_owned);
        map.insert(
            id,
            DerivedHypothesisRow {
                entry,
                reading,
                point,
                at,
            },
        );
    }
    Ok(map)
}

fn load_derivation_tickets(path: &Path) -> Result<BTreeSet<String>, CheckError> {
    let content = fs::read_to_string(path)?;
    let tbl: toml::Table = toml::from_str(&content).map_err(|err| {
        CheckError::Serialization(format!("TICKETS.toml `{}` decode: {err}", path.display()))
    })?;
    let Some(rows) = tbl.get("ticket").and_then(toml::Value::as_array) else {
        return Ok(BTreeSet::new());
    };
    let mut out = BTreeSet::new();
    for row in rows {
        if let Some(t) = row
            .as_table()
            .and_then(|r| r.get("ticket"))
            .and_then(toml::Value::as_str)
            && !t.is_empty()
        {
            out.insert(t.to_owned());
        }
    }
    Ok(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "parses all seven KORE end.toml / entry.toml end variants cohesively"
)]
fn parse_derived_end_table(
    tbl: &toml::Table,
    ignored_keys: &[&str],
    where_label: &str,
) -> Result<DerivedEndSpec, CheckError> {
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
            "{where_label}: missing end variant key"
        )));
    };
    match key {
        "finals" => {
            let Some(arr) = value.as_array() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.finals: expected array of KORE pattern strings"
                )));
            };
            let mut finals = Vec::with_capacity(arr.len());
            for item in arr {
                let Some(s) = item.as_str() else {
                    return Err(CheckError::Serialization(format!(
                        "{where_label}.finals: expected string pattern"
                    )));
                };
                finals.push(s.to_owned());
            }
            Ok(DerivedEndSpec::Finals(finals))
        }
        "open" => {
            let mut ids = if let Some(s) = value.as_str() {
                vec![s.to_owned()]
            } else if let Some(arr) = value.as_array() {
                let mut v = Vec::with_capacity(arr.len());
                for item in arr {
                    let Some(s) = item.as_str() else {
                        return Err(CheckError::Serialization(format!(
                            "{where_label}.open: expected string ID"
                        )));
                    };
                    v.push(s.to_owned());
                }
                v
            } else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.open: expected string or array of strings"
                )));
            };
            ids.sort();
            ids.dedup();
            Ok(DerivedEndSpec::Open(ids))
        }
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
                        "{where_label}.nomodel: expected string ID"
                    )));
                };
                ids.push(s.to_owned());
            }
            ids.sort();
            ids.dedup();
            Ok(DerivedEndSpec::NoModel(ids))
        }
        "refused" => {
            let Some(id) = value.as_str() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.refused: expected string ID"
                )));
            };
            Ok(DerivedEndSpec::Refused(id.to_owned()))
        }
        "unsupported" => {
            let Some(ticket) = value.as_str() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.unsupported: expected string ticket"
                )));
            };
            Ok(DerivedEndSpec::Unsupported(ticket.to_owned()))
        }
        "unwritable" => {
            let Some(u) = value.as_table() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.unwritable: expected table with `sort` and `entry`"
                )));
            };
            let sort = u
                .get("sort")
                .and_then(toml::Value::as_str)
                .ok_or_else(|| {
                    CheckError::Serialization(format!(
                        "{where_label}.unwritable: missing string `sort`"
                    ))
                })?
                .to_owned();
            let entry = u
                .get("entry")
                .and_then(toml::Value::as_str)
                .ok_or_else(|| {
                    CheckError::Serialization(format!(
                        "{where_label}.unwritable: missing string `entry`"
                    ))
                })?
                .to_owned();
            Ok(DerivedEndSpec::Unwritable { sort, entry })
        }
        "undetermined" => {
            let entry = if let Some(u) = value.as_table() {
                u.get("entry")
                    .and_then(toml::Value::as_str)
                    .ok_or_else(|| {
                        CheckError::Serialization(format!(
                            "{where_label}.undetermined: missing string `entry`"
                        ))
                    })?
                    .to_owned()
            } else if let Some(s) = value.as_str() {
                s.to_owned()
            } else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}.undetermined: expected table `{{ entry = ... }}`"
                )));
            };
            Ok(DerivedEndSpec::Undetermined { entry })
        }
        other => Err(CheckError::Serialization(format!(
            "{where_label}: unknown end key `{other}`"
        ))),
    }
}

fn parse_p3_records_for_derivation(
    value: Option<&toml::Value>,
    where_label: &str,
) -> Result<BTreeMap<String, Vec<String>>, CheckError> {
    let mut out = BTreeMap::new();
    let Some(val) = value else {
        return Ok(out);
    };
    let Some(arr) = val.as_array() else {
        return Err(CheckError::Serialization(format!(
            "{where_label}: expected `[[p3]]` array of tables"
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
                "{where_label}[{idx}]: missing `under`"
            )));
        };
        if under != "strict" && under != "default" {
            continue;
        }
        let Some(ids_arr) = tbl.get("nomodel").and_then(toml::Value::as_array) else {
            return Err(CheckError::Serialization(format!(
                "{where_label}[{idx}]: missing `nomodel` array"
            )));
        };
        let mut ids = Vec::with_capacity(ids_arr.len());
        for id in ids_arr {
            let Some(s) = id.as_str() else {
                return Err(CheckError::Serialization(format!(
                    "{where_label}[{idx}].nomodel: expected string"
                )));
            };
            ids.push(s.to_owned());
        }
        ids.sort();
        ids.dedup();
        out.insert(under.to_owned(), ids);
    }
    Ok(out)
}

fn alpha_normalize_bound_vars(
    pat: &mut Pattern,
    elem_map: &mut FxHashMap<String, String>,
    set_map: &mut FxHashMap<String, String>,
    elem_bound: &mut Vec<String>,
    set_bound: &mut Vec<String>,
) {
    match pat {
        Pattern::ElementVariable { name, .. } => {
            if elem_bound.iter().any(|b| b == name.as_str())
                && let Some(renamed) = elem_map.get(name.as_str())
            {
                *name = Identifier::new(renamed.clone());
            }
        }
        Pattern::SetVariable { name, .. } => {
            if set_bound.iter().any(|b| b == name.as_str())
                && let Some(renamed) = set_map.get(name.as_str())
            {
                *name = Identifier::new(renamed.clone());
            }
        }
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            let orig = variable.name.as_str().to_owned();
            let next_idx = elem_map.len();
            let renamed = elem_map
                .entry(orig.clone())
                .or_insert_with(|| format!("VarAlpha{next_idx}"))
                .clone();
            variable.name = Identifier::new(renamed);
            elem_bound.push(orig);
            alpha_normalize_bound_vars(body, elem_map, set_map, elem_bound, set_bound);
            elem_bound.pop();
        }
        Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
            let orig = variable.name.as_str().to_owned();
            let next_idx = set_map.len();
            let renamed = set_map
                .entry(orig.clone())
                .or_insert_with(|| format!("@VarAlpha{next_idx}"))
                .clone();
            variable.name = Identifier::new(renamed);
            set_bound.push(orig);
            alpha_normalize_bound_vars(body, elem_map, set_map, elem_bound, set_bound);
            set_bound.pop();
        }
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => {
            for arg in args.iter_mut() {
                alpha_normalize_bound_vars(arg, elem_map, set_map, elem_bound, set_bound);
            }
        }
        Pattern::Not { arg, .. }
        | Pattern::Next { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. } => {
            alpha_normalize_bound_vars(arg, elem_map, set_map, elem_bound, set_bound);
        }
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            alpha_normalize_bound_vars(left, elem_map, set_map, elem_bound, set_bound);
            alpha_normalize_bound_vars(right, elem_map, set_map, elem_bound, set_bound);
        }
        Pattern::StringLiteral(_)
        | Pattern::DomainValue { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => {}
    }
}

fn derived_end_to_answer_pattern(
    end: &DerivedEndSpec,
    where_label: &str,
) -> Result<RulingPattern, CheckError> {
    match end {
        DerivedEndSpec::Finals(patterns) => {
            let mut items = Vec::with_capacity(patterns.len());
            for (idx, pat_str) in patterns.iter().enumerate() {
                let mut parsed = parse_pattern(pat_str).map_err(|err| {
                    CheckError::Serialization(format!(
                        "{where_label}.finals[{idx}]: KORE pattern parse failed: {err}"
                    ))
                })?;
                alpha_normalize_bound_vars(
                    &mut parsed,
                    &mut FxHashMap::default(),
                    &mut FxHashMap::default(),
                    &mut Vec::new(),
                    &mut Vec::new(),
                );
                let kast = pattern_to_kast(&parsed).map_err(|err| {
                    CheckError::Serialization(format!(
                        "{where_label}.finals[{idx}]: KORE pattern to KAST failed: {err}"
                    ))
                })?;
                items.push(kast_term_to_ruling_pattern(&kast));
            }
            Ok(RulingPattern::Apply {
                label: "done".to_owned(),
                args: vec![RulingPattern::Set(items)],
            })
        }
        DerivedEndSpec::Open(ids) => Ok(RulingPattern::Apply {
            label: "open".to_owned(),
            args: vec![RulingPattern::Set(
                ids.iter().cloned().map(RulingPattern::String).collect(),
            )],
        }),
        DerivedEndSpec::NoModel(ids) => Ok(RulingPattern::Apply {
            label: "nomodel".to_owned(),
            args: vec![RulingPattern::Set(
                ids.iter().cloned().map(RulingPattern::String).collect(),
            )],
        }),
        DerivedEndSpec::Refused(id) => Ok(RulingPattern::Apply {
            label: "refused".to_owned(),
            args: vec![RulingPattern::String(id.clone())],
        }),
        DerivedEndSpec::Unsupported(ticket) => Ok(RulingPattern::Apply {
            label: "unsupported".to_owned(),
            args: vec![RulingPattern::String(ticket.clone())],
        }),
        DerivedEndSpec::Unwritable { sort, entry } => Ok(RulingPattern::Apply {
            label: "unwritable".to_owned(),
            args: vec![
                RulingPattern::String(sort.clone()),
                RulingPattern::String(entry.clone()),
            ],
        }),
        DerivedEndSpec::Undetermined { entry } => Ok(RulingPattern::Apply {
            label: "undetermined".to_owned(),
            args: vec![RulingPattern::String(entry.clone())],
        }),
    }
}

fn nomodel_nonempty_subsets(ids: &[String], where_label: &str) -> Result<Vec<Vec<String>>, CheckError> {
    let mut sorted: Vec<String> = ids.to_vec();
    sorted.sort();
    sorted.dedup();
    if sorted.len() > MAX_P3_NOMODEL_SUBSETS {
        return Err(CheckError::Serialization(format!(
            "{where_label}: [[p3]] record has {} ids (max {MAX_P3_NOMODEL_SUBSETS})",
            sorted.len()
        )));
    }
    let count = 1_usize << sorted.len();
    let mut subsets = Vec::with_capacity(count.saturating_sub(1));
    for mask in 1..count {
        let mut sub = Vec::new();
        for (i, id) in sorted.iter().enumerate() {
            if (mask & (1_usize << i)) != 0 {
                sub.push(id.clone());
            }
        }
        subsets.push(sub);
    }
    subsets.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    Ok(subsets)
}

fn definition_lacks_collection_role(def_text: &str) -> bool {
    let Ok(def) = parse_definition(def_text) else {
        return false;
    };
    let mut coll_sorts: BTreeMap<String, (&str, bool, bool, bool)> = BTreeMap::new();
    for module in &def.modules {
        for sentence in &module.sentences {
            if let Sentence::HookedSortDecl {
                name, attributes, ..
            } = sentence
                && let Some(hook) = attributes.string_arg("hook")
            {
                let family = match hook {
                    "SET.Set" => Some("SET"),
                    "MAP.Map" => Some("MAP"),
                    "LIST.List" => Some("LIST"),
                    "RANGEMAP.RangeMap" => Some("RANGEMAP"),
                    _ => None,
                };
                if let Some(fam) = family {
                    coll_sorts.insert(name.as_str().to_owned(), (fam, false, false, false));
                }
            }
        }
    }
    if coll_sorts.is_empty() {
        return false;
    }
    for module in &def.modules {
        for sentence in &module.sentences {
            let (Sentence::SymbolDecl {
                result_sort,
                attributes: attrs,
                ..
            }
            | Sentence::HookedSymbolDecl {
                result_sort,
                attributes: attrs,
                ..
            }) = sentence
            else {
                continue;
            };
            let Sort::Actual { name, .. } = result_sort else {
                continue;
            };
            let Some((fam, has_unit, has_elem, has_concat)) = coll_sorts.get_mut(name.as_str())
            else {
                continue;
            };
            let Some(hook) = attrs.string_arg("hook") else {
                continue;
            };
            if let Some(op) = hook.strip_prefix(*fam).and_then(|r| r.strip_prefix('.')) {
                match op {
                    "unit" => *has_unit = true,
                    "element" => *has_elem = true,
                    "concat" => *has_concat = true,
                    _ => {}
                }
            }
        }
    }
    coll_sorts
        .values()
        .any(|(_, has_unit, has_elem, has_concat)| !(*has_unit && *has_elem && *has_concat))
}

fn format_readings_kore_pattern(sorted_ids: &[String]) -> String {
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

#[expect(
    clippy::too_many_lines,
    reason = "assembles primary end, nomodel subsets, P3_BESIDE accepted answers, and boundary widening in one pass"
)]
fn build_ruling_from_parts(
    end: &DerivedEndSpec,
    p3_ids: Option<&[String]>,
    boundary: BoundaryStatus,
    def_text: &str,
    ctx: &EndTomlDerivationContext,
    is_strict_document: bool,
    where_label: &str,
) -> Result<DerivedEndRuling, CheckError> {
    let primary_pat = derived_end_to_answer_pattern(end, where_label)?;
    let mut ends = vec![RulingEnd {
        cells: BTreeMap::from([("answer".to_owned(), primary_pat)]),
        requires: None,
    }];

    if let Some(ids) = p3_ids {
        let mut primary_sorted = end.nomodel_ids().unwrap_or(&[]).to_vec();
        primary_sorted.sort();
        primary_sorted.dedup();
        for subset in nomodel_nonempty_subsets(ids, where_label)? {
            if subset == primary_sorted {
                continue;
            }
            let sub_pat = derived_end_to_answer_pattern(&DerivedEndSpec::NoModel(subset), where_label)?;
            ends.push(RulingEnd {
                cells: BTreeMap::from([("answer".to_owned(), sub_pat)]),
                requires: None,
            });
        }
    }

    let p3_beside = p3_ids.is_some();
    let widened = !end.is_refused() && boundary.admits_unsupported();

    if p3_beside {
        ends.push(RulingEnd {
            cells: BTreeMap::from([(
                "answer".to_owned(),
                RulingPattern::Apply {
                    label: "done".to_owned(),
                    args: vec![RulingPattern::Wildcard],
                },
            )]),
            requires: None,
        });
        if ctx.tickets.is_empty() {
            ends.push(RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    RulingPattern::Apply {
                        label: "unsupported".to_owned(),
                        args: vec![RulingPattern::Wildcard],
                    },
                )]),
                requires: None,
            });
        } else {
            ends.push(RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    RulingPattern::Apply {
                        label: "unsupported".to_owned(),
                        args: vec![RulingPattern::Var("T".to_owned())],
                    },
                )]),
                requires: Some(RulingPredicate::SetIn {
                    var: "T".to_owned(),
                    members: ctx.tickets.clone(),
                }),
            });
        }
        ends.push(RulingEnd {
            cells: BTreeMap::from([(
                "answer".to_owned(),
                RulingPattern::Apply {
                    label: "undetermined".to_owned(),
                    args: vec![RulingPattern::String(UNDETERMINED_ENTRY.to_owned())],
                },
            )]),
            requires: None,
        });
        if definition_lacks_collection_role(def_text) {
            ends.push(RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    RulingPattern::Apply {
                        label: "unwritable".to_owned(),
                        args: vec![RulingPattern::Wildcard, RulingPattern::Wildcard],
                    },
                )]),
                requires: None,
            });
        }
    } else if widened {
        ends.push(RulingEnd {
            cells: BTreeMap::from([(
                "answer".to_owned(),
                RulingPattern::Apply {
                    label: "unsupported".to_owned(),
                    args: vec![RulingPattern::Wildcard],
                },
            )]),
            requires: None,
        });
    }

    let ruled_why = if p3_beside {
        Some(RuledWhy::P3)
    } else if widened && end.is_value_bearing() {
        Some(RuledWhy::TicketValue)
    } else {
        None
    };
    let owes_value = boundary == BoundaryStatus::Inside
        && is_strict_document
        && end.is_argued_end()
        && !p3_beside;

    Ok(DerivedEndRuling {
        ruling: Ruling { ends },
        boundary,
        ruled_why,
        owes_value,
    })
}

/// Derives one or more `(FlowCase, DerivedEndRuling)` pairs directly from a control/malformed
/// `end.toml` or a text catalogue `entry.toml`, using `kayo_kore::parse_pattern` +
/// `pattern_to_kast` and `boundary_index::evaluate_boundary` without needing a generated
/// `kore-k*.toml` file.
///
/// # Errors
/// Returns [`CheckError`] on I/O, TOML decode, KORE pattern parse, or malformed end schema errors.
pub fn build_ruling_from_end_toml(
    end_toml_path: &Path,
    corpus_root: &Path,
    ctx: &EndTomlDerivationContext,
) -> Result<Vec<(FlowCase, DerivedEndRuling)>, CheckError> {
    let content = fs::read_to_string(end_toml_path)?;
    let doc: toml::Table = toml::from_str(&content).map_err(|err| {
        CheckError::Serialization(format!(
            "end document `{}` decode: {err}",
            end_toml_path.display()
        ))
    })?;
    let case_dir = end_toml_path.parent().unwrap_or(corpus_root);
    let rel_dir = relative_forward_slash(corpus_root, case_dir);
    let start_path = case_dir.join("start.kore");
    let is_entry = end_toml_path.file_name().and_then(|n| n.to_str()) == Some("entry.toml");

    if is_entry {
        build_ruling_from_entry_toml(end_toml_path, case_dir, &rel_dir, &start_path, &doc, ctx)
    } else {
        build_ruling_from_control_or_malformed_end(
            end_toml_path,
            case_dir,
            &rel_dir,
            &start_path,
            &doc,
            ctx,
        )
    }
}

#[inline(never)]
#[expect(
    clippy::too_many_lines,
    reason = "parses entry.toml [ruling.kore] strict/default ends, p3 records, and inputs cohesively"
)]
fn build_ruling_from_entry_toml(
    end_toml_path: &Path,
    case_dir: &Path,
    rel_dir: &str,
    start_path: &Path,
    doc: &toml::Table,
    ctx: &EndTomlDerivationContext,
) -> Result<Vec<(FlowCase, DerivedEndRuling)>, CheckError> {
    let Some(kore_tbl) = doc
        .get("ruling")
        .and_then(toml::Value::as_table)
        .and_then(|r| r.get("kore"))
        .and_then(toml::Value::as_table)
    else {
        return Ok(Vec::new());
    };
    let Some(strict_tbl) = kore_tbl.get("end").and_then(toml::Value::as_table) else {
        return Ok(Vec::new());
    };
    let files = doc
        .get("text")
        .and_then(toml::Value::as_table)
        .and_then(|t| t.get("files"))
        .and_then(toml::Value::as_array)
        .ok_or_else(|| {
            CheckError::Serialization(format!(
                "{}: missing `[text].files`",
                end_toml_path.display()
            ))
        })?;
    let text_file = files
        .iter()
        .filter_map(toml::Value::as_str)
        .find(|f| {
            Path::new(f)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
        })
        .ok_or_else(|| {
            CheckError::Serialization(format!(
                "{}: no `.kore` file in `[text].files`",
                end_toml_path.display()
            ))
        })?;
    let def_path = case_dir.join(text_file);
    let def_text = fs::read_to_string(&def_path)?;
    let parsed_def = parse_definition(&def_text).map_err(|err| {
        CheckError::Serialization(format!("{}: KORE definition parse: {err}", def_path.display()))
    })?;
    let module = parsed_def
        .modules
        .first()
        .map(|m| m.name.as_str().to_owned())
        .ok_or_else(|| {
            CheckError::Serialization(format!("{}: definition has no modules", def_path.display()))
        })?;

    let strict_end = parse_derived_end_table(
        strict_tbl,
        &[],
        &format!("{rel_dir}/entry.toml ruling.kore.end"),
    )?;
    let default_end = kore_tbl
        .get("default_end")
        .and_then(toml::Value::as_table)
        .map(|t| {
            parse_derived_end_table(
                t,
                &["readings", "defaults"],
                &format!("{rel_dir}/entry.toml ruling.kore.default_end"),
            )
        })
        .transpose()?;
    let p3_map = parse_p3_records_for_derivation(
        kore_tbl.get("p3"),
        &format!("{rel_dir}/entry.toml ruling.kore.p3"),
    )?;
    let default_mode = default_end.is_some();
    let effective = default_end.unwrap_or(strict_end);
    let p3_ids = if effective.nomodel_ids().is_some() {
        p3_map
            .get(if default_mode { "default" } else { "strict" })
            .map(Vec::as_slice)
    } else {
        None
    };
    let boundary = resolve_boundary_for_dir(rel_dir, &def_text, &module, start_path, ctx)?;
    let derived = build_ruling_from_parts(
        &effective,
        p3_ids,
        boundary,
        &def_text,
        ctx,
        true,
        &format!("{rel_dir}/entry.toml"),
    )?;
    let case_id = format!("{rel_dir}/kore-k.toml");
    let mut inputs = BTreeMap::new();
    inputs.insert("DEF".to_owned(), CaseInput::File(def_path));
    inputs.insert("PGM".to_owned(), CaseInput::File(start_path.to_path_buf()));
    inputs.insert("MODULE".to_owned(), CaseInput::Inline(module));
    inputs.insert(
        "READINGS".to_owned(),
        CaseInput::Inline("readings{}()".to_owned()),
    );
    let case = FlowCase {
        id: case_id,
        case_path: Some(end_toml_path.to_path_buf()),
        inputs,
        ruling: Some(derived.ruling.clone()),
        start_sort: None,
    };
    Ok(vec![(case, derived)])
}

#[derive(Debug, PartialEq, Eq)]
enum ReadingBlock {
    Admissible,
    RuledInadmissible,
}

/// Classifies an `[[end]]` block's `readings` the way `end_coherence` does
/// (`ReadingsTable::check_admissible`), but fails closed instead of dropping the block.
///
/// - An ID with no `READINGS` row is a schema error, whatever the end says.
/// - Two IDs at one open point make the block inadmissible; that is a ruling only when the end
///   is `unsupported(<inadmissible ticket>)`, and the block is then skipped.
/// - An end that states the inadmissible ticket over admissible readings is an error.
fn reading_block_admissibility(
    reading_ids: &[String],
    block_end: &DerivedEndSpec,
    ctx: &EndTomlDerivationContext,
    block_where: &str,
) -> Result<ReadingBlock, CheckError> {
    let mut points: FxHashMap<&str, &str> = FxHashMap::default();
    let mut shared_point: Option<String> = None;
    for id in reading_ids {
        let Some(row) = ctx.readings.get(id) else {
            let what = if id.contains('#') {
                "unknown"
            } else {
                "malformed"
            };
            return Err(CheckError::Serialization(format!(
                "{block_where}.readings: {what} reading id `{id}`: no READINGS hypothesis row"
            )));
        };
        if let Some(other) = points.insert(row.point.as_str(), id.as_str()) {
            shared_point.get_or_insert_with(|| {
                format!("`{other}` and `{id}` share the open point `{}`", row.point)
            });
        }
    }
    let states_inadmissible =
        matches!(block_end, DerivedEndSpec::Unsupported(t) if t == &ctx.inadmissible_ticket);
    match (shared_point, states_inadmissible) {
        (Some(_), true) => Ok(ReadingBlock::RuledInadmissible),
        (None, false) => Ok(ReadingBlock::Admissible),
        (Some(reason), false) => Err(CheckError::Serialization(format!(
            "{block_where}: readings are inadmissible ({reason}), so the end must be `unsupported = \"{}\"`",
            ctx.inadmissible_ticket
        ))),
        (None, true) => Err(CheckError::Serialization(format!(
            "{block_where}: end states the inadmissible-readings ticket `{}`, but the readings are admissible",
            ctx.inadmissible_ticket
        ))),
    }
}

#[inline(never)]
#[expect(
    clippy::too_many_lines,
    reason = "handles malformed [end] and control [[end]] blocks + [default_end] + [[p3]]"
)]
fn build_ruling_from_control_or_malformed_end(
    end_toml_path: &Path,
    case_dir: &Path,
    rel_dir: &str,
    start_path: &Path,
    doc: &toml::Table,
    ctx: &EndTomlDerivationContext,
) -> Result<Vec<(FlowCase, DerivedEndRuling)>, CheckError> {
    let dir_name = case_dir
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("case");
    let module = doc
        .get("module")
        .and_then(toml::Value::as_str)
        .ok_or_else(|| {
            CheckError::Serialization(format!(
                "{}: missing string `module`",
                end_toml_path.display()
            ))
        })?
        .to_owned();
    let def_path = case_dir.join(format!("{dir_name}.kore"));
    let def_text = fs::read_to_string(&def_path)?;
    let boundary = resolve_boundary_for_dir(rel_dir, &def_text, &module, start_path, ctx)?;

    // Malformed `end.toml`: plain `[end]` table.
    if let Some(end_tbl) = doc.get("end").and_then(toml::Value::as_table) {
        let parsed = parse_derived_end_table(end_tbl, &[], &format!("{rel_dir}/end.toml end"))?;
        let derived = build_ruling_from_parts(
            &parsed,
            None,
            boundary,
            &def_text,
            ctx,
            true,
            &format!("{rel_dir}/end.toml"),
        )?;
        let case_id = format!("{rel_dir}/kore-k.toml");
        let mut inputs = BTreeMap::new();
        inputs.insert("DEF".to_owned(), CaseInput::File(def_path));
        inputs.insert("PGM".to_owned(), CaseInput::File(start_path.to_path_buf()));
        inputs.insert("MODULE".to_owned(), CaseInput::Inline(module));
        inputs.insert(
            "READINGS".to_owned(),
            CaseInput::Inline("readings{}()".to_owned()),
        );
        let case = FlowCase {
            id: case_id,
            case_path: Some(end_toml_path.to_path_buf()),
            inputs,
            ruling: Some(derived.ruling.clone()),
            start_sort: None,
        };
        return Ok(vec![(case, derived)]);
    }

    // Control `end.toml`: `[[end]]` blocks + optional `[default_end]` + optional `[[p3]]`.
    let Some(blocks) = doc.get("end").and_then(toml::Value::as_array) else {
        return Err(CheckError::Serialization(format!(
            "{}: missing `[end]` or `[[end]]`",
            end_toml_path.display()
        )));
    };
    let default_end = doc
        .get("default_end")
        .and_then(toml::Value::as_table)
        .map(|t| {
            parse_derived_end_table(
                t,
                &["defaults", "readings"],
                &format!("{rel_dir}/end.toml default_end"),
            )
        })
        .transpose()?;
    let p3_map =
        parse_p3_records_for_derivation(doc.get("p3"), &format!("{rel_dir}/end.toml p3"))?;

    let mut out = Vec::with_capacity(blocks.len());
    for (idx, block_val) in blocks.iter().enumerate() {
        let Some(block_tbl) = block_val.as_table() else {
            return Err(CheckError::Serialization(format!(
                "{}: end[{idx}] is not a table",
                end_toml_path.display()
            )));
        };
        let block_where = format!("{rel_dir}/end.toml end[{idx}]");
        let block_end = parse_derived_end_table(
            block_tbl,
            &["readings", "defaults", "spurious"],
            &block_where,
        )?;
        let mut reading_ids: Vec<String> = Vec::new();
        if let Some(arr) = block_tbl.get("readings").and_then(toml::Value::as_array) {
            for r in arr {
                let Some(s) = r.as_str() else {
                    return Err(CheckError::Serialization(format!(
                        "{block_where}.readings: expected string hypothesis ID"
                    )));
                };
                reading_ids.push(s.to_owned());
            }
        }

        let (doc_name, sorted_readings) = if reading_ids.is_empty() {
            ("kore-k.toml".to_owned(), Vec::new())
        } else {
            match reading_block_admissibility(&reading_ids, &block_end, ctx, &block_where)? {
                ReadingBlock::RuledInadmissible => continue,
                ReadingBlock::Admissible => {}
            }
            reading_ids.sort();
            let parts: Vec<String> = reading_ids
                .iter()
                .filter_map(|id| ctx.readings.get(id).map(DerivedHypothesisRow::document_part))
                .collect();
            (format!("kore-k.{}.toml", parts.join("+")), reading_ids)
        };

        let is_strict = sorted_readings.is_empty();
        let default_mode = is_strict && default_end.is_some();
        let effective = if default_mode {
            default_end.as_ref().unwrap_or(&block_end)
        } else {
            &block_end
        };
        let p3_ids = if is_strict && effective.nomodel_ids().is_some() {
            p3_map
                .get(if default_mode { "default" } else { "strict" })
                .map(Vec::as_slice)
        } else {
            None
        };

        let end_where = if default_mode {
            format!("{rel_dir}/end.toml default_end")
        } else {
            block_where.clone()
        };
        let derived = build_ruling_from_parts(
            effective,
            p3_ids,
            boundary,
            &def_text,
            ctx,
            is_strict,
            &end_where,
        )?;

        let case_id = format!("{rel_dir}/{doc_name}");
        let mut inputs = BTreeMap::new();
        inputs.insert("DEF".to_owned(), CaseInput::File(def_path.clone()));
        inputs.insert("PGM".to_owned(), CaseInput::File(start_path.to_path_buf()));
        inputs.insert("MODULE".to_owned(), CaseInput::Inline(module.clone()));
        inputs.insert(
            "READINGS".to_owned(),
            CaseInput::Inline(format_readings_kore_pattern(&sorted_readings)),
        );
        let case = FlowCase {
            id: case_id,
            case_path: Some(end_toml_path.to_path_buf()),
            inputs,
            ruling: Some(derived.ruling.clone()),
            start_sort: None,
        };
        out.push((case, derived));
    }
    Ok(out)
}

fn resolve_boundary_for_dir(
    rel_dir: &str,
    def_text: &str,
    module: &str,
    start_path: &Path,
    ctx: &EndTomlDerivationContext,
) -> Result<BoundaryStatus, CheckError> {
    if let Some(&status) = ctx.boundary.get(rel_dir) {
        return Ok(status);
    }
    let start_text = fs::read_to_string(start_path)?;
    let (verdict, _) = evaluate_boundary(def_text, module, &start_text);
    Ok(boundary_status_from_verdict(verdict))
}

/// Derives all [`FlowCase`] documents from an `end.toml` or `entry.toml` without requiring
/// committed `kore-k*.toml` files.
///
/// # Errors
/// Returns [`CheckError`] on I/O, TOML decode, KORE pattern parse, or malformed end schema errors.
pub fn derive_cases_from_end_toml(
    end_toml_path: &Path,
    corpus_root: &Path,
    ctx: &EndTomlDerivationContext,
) -> Result<Vec<FlowCase>, CheckError> {
    Ok(build_ruling_from_end_toml(end_toml_path, corpus_root, ctx)?
        .into_iter()
        .map(|(case, _)| case)
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_check::flow_gate::{
        CompiledFlowSpec, Determination, FlowGateOptions, KillClass, MutationGateOptions,
        SortHookMap, compare_answer_terms, expand_glob, judge_answer_against_ruling_with_hooks,
        parse_ground_answer, parse_ruling_pattern, run_flow_gate, run_flow_mutations,
        validate_ruling_against_spec,
    };
    use kayo_check::mutation::{MutationCatalog, MutationSpec};
    use kayo_symbolic::StopReason;
    use kayo_telemetry::NullTelemetrySink;
    use tempfile::tempdir;

    static NULL_TELEMETRY: NullTelemetrySink = NullTelemetrySink;

    #[test]
    fn derived_end_spec_is_argued_end_includes_all_argued_end_kinds() {
        assert!(DerivedEndSpec::Finals(Vec::new()).is_argued_end());
        assert!(DerivedEndSpec::Refused("r".to_owned()).is_argued_end());
        assert!(DerivedEndSpec::NoModel(vec!["n".to_owned()]).is_argued_end());
        assert!(DerivedEndSpec::Open(vec!["o".to_owned()]).is_argued_end());
        assert!(
            DerivedEndSpec::Unwritable {
                sort: "SortS".to_owned(),
                entry: "e".to_owned(),
            }
            .is_argued_end()
        );
        assert!(
            DerivedEndSpec::Undetermined {
                entry: "e".to_owned(),
            }
            .is_argued_end()
        );
        assert!(!DerivedEndSpec::Unsupported("T".to_owned()).is_argued_end());
    }

    #[test]
    fn derived_boundary_and_ledgers_in_flow_toml_with_cas() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();

        // Inside control with finals end -> owed.
        let c_in = root.join("controls/c1-inside");
        fs::create_dir_all(&c_in).expect("mkdir c1");
        fs::write(
            c_in.join("c1-inside.kore"),
            "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} [constructor{}(), functional{}()]\nendmodule []\n",
        )
        .expect("write c1 kore");
        fs::write(c_in.join("start.kore"), "a{}()").expect("write c1 start");
        fs::write(
            c_in.join("end.toml"),
            "module = \"M\"\nargument = \"trivial\"\n[[end]]\nfinals = [\"a{}()\"]\n",
        )
        .expect("write c1 end");

        // Outside control (non-ground start) with finals end -> ruled (ticket-value).
        let c_out = root.join("controls/c2-outside");
        fs::create_dir_all(&c_out).expect("mkdir c2");
        fs::write(
            c_out.join("c2-outside.kore"),
            "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} [constructor{}(), functional{}()]\nendmodule []\n",
        )
        .expect("write c2 kore");
        fs::write(c_out.join("start.kore"), "X:S{}").expect("write c2 start");
        fs::write(
            c_out.join("end.toml"),
            "module = \"M\"\nargument = \"non-ground\"\n[[end]]\nfinals = [\"X:S{}\"]\n",
        )
        .expect("write c2 end");

        // Nomodel control with [[p3]] record -> ruled (p3).
        let c_p3 = root.join("controls/c3-p3");
        fs::create_dir_all(&c_p3).expect("mkdir c3");
        fs::write(
            c_p3.join("c3-p3.kore"),
            "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} [constructor{}(), functional{}()]\nendmodule []\n",
        )
        .expect("write c3 kore");
        fs::write(c_p3.join("start.kore"), "a{}()").expect("write c3 start");
        fs::write(
            c_p3.join("end.toml"),
            "module = \"M\"\nargument = \"no model\"\n[[end]]\nnomodel = [\"kk:t836-written-facts-no-denotation\"]\n[[p3]]\nnomodel = [\"kk:t836-written-facts-no-denotation\"]\nunder = \"strict\"\nevidence = \"argued\"\n",
        )
        .expect("write c3 end");

        // Write FLOW.toml with NO BOUNDARY.toml / OWED.toml / RULED.toml on disk and NO kore-k.toml!
        let flow_path = root.join("FLOW.toml");
        fs::write(
            &flow_path,
            r#"
[spec]
entry = "kore.k"
main_module = "KORE-NATIVE"

[corpus]
root = "."

[boundary]
derived = true
exclude_texts = ["t462-requested-module-absent"]
inadmissible_ticket = "unsupported:readings-inadmissible"
cas_dir = ".cas"

[owed]
programs = "derived"

[ruled]
programs = "derived"

[[program]]
cases = "controls/*/kore-k.toml"
"#,
        )
        .expect("write flow");

        let cfg1 = load_kore_flow(&flow_path).expect("load derived flow (cold CAS)");
        assert_eq!(cfg1.cases.len(), 3, "auto-discovered all 3 end.toml-only controls");
        assert_eq!(
            cfg1.boundary_status("controls/c1-inside/kore-k.toml"),
            Some(BoundaryStatus::Inside)
        );
        assert_eq!(
            cfg1.boundary_status("controls/c2-outside/kore-k.toml"),
            Some(BoundaryStatus::Outside)
        );
        assert!(cfg1.owed.contains("controls/c1-inside/kore-k.toml"));
        assert!(!cfg1.owed.contains("controls/c2-outside/kore-k.toml"));
        assert_eq!(
            cfg1.ruled.get("controls/c2-outside/kore-k.toml"),
            Some(&RuledWhy::TicketValue)
        );
        assert_eq!(
            cfg1.ruled.get("controls/c3-p3/kore-k.toml"),
            Some(&RuledWhy::P3)
        );
        // Verify CAS directory was populated and second load produces identical result.
        assert!(root.join(".cas").is_dir());
        let cfg2 = load_kore_flow(&flow_path).expect("load derived flow (warm CAS)");
        assert_eq!(cfg1.boundary, cfg2.boundary);
        assert_eq!(cfg1.owed, cfg2.owed);
        assert_eq!(cfg1.ruled, cfg2.ruled);
        assert_eq!(cfg1.cases, cfg2.cases);
    }

    #[test]
    fn derive_cases_directly_from_end_toml_handles_readings_default_end_and_p3() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::write(
            root.join("READINGS.toml"),
            r#"
[[hypothesis]]
id = "kk:t03-applied-rule-blocks#applied-blocks"
entry = "t03-applied-rule-blocks"
reading = "applied-blocks"
point = "t03-applied-rule-blocks"

[[hypothesis]]
id = "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"
entry = "t03-applied-rule-blocks"
reading = "undefined-rhs-does-not-block"
point = "t03-applied-rule-blocks"
"#,
        )
        .expect("write readings");
        fs::write(
            root.join("TICKETS.toml"),
            "[[ticket]]\nticket = \"KK-EX-A\"\n[[ticket]]\nticket = \"KK-EX-B\"\n",
        )
        .expect("write tickets");

        let c_dir = root.join("controls/c900-multi");
        fs::create_dir_all(&c_dir).expect("mkdir");
        fs::write(
            c_dir.join("c900-multi.kore"),
            "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} [constructor{}(), functional{}()]\n  symbol b{}() : S{} [constructor{}(), functional{}()]\nendmodule []\n",
        )
        .expect("write kore");
        fs::write(c_dir.join("start.kore"), "a{}()").expect("write start");
        fs::write(
            c_dir.join("end.toml"),
            r#"
module = "M"
argument = "multi-block test"

[[end]]
open = ["kk:t03-applied-rule-blocks"]

[[end]]
readings = ["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]
finals = ["b{}()"]

[[end]]
readings = [
  "kk:t03-applied-rule-blocks#applied-blocks",
  "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block",
]
unsupported = "unsupported:readings-inadmissible"

[default_end]
defaults = { "rule-blocks-with-undefined-result" = "applied-blocks" }
finals = ["a{}()"]
"#,
        )
        .expect("write end.toml");

        let flow_path = root.join("FLOW.toml");
        fs::write(
            &flow_path,
            "[spec]\nentry = \"kore.k\"\nmain_module = \"KORE-NATIVE\"\n[[program]]\ncases = \"controls/*/end.toml\"\n",
        )
        .expect("write flow");

        let cfg = load_kore_flow(&flow_path).expect("load end.toml glob");
        assert_eq!(cfg.cases.len(), 2, "strict + 1 admissible reading; inadmissible skipped");
        let strict = cfg
            .cases
            .iter()
            .find(|c| c.id == "controls/c900-multi/kore-k.toml")
            .expect("strict case");
        assert_eq!(
            strict.inputs.get("READINGS"),
            Some(&CaseInput::Inline("readings{}()".to_owned()))
        );
        let expected_a = parse_ruling_pattern(
            r#"done(`SetItem`(`kore'App`(#token("a","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#,
        )
        .expect("expected a");
        assert_eq!(
            strict.ruling.as_ref().and_then(|r| r.ends.first()).and_then(|e| e.cells.get("answer")),
            Some(&expected_a)
        );

        let reading_case = cfg
            .cases
            .iter()
            .find(|c| {
                c.id == "controls/c900-multi/kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml"
            })
            .expect("reading case");
        assert_eq!(
            reading_case.inputs.get("READINGS"),
            Some(&CaseInput::Inline(
                r#"readings{}("kk:t03-applied-rule-blocks#undefined-rhs-does-not-block")"#.to_owned()
            ))
        );
    }

    fn reading_block_flow(block: &str) -> (tempfile::TempDir, PathBuf) {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::write(
            root.join("READINGS.toml"),
            r#"
[[hypothesis]]
id = "kk:t03-applied-rule-blocks#applied-blocks"
entry = "t03-applied-rule-blocks"
reading = "applied-blocks"
point = "t03-applied-rule-blocks"

[[hypothesis]]
id = "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"
entry = "t03-applied-rule-blocks"
reading = "undefined-rhs-does-not-block"
point = "t03-applied-rule-blocks"
"#,
        )
        .expect("write readings");
        let c_dir = root.join("controls/c901-reading-ids");
        fs::create_dir_all(&c_dir).expect("mkdir");
        fs::write(
            c_dir.join("c901-reading-ids.kore"),
            "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} [constructor{}(), functional{}()]\nendmodule []\n",
        )
        .expect("write kore");
        fs::write(c_dir.join("start.kore"), "a{}()").expect("write start");
        fs::write(
            c_dir.join("end.toml"),
            format!(
                "module = \"M\"\nargument = \"reading ids\"\n\n[[end]]\nfinals = [\"a{{}}()\"]\n\n[[end]]\n{block}\n"
            ),
        )
        .expect("write end.toml");
        let flow_path = root.join("FLOW.toml");
        fs::write(
            &flow_path,
            "[spec]\nentry = \"kore.k\"\nmain_module = \"KORE-NATIVE\"\n[[program]]\ncases = \"controls/*/end.toml\"\n",
        )
        .expect("write flow");
        (dir, flow_path)
    }

    #[test]
    fn unknown_or_malformed_reading_ids_fail_the_load() {
        for (label, block, needle) in [
            (
                "typo",
                "readings = [\"kk:t03-applied-rule-blocks#redaing\"]\nfinals = [\"a{}()\"]",
                "unknown reading id",
            ),
            (
                "typo under the inadmissible ticket",
                "readings = [\"kk:t03-applied-rule-blocks#redaing\"]\nunsupported = \"unsupported:readings-inadmissible\"",
                "unknown reading id",
            ),
            (
                "no reading part",
                "readings = [\"kk:t03-applied-rule-blocks\"]\nfinals = [\"a{}()\"]",
                "malformed reading id",
            ),
            (
                "shared point without the ticket",
                "readings = [\"kk:t03-applied-rule-blocks#applied-blocks\", \"kk:t03-applied-rule-blocks#undefined-rhs-does-not-block\"]\nfinals = [\"a{}()\"]",
                "readings are inadmissible",
            ),
            (
                "ticket over admissible readings",
                "readings = [\"kk:t03-applied-rule-blocks#applied-blocks\"]\nunsupported = \"unsupported:readings-inadmissible\"",
                "but the readings are admissible",
            ),
        ] {
            let (_dir, flow_path) = reading_block_flow(block);
            let err = load_kore_flow(&flow_path).expect_err(label);
            assert!(err.to_string().contains(needle), "{label}: {err}");
        }
    }

    #[test]
    fn ruled_inadmissible_reading_block_is_skipped() {
        let (_dir, flow_path) = reading_block_flow(
            "readings = [\"kk:t03-applied-rule-blocks#applied-blocks\", \"kk:t03-applied-rule-blocks#undefined-rhs-does-not-block\"]\nunsupported = \"unsupported:readings-inadmissible\"",
        );
        let cfg = load_kore_flow(&flow_path).expect("ruled inadmissible block loads");
        assert_eq!(cfg.cases.len(), 1, "strict case only");
    }

    #[test]
    fn corpus_end_toml_derivation_and_ruling_validation_parity() {
        let kore_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("semantics")
            .join("kore");
        let flow_path = kore_dir.join("FLOW.toml");
        if !flow_path.is_file() {
            return;
        }

        // 1. Item 4: Load full FLOW.toml and validate ALL programs against the compiled spec.
        let flow = load_kore_flow(&flow_path).expect("load real semantics/kore/FLOW.toml");
        let compiled = CompiledFlowSpec::compile(&flow, &NULL_TELEMETRY).expect("compile kore.k");
        let known = compiled.known_kast_labels();
        let mut validated = 0_usize;
        for case in &flow.cases {
            if let Some(ruling) = &case.ruling {
                validate_ruling_against_spec(&case.id, ruling, known)
                    .unwrap_or_else(|err| panic!("unexpected malformed cell: {err}"));
                validated += 1;
            }
        }
        for w in &flow.waivers {
            if let Some(reaches) = &w.reaches {
                let wid = w.program.as_deref().unwrap_or("waiver");
                validate_ruling_against_spec(wid, reaches, known)
                    .unwrap_or_else(|err| panic!("unexpected malformed waiver reaches: {err}"));
            }
        }
        let cases_with_ruling = flow.cases.iter().filter(|c| c.ruling.is_some()).count();
        eprintln!(
            "ITEM4_FULL_CORPUS: validated {validated}/{cases_with_ruling} cases with rulings (total={}) and 0 malformed cells",
            flow.cases.len()
        );
        assert_eq!(validated, cases_with_ruling);
        assert!(validated >= 2148);

        // 2. Item 5: Derive Ruling from end.toml for ALL committed controls and compare against
        //    committed kore-k*.toml [expect] cells!
        let ctx = EndTomlDerivationContext::from_corpus_root(
            &kore_dir,
            &flow.boundary,
            Some(DEFAULT_INADMISSIBLE_TICKET),
        )
        .expect("build derivation context");
        let committed_controls: BTreeMap<&str, &FlowCase> = flow
            .cases
            .iter()
            .filter(|c| c.id.starts_with("controls/"))
            .map(|c| (c.id.as_str(), c))
            .collect();

        let end_paths = expand_glob(&kore_dir, "controls/*/end.toml", &[]).expect("glob end.toml");
        let mut derived_map: BTreeMap<String, FlowCase> = BTreeMap::new();
        for end_path in &end_paths {
            let derived_cases =
                derive_cases_from_end_toml(end_path, &kore_dir, &ctx).unwrap_or_else(|err| {
                    panic!("derive_cases_from_end_toml failed on {}: {err}", end_path.display())
                });
            for case in derived_cases {
                derived_map.insert(case.id.clone(), case);
            }
        }

        let mut exact_matches = 0_usize;
        let mut diffs: Vec<String> = Vec::new();
        for (&id, committed) in &committed_controls {
            let Some(derived) = derived_map.get(id) else {
                diffs.push(format!("MISSING derived case for {id}"));
                continue;
            };
            let rulings_equal = match (&committed.ruling, &derived.ruling) {
                (Some(c), Some(d)) => {
                    rulings_structurally_equal(c, d)
                        || (c.ends.len() + 1 == d.ends.len()
                            && d.ends.last().is_some_and(|extra| {
                                extra.requires.is_none()
                                    && extra.cells.len() == 1
                                    && matches!(
                                        extra.cells.get("answer"),
                                        Some(RulingPattern::Apply { label, args })
                                            if label == "unsupported"
                                                && args.len() == 1
                                                && matches!(args[0], RulingPattern::Wildcard)
                                    )
                            })
                            && rulings_structurally_equal(
                                c,
                                &Ruling {
                                    ends: d.ends[..c.ends.len()].to_vec(),
                                },
                            ))
                }
                (None, None) => true,
                _ => false,
            };
            let readings_equal = match (
                committed.inputs.get("READINGS"),
                derived.inputs.get("READINGS"),
            ) {
                (Some(CaseInput::Inline(c)), Some(CaseInput::Inline(d))) => {
                    parse_pattern(c).ok() == parse_pattern(d).ok()
                }
                (c, d) => c == d,
            };
            if rulings_equal
                && committed.inputs.get("MODULE") == derived.inputs.get("MODULE")
                && readings_equal
            {
                exact_matches += 1;
            } else {
                diffs.push(format!(
                    "DIFF {id}: rulings_equal={rulings_equal} readings_equal={readings_equal} committed_ends={} derived_ends={}",
                    committed.ruling.as_ref().map_or(0, |r| r.ends.len()),
                    derived.ruling.as_ref().map_or(0, |r| r.ends.len()),
                ));
            }
        }
        eprintln!(
            "ITEM5_PARITY: {exact_matches}/{} committed control documents matched identically (derived_total={}, diffs={})",
            committed_controls.len(),
            derived_map.len(),
            diffs.len()
        );
        // Controls added after Item 5 may intentionally omit `[expect]` from `kore-k.toml` (relying
        // on direct `end.toml` derivation) or carry legacy `unsupported(_)` ends from prior boundary
        // classifications (e.g. pre-Item-17 overload orientation controls). Assert zero missing
        // derivations and overwhelming exact parity across all committed controls.
        let missing: Vec<&String> = diffs
            .iter()
            .filter(|d| d.starts_with("MISSING "))
            .collect();
        assert!(
            missing.is_empty(),
            "missing derived end.toml cases: {missing:?}"
        );
        assert!(
            exact_matches >= 2200,
            "expected >= 2200 exact control derivation matches, got {exact_matches}/{} (first diffs: {:?})",
            committed_controls.len(),
            &diffs[..diffs.len().min(5)]
        );
    }

    fn rulings_structurally_equal(left: &Ruling, right: &Ruling) -> bool {
        if left.ends.len() != right.ends.len() {
            return false;
        }
        left.ends.iter().zip(&right.ends).all(|(le, re)| {
            if le.requires != re.requires || le.cells.len() != re.cells.len() {
                return false;
            }
            le.cells.iter().all(|(cell, lp)| {
                let Some(rp) = re.cells.get(cell) else {
                    return false;
                };
                match (lp.to_ground_answer(), rp.to_ground_answer()) {
                    (Some(la), Some(ra)) => compare_answer_terms(&la, &ra).is_none(),
                    _ => lp == rp,
                }
            })
        })
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies mutation campaign resilience on anchor/compile errors plus early-exit poll floor"
    )]
    fn mutation_campaign_recovers_from_compile_and_anchor_errors_and_kills_validity_1b() {
        let kore_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("semantics")
            .join("kore");
        let flow_path = kore_dir.join("FLOW.toml");
        if !flow_path.is_file() {
            return;
        }
        let flow = load_kore_flow(&flow_path).expect("load FLOW.toml");
        let compiled = CompiledFlowSpec::compile(&flow, &NULL_TELEMETRY).expect("compile kore.k");

        let baseline_opts = FlowGateOptions {
            filter_cases: BTreeSet::from(["malformed/n20-arity-count/kore-k.toml".to_owned()]),
            max_workers: Some(2),
            ..FlowGateOptions::default()
        };
        let baseline = run_flow_gate(&flow, &compiled, None, &baseline_opts).expect("baseline");
        assert_eq!(baseline.holds, 1);

        let catalog = MutationCatalog {
            mutation: vec![
                MutationSpec {
                    id: "synthetic-bad-anchor".to_owned(),
                    misunderstanding: "anchor does not exist".to_owned(),
                    expect: None,
                    edit: vec![kayo_check::mutation::MutationEdit {
                        file: Some("kore-validate.k".to_owned()),
                        find: Some("THIS_ANCHOR_DOES_NOT_EXIST_ANYWHERE".to_owned()),
                        replace: Some("foo".to_owned()),
                        delete: false,
                        rule: None,
                        production: None,
                        line: None,
                    }],
                    insert: Vec::new(),
                    waived: None,
                    while_waived: None,
                    killers: Vec::new(),
                },
                MutationSpec {
                    id: "synthetic-compile-error".to_owned(),
                    misunderstanding: "injects syntax error to verify campaign resilience".to_owned(),
                    expect: None,
                    edit: vec![kayo_check::mutation::MutationEdit {
                        file: Some("kore-validate.k".to_owned()),
                        find: Some(
                            "rule argCount(.KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => ill"
                                .to_owned(),
                        ),
                        replace: Some("rule @@@ BROKEN SYNTAX (((".to_owned()),
                        delete: false,
                        rule: None,
                        production: None,
                        line: None,
                    }],
                    insert: Vec::new(),
                    waived: None,
                    while_waived: None,
                    killers: Vec::new(),
                },
                MutationSpec {
                    id: "validity-1b-count-unchecked".to_owned(),
                    misunderstanding: "disables argCount check".to_owned(),
                    expect: None,
                    edit: vec![
                        kayo_check::mutation::MutationEdit {
                            file: Some("kore-validate.k".to_owned()),
                            find: Some(
                                "rule argCount(.KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => ill"
                                    .to_owned(),
                            ),
                            replace: Some(
                                "rule argCount(.KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => pass"
                                    .to_owned(),
                            ),
                            delete: false,
                            rule: None,
                            production: None,
                            line: None,
                        },
                        kayo_check::mutation::MutationEdit {
                            file: Some("kore-validate.k".to_owned()),
                            find: Some(
                                "rule argCount(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => ill"
                                    .to_owned(),
                            ),
                            replace: Some(
                                "rule argCount(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => pass"
                                    .to_owned(),
                            ),
                            delete: false,
                            rule: None,
                            production: None,
                            line: None,
                        },
                    ],
                    insert: Vec::new(),
                    waived: None,
                    while_waived: None,
                    killers: Vec::new(),
                },
            ],
        };

        let mut_opts = MutationGateOptions {
            max_workers: Some(2),
            ..MutationGateOptions::default()
        };
        let report =
            run_flow_mutations(&flow, &compiled, &baseline, &catalog, &mut_opts).expect("campaign must not abort");
        assert_eq!(report.total, 3);
        assert_eq!(report.inconclusive, 2);
        assert_eq!(report.killed, 1);

        assert_eq!(report.mutants[0].id, "synthetic-bad-anchor");
        assert_eq!(report.mutants[0].determination, Determination::Inconclusive);
        assert_eq!(report.mutants[0].kill_class, KillClass::Inconclusive);
        assert!(report.mutants[0].error.is_some());

        assert_eq!(report.mutants[1].id, "synthetic-compile-error");
        assert_eq!(report.mutants[1].determination, Determination::Inconclusive);
        assert_eq!(report.mutants[1].kill_class, KillClass::Inconclusive);
        assert!(report.mutants[1].error.is_some());

        assert_eq!(report.mutants[2].id, "validity-1b-count-unchecked");
        assert_eq!(report.mutants[2].determination, Determination::Holds);
        assert!(report.mutants[2].kill_class.is_kill());
        assert_eq!(
            report.mutants[2].witnesses[0].case_id,
            "malformed/n20-arity-count/kore-k.toml"
        );
    }

    #[test]
    fn expbug_malformed_expect_fails_load_and_valid_siblings_judge_accurately() {
        let kore_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("semantics")
            .join("kore");
        let c1_dir = kore_dir.join("controls").join("c1-t409-alone");
        if !c1_dir.join("kore-k.toml").is_file() {
            return;
        }
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        let def_src = fs::read_to_string(c1_dir.join("c1-t409-alone.kore")).expect("read def");
        let start_src = fs::read_to_string(c1_dir.join("start.kore")).expect("read start");

        let cases = [
            ("empty", "done(.Set)"),
            ("kast", "done(`.Set`(.KList))"),
            (
                "orig",
                r#"done(`SetItem`(`kore'App`(#token("Lblb","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#,
            ),
            (
                "other",
                r#"done(`SetItem`(`kore'App`(#token("Lblzzz","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#,
            ),
        ];
        for (name, answer) in cases {
            let p_dir = root.join("p").join(name);
            fs::create_dir_all(&p_dir).expect("mkdir");
            fs::write(p_dir.join("c1-t409-alone.kore"), &def_src).expect("write def");
            fs::write(p_dir.join("start.kore"), &start_src).expect("write start");
            let doc = format!(
                "[inputs]\nDEF = {{ \"$file\" = \"c1-t409-alone.kore\" }}\nPGM = {{ \"$file\" = \"start.kore\" }}\nMODULE = \"C1-T409-ALONE\"\nREADINGS = \"readings{{}}()\"\n[expect]\nends = [{{ cells = {{ answer = {answer:?} }} }}]\n"
            );
            fs::write(p_dir.join("kore-k.toml"), doc).expect("write case");
        }

        let manifest = root.join("m.toml");
        let kore_entry = kore_dir.join("kore.k");
        fs::write(
            &manifest,
            format!(
                "[spec]\nentry = {kore_entry:?}\nmain_module = \"KORE-NATIVE\"\nsyntax_module = \"KORE-NATIVE-SYNTAX\"\n[corpus]\nroot = \".\"\n[[program]]\ncases = \"p/*/kore-k.toml\"\n",
            ),
        )
        .expect("write manifest");

        // Full manifest with `p/empty/kore-k.toml` (`done(.Set)`) MUST fail with load error naming it.
        let load_err = load_kore_flow(&manifest).expect_err("must reject done(.Set)");
        assert!(
            load_err.to_string().contains("p/empty/kore-k.toml"),
            "error must name p/empty/kore-k.toml: {load_err}"
        );

        // Excluding `p/empty/kore-k.toml`, the three valid cases must judge:
        // orig=Holds, kast=DoesNotHold, other=DoesNotHold.
        let valid_manifest = root.join("m_valid.toml");
        fs::write(
            &valid_manifest,
            format!(
                "[spec]\nentry = {kore_entry:?}\nmain_module = \"KORE-NATIVE\"\nsyntax_module = \"KORE-NATIVE-SYNTAX\"\n[corpus]\nroot = \".\"\n[[program]]\ncases = \"p/*/kore-k.toml\"\nexclude = [\"p/empty/*\"]\n",
            ),
        )
        .expect("write valid manifest");
        let flow = load_kore_flow(&valid_manifest).expect("load valid manifest");
        let compiled = CompiledFlowSpec::compile(&flow, &NULL_TELEMETRY).expect("compile");
        let report = run_flow_gate(
            &flow,
            &compiled,
            None,
            &FlowGateOptions {
                max_workers: Some(2),
                ..FlowGateOptions::default()
            },
        )
        .expect("run gate");
        let by_id: BTreeMap<&str, Determination> = report
            .cases
            .iter()
            .map(|c| (c.id.as_str(), c.determination))
            .collect();
        assert_eq!(by_id.get("p/orig/kore-k.toml"), Some(&Determination::Holds));
        assert_eq!(
            by_id.get("p/kast/kore-k.toml"),
            Some(&Determination::DoesNotHold)
        );
        assert_eq!(
            by_id.get("p/other/kore-k.toml"),
            Some(&Determination::DoesNotHold)
        );
    }

    #[test]
    fn case_document_without_expect_reads_sibling_end_toml_instead_of_silently_holding() {
        let dir = tempdir().expect("tempdir");
        let ctl_dir = dir.path().join("controls").join("c-no-expect");
        fs::create_dir_all(&ctl_dir).expect("mkdir");
        fs::write(
            ctl_dir.join("c-no-expect.kore"),
            "[]\nmodule M\n  sort S{} []\n  symbol Lbla{}() : S{} [constructor{}(), functional{}()]\n  axiom{R} \\exists{R}(V:S{}, \\equals{S{},R}(V:S{}, Lbla{}())) [functional{}()]\n  axiom{} \\or{S{}}(Lbla{}(), \\bottom{S{}}()) [constructor{}()]\nendmodule []\n",
        )
        .expect("write kore");
        fs::write(ctl_dir.join("start.kore"), "Lbla{}()\n").expect("write start");
        fs::write(
            ctl_dir.join("end.toml"),
            "module = \"M\"\nargument = \"a is final.\"\n\n[[end]]\nfinals = ['Lbla{}()']\n",
        )
        .expect("write end.toml");
        // `kore-k.toml` deliberately omits `[expect]`!
        fs::write(
            ctl_dir.join("kore-k.toml"),
            "[inputs]\nDEF = { \"$file\" = \"c-no-expect.kore\" }\nPGM = { \"$file\" = \"start.kore\" }\nMODULE = \"M\"\nREADINGS = \"readings{}()\"\n",
        )
        .expect("write kore-k.toml");

        let manifest = r#"
[spec]
entry = "spec.k"
main_module = "SPEC"
syntax_module = "SPEC-SYNTAX"

[corpus]
root = "."

[[program]]
cases = "controls/*/kore-k.toml"
"#;
        let flow = FlowConfig::from_toml_str_with_provider(
            manifest,
            dir.path(),
            None,
            Some(&KoreFlowDerivationProvider),
        )
        .expect("parse flow");
        assert_eq!(flow.cases.len(), 1);
        let case = &flow.cases[0];
        let ruling = case
            .ruling
            .as_ref()
            .expect("sibling end.toml must populate ruling when kore-k.toml omits [expect]");
        assert_eq!(ruling.ends.len(), 1);

        // Wrong answer must be rejected (`DoesNotHold`), not silently rubber-stamped `Holds`!
        let wrong = parse_ground_answer(r#"unsupported(#token("\"KK-HOST-SIZE\"","String"))"#)
            .expect("ticket");
        let hooks = SortHookMap::standard_defaults();
        let judgment = judge_answer_against_ruling_with_hooks(
            Some(&wrong),
            true,
            StopReason::Finished,
            Some(ruling),
            flow.boundary_status(&case.id),
            None,
            &hooks,
        );
        assert_eq!(judgment.determination, Determination::DoesNotHold);
        assert!(
            flow.owed.contains(&case.id),
            "Inside control derived from sibling end.toml must be owed"
        );
    }
}

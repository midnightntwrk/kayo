#![forbid(unsafe_code)]
//! First-principles live specification and mutation gate engine over `FLOW.toml`,
//! `LEGACY-FLOW.toml`, and `kayo.toml` manifests.
//!
//! Uses Sebastien's vocabulary from `terminology.toml`:
//! [`Determination`], [`Subject`], [`FlowProjection`], [`Ruling`], [`Relation`], [`Waiver`],
//! [`KillClass`], and [`Obligation`].

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::BuildHasher;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use kayo_cas_core::fs::CacheMode;
use kayo_hooks::{FloatLiteral, MIntValue, SmallInt};
use kayo_kore::{
    ALL_KORE_SYNTAX_SYMBOLS, ContentDigest, Definition, KastBridgeError, KastTerm, LiteralEncoding,
    Pattern, Sentence, decode_kore_label, digest_bytes, kast_to_pattern, parse_definition,
    parse_definition_to_kast, parse_pattern_to_kast, quote_as, quote_str, unquote, unquote_as,
};
use kayo_symbolic::native::externalize::term_to_kore_pattern;
use kayo_symbolic::native::native_engine::{
    internalize_kore_definition, overlay_kore_definition_rules,
};
use kayo_symbolic::native::predicate::PatternState;
use kayo_symbolic::native::prune::{
    DependencyTrace, SymbolAccessRecording, TheoryEditSummary, decide_prune,
};
use kayo_symbolic::native::rewrite::{NativeTheory, RewriteEngine};
use kayo_symbolic::native::smt::{
    DEFAULT_SMT_CACHE_CAPACITY, SmtSatResult, SmtSolverFactory, SmtSolverSession, ValidityDecider,
};
use kayo_symbolic::native::symbol::{SortId, Symbol, SymbolTable};
use kayo_symbolic::native::term::{Term, TermKind, cmp_term};
use kayo_symbolic::native::{
    ResolvedZ3, SubprocessSmtConfig, SubprocessSmtFactory, resolved_z3,
};
use kayo_symbolic::{
    ConsultedBucket, CoverageConfig, ExecutionBudget, PollProfile, ReadingPolicy, SmtMode,
    StopReason,
};
use kayo_telemetry::{NullTelemetrySink, TelemetrySink};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::cas::{ArtifactKind, CasStore, StoreError, current_exe_digest};
use crate::frontend::{
    KBubbleKind, KCompileRequest, KFrontend, KPatchOutcome, KRuleBubble, KRulePatch, KSource,
    KSourceSet, KSyntaxParser, KWorkspace, RustKFrontend, SYNTAX_FALLBACK_UNAVAILABLE,
};
use crate::lockfile::HintsFile;
use crate::model::{CaseId, CheckError};
use crate::mutation::{MutationCatalog, MutationExpectation, MutationSpec};

/// Default RAM headroom kept free when sizing parallel worker threads (20 GiB).
pub const DEFAULT_RESERVE_RAM_GIB: u64 = 20;

/// Default estimated resident memory per live evaluation worker (512 MiB).
pub const DEFAULT_PER_WORKER_MIB: u64 = 512;

/// Default mutant work budget multiplier relative to baseline polls when omitted in `[budget]`.
pub const DEFAULT_WORK_FACTOR: u64 = 5;

const FLOW_RUN_KEY_DOMAIN: &[u8] = b"kayo-check:v2:flow-gate-case-run\0";
const FLOW_INPUTS_DIGEST_DOMAIN: &[u8] = b"kayo-check:v1:flow-gate-case-inputs\0";
const FLOW_CACHE_NAMESPACE: &str = "flow-gate";
const FLOW_CACHE_SCHEMA_VERSION: u32 = 7;

static NULL_TELEMETRY: NullTelemetrySink = NullTelemetrySink;

// -------------------------------------------------------------------------------------------------
// Core vocabulary (terminology.toml) — unified in `kayo-verify`
// -------------------------------------------------------------------------------------------------

pub use kayo_verify::{
    BoundaryStatus, Determination, FlowProjection, KillClass, MutantKillClass, Obligation,
    ObligationOutcome,
    Relation, RuledWhy, Subject, VerifyLedger, WaiverKind,
};

/// Recorded, reasoned acceptance of one determination (`[[waiver]]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Waiver {
    /// Whether this waiver covers an expectation or a mutation.
    pub kind: WaiverKind,
    /// Target case identifier (for expectation waivers).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub program: Option<String>,
    /// Target mutation identifier (for mutation waivers).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mutation: Option<String>,
    /// What the specification reaches today, parsed structurally as a [`Ruling`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reaches: Option<Ruling>,
    /// Catalogue citation justifying the waiver.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cites: Option<String>,
    /// Tracking ticket identifier.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ticket: Option<String>,
    /// Human-authored rationale.
    pub reason: String,
    /// Optional linked expectation waiver identifier.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub while_waived: Option<String>,
}

/// Semantic kind of a `kore.k` `<answer>` cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AnswerKind {
    /// `done(Fs)` — set of final patterns.
    Finals,
    /// `nomodel(Ids)` — theory has no model.
    Nomodel,
    /// `unsupported(T)` — incomplete ticket answer.
    Ticket,
    /// `open(Ids)` — open catalogue point.
    OpenPoint,
    /// `refused(Id)` — invalid KORE text refusal.
    Refused,
    /// `unwritable(S, E)` — value not writable in the signature.
    Unwritable,
    /// `undetermined(E)` — models disagree on finals.
    Undetermined,
    /// Rewrite finished (`StopReason::Finished`) with a missing or non-answer `<answer>` cell.
    Stuck,
    /// Engine halted before finishing (`PollLimit`, `StepLimit`, `DeadlineExceeded`,
    /// `OpenReading`, `HostRefused`, `MemoryLimit`) without producing a declared answer.
    Halted,
}

impl AnswerKind {
    /// Returns `true` for declared finished ends (`done`, `nomodel`, `open`, `unwritable`, `undetermined`).
    #[must_use]
    pub const fn is_finished(self) -> bool {
        matches!(
            self,
            Self::Finals | Self::Nomodel | Self::OpenPoint | Self::Unwritable | Self::Undetermined
        )
    }

    /// Returns `true` for incomplete ticket ends (`unsupported(_)`).
    #[must_use]
    pub const fn is_ticket(self) -> bool {
        matches!(self, Self::Ticket)
    }
}

fn answer_kind_for_stop(actual: Option<&AnswerTerm>, stop_reason: StopReason) -> AnswerKind {
    let raw = actual.map_or(AnswerKind::Stuck, AnswerTerm::answer_kind);
    if stop_reason != StopReason::Finished && raw == AnswerKind::Stuck {
        AnswerKind::Halted
    } else {
        raw
    }
}

// -------------------------------------------------------------------------------------------------
// RAM- and CPU-aware worker sizing
// -------------------------------------------------------------------------------------------------

pub use kayo_process::env_config::KAYO_WORKERS_ENV;

/// Parses `MemAvailable` (in MiB) from Linux `/proc/meminfo` text.
#[must_use]
pub fn parse_proc_meminfo_available_mib(contents: &str) -> Option<u64> {
    for line in contents.lines() {
        if let Some(rest) = line.strip_prefix("MemAvailable:") {
            let kib_str = rest.split_whitespace().next()?;
            let kib: u64 = kib_str.parse().ok()?;
            return Some(kib / 1024);
        }
    }
    None
}

/// Reads currently available physical RAM in MiB from `/proc/meminfo` on Linux.
#[must_use]
pub fn read_linux_mem_available_mib() -> Option<u64> {
    let contents = fs::read_to_string("/proc/meminfo").ok()?;
    parse_proc_meminfo_available_mib(&contents)
}

/// Computes a safe parallel worker count keeping `reserve_ram_gib` free, never returning zero
/// and never exceeding `max_parallelism`.
#[must_use]
pub fn compute_worker_count(
    mem_available_mib: u64,
    reserve_ram_gib: u64,
    per_worker_mib: u64,
    max_parallelism: usize,
) -> usize {
    let cap = max_parallelism.max(1);
    let reserve_mib = reserve_ram_gib.saturating_mul(1024);
    let usable_mib = mem_available_mib.saturating_sub(reserve_mib);
    let per_worker = per_worker_mib.max(1);
    let by_ram = usize::try_from(usable_mib / per_worker).unwrap_or(usize::MAX);
    by_ram.clamp(1, cap)
}

/// Sizes parallel worker count from live host free RAM, always keeping `reserve_ram_gib` free
/// and capping at the host's available CPU count (minimum 1).
///
/// Falls back gracefully to half of logical CPUs (minimum 1) on platforms without `/proc/meminfo`.
#[must_use]
pub fn available_worker_count(reserve_ram_gib: u64, per_worker_mib: u64) -> usize {
    let max_parallelism = std::thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get);
    read_linux_mem_available_mib().map_or_else(
        || (max_parallelism / 2).max(1),
        |avail_mib| compute_worker_count(avail_mib, reserve_ram_gib, per_worker_mib, max_parallelism),
    )
}

/// Resolves the effective parallel worker count from explicit CLI/option override, environment
/// variable (`KAYO_WORKERS`), free RAM headroom, and available CPU count.
///
/// Precedence:
/// 1. `explicit_workers` (`--workers N`), rejecting `0`.
/// 2. `env_workers` (`KAYO_WORKERS`), rejecting `0` or non-integer values (ignoring empty string).
/// 3. `min(ram_workers, cpu_count).max(1)` (or `(cpu_count / 2).max(1)` when `mem_available_mib`
///    is unavailable).
///
/// # Errors
/// Returns [`CheckError::Serialization`] if `explicit_workers` is `Some(0)` or `env_workers` is
/// not a positive integer (`>= 1`).
pub fn resolve_worker_count_from_inputs(
    explicit_workers: Option<usize>,
    env_workers: Option<&str>,
    mem_available_mib: Option<u64>,
    reserve_ram_gib: u64,
    per_worker_mib: u64,
    cpu_count: usize,
) -> Result<usize, CheckError> {
    if let Some(workers) = explicit_workers {
        if workers == 0 {
            return Err(CheckError::Serialization(
                "invalid `--workers` value `0`: expected a positive integer >= 1".to_owned(),
            ));
        }
        return Ok(workers);
    }

    if let Some(raw) = env_workers {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let parsed = trimmed.parse::<usize>().map_err(|_| {
                CheckError::Serialization(format!(
                    "invalid {KAYO_WORKERS_ENV} value `{raw}`: expected a positive integer >= 1"
                ))
            })?;
            if parsed == 0 {
                return Err(CheckError::Serialization(format!(
                    "invalid {KAYO_WORKERS_ENV} value `{raw}`: expected a positive integer >= 1"
                )));
            }
            return Ok(parsed);
        }
    }

    let cap = cpu_count.max(1);
    Ok(mem_available_mib.map_or_else(
        || (cap / 2).max(1),
        |avail_mib| compute_worker_count(avail_mib, reserve_ram_gib, per_worker_mib, cap),
    ))
}

/// Resolves the effective parallel worker count using live host CPU count, `/proc/meminfo`,
/// and the `KAYO_WORKERS` environment variable.
///
/// Precedence: `explicit_workers` > `KAYO_WORKERS` > `min(ram_workers, cpu_count).max(1)`.
///
/// # Errors
/// Returns [`CheckError::Serialization`] if `explicit_workers` is `Some(0)` or `KAYO_WORKERS` is
/// set to `0` or an invalid integer.
pub fn resolve_worker_count(
    explicit_workers: Option<usize>,
    reserve_ram_gib: u64,
    per_worker_mib: u64,
) -> Result<usize, CheckError> {
    let env_val = if explicit_workers.is_none() {
        kayo_process::env_config::workers()
    } else {
        None
    };
    let cpu_count = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
    resolve_worker_count_from_inputs(
        explicit_workers,
        env_val.as_deref(),
        read_linux_mem_available_mib(),
        reserve_ram_gib,
        per_worker_mib,
        cpu_count,
    )
}

// -------------------------------------------------------------------------------------------------
// Structural KAST / KORE Answer & Ruling Algebra (C-04: zero raw string/regex comparison)
// -------------------------------------------------------------------------------------------------

/// Structural representation of an evaluated `<answer>` cell (or KAST subterm).
///
/// Sets (`_Set_`/`SetItem`/`.Set` and `TermKind::BuiltinSet`) are canonically normalized into
/// deduplicated sorted vectors so set equality is always permutation-invariant.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AnswerTerm {
    /// Constructor application (`KApply`).
    Apply {
        /// KAST symbol label (for example `"done"`, `"kore'App"`, `"refused"`).
        label: String,
        /// Ordered child terms.
        args: Vec<AnswerTerm>,
    },
    /// Normalized order-insensitive set (`Set`).
    Set(Vec<AnswerTerm>),
    /// Decoded semantic K `String` value (independent of escape spelling).
    String(String),
    /// Non-string lexical token (`KoreId`, `KoreString`, `Int`, `Bool`, etc.).
    Token {
        /// Token lexical value.
        value: String,
        /// KAST sort name (without `"Sort"` prefix).
        sort: String,
    },
}

impl AnswerTerm {
    /// Constructs a canonical deduplicated, sorted [`AnswerTerm::Set`].
    #[must_use]
    pub fn set(mut elements: Vec<Self>) -> Self {
        elements.sort();
        elements.dedup();
        Self::Set(elements)
    }

    /// Converts this term into a [`KastTerm`] when it contains no bare `Set` or decoded `String`
    /// wrapper (used to lift inner KORE terms to `kayo_kore::Pattern` for structural AST comparison).
    #[must_use]
    pub fn to_kore_kast(&self) -> Option<KastTerm> {
        match self {
            Self::Apply { label, args } => {
                let mut kast_args = Vec::with_capacity(args.len());
                for arg in args {
                    kast_args.push(arg.to_kore_kast()?);
                }
                Some(KastTerm::apply(label.clone(), kast_args))
            }
            Self::Token { value, sort } => Some(KastTerm::token(value.clone(), sort.clone())),
            Self::Set(_) | Self::String(_) => None,
        }
    }

    /// Attempts to decode this structural term as a `kayo_kore::Pattern` via `kayo_kore::kast_to_pattern`.
    #[must_use]
    pub fn to_kore_pattern(&self) -> Option<Pattern> {
        let kast = self.to_kore_kast()?;
        kast_to_pattern(&kast).ok()
    }

    /// Returns the semantic [`AnswerKind`] of this answer cell.
    #[must_use]
    pub fn answer_kind(&self) -> AnswerKind {
        match self {
            Self::Apply { label, args } => match (label.as_str(), args.len()) {
                ("done", 1) => AnswerKind::Finals,
                ("nomodel", 1) => AnswerKind::Nomodel,
                ("unsupported", 1) => AnswerKind::Ticket,
                ("open", 1) => AnswerKind::OpenPoint,
                ("refused", 1) => AnswerKind::Refused,
                ("unwritable", 2) => AnswerKind::Unwritable,
                ("undetermined", 1) => AnswerKind::Undetermined,
                _ => AnswerKind::Stuck,
            },
            _ => AnswerKind::Stuck,
        }
    }

    /// Returns the ticket or entry point string for `unsupported(T)`, `refused(Id)`,
    /// `unwritable(_, E)`, or `undetermined(E)`.
    #[must_use]
    pub fn point_string(&self) -> Option<&str> {
        let Self::Apply { label, args } = self else {
            return None;
        };
        let (("unsupported" | "refused" | "undetermined", [target]) | ("unwritable", [_, target])) =
            (label.as_str(), args.as_slice())
        else {
            return None;
        };
        match target {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Returns the number of finals when this answer is `done(Set)`.
    #[must_use]
    pub fn final_count(&self) -> usize {
        if let Self::Apply { label, args } = self
            && label == "done"
            && let [Self::Set(elems)] = args.as_slice()
        {
            return elems.len();
        }
        0
    }

    /// Renders this answer in the canonical backticked KAST `[expect]` / `[[waiver]] reaches` cell
    /// syntax so it can be copied directly into a manifest waiver or expectation without
    /// hand-writing K text.
    ///
    /// Guaranteed to round-trip cleanly through [`parse_ruling_pattern`] and
    /// [`parse_ground_answer`] (producing an exact structural match for `self` and only `self`).
    #[must_use]
    pub fn to_expect_cell(&self) -> String {
        let mut out = String::new();
        self.write_expect_cell(&mut out);
        out
    }

    fn write_expect_cell(&self, out: &mut String) {
        match self {
            Self::String(s) => {
                // `#token` with sort `"String"` decodes a quoted K string literal inside the outer
                // KAST string token (matching `decode_k_string_token`), so double-quote-escape `s`.
                let inner = quote_kast_string(s);
                let outer = quote_kast_string(&inner);
                out.push_str("#token(");
                out.push_str(&outer);
                out.push_str(",\"String\")");
            }
            Self::Token { value, sort } => {
                out.push_str("#token(");
                out.push_str(&quote_kast_string(value));
                out.push(',');
                out.push_str(&quote_kast_string(sort));
                out.push(')');
            }
            Self::Set(elems) => match elems.as_slice() {
                [] => out.push_str("`.Set`(.KList)"),
                [only] => {
                    out.push_str("`SetItem`(");
                    only.write_expect_cell(out);
                    out.push(')');
                }
                [head, rest @ ..] => {
                    for _ in 0..rest.len() {
                        out.push_str("`_Set_`(");
                    }
                    out.push_str("`SetItem`(");
                    head.write_expect_cell(out);
                    out.push(')');
                    for elem in rest {
                        out.push_str(",`SetItem`(");
                        elem.write_expect_cell(out);
                        out.push_str("))");
                    }
                }
            },
            Self::Apply { label, args } => {
                write_kast_label(label, out);
                if args.is_empty() {
                    out.push_str("(.KList)");
                } else {
                    out.push('(');
                    for (idx, arg) in args.iter().enumerate() {
                        if idx > 0 {
                            out.push(',');
                        }
                        arg.write_expect_cell(out);
                    }
                    out.push(')');
                }
            }
        }
    }

    /// Concise structural diagnostic rendering (for human reports only — never compared by string!).
    #[must_use]
    pub fn display_compact(&self) -> String {
        match self {
            Self::String(s) => format!("{s:?}"),
            Self::Token { value, sort } => format!("#token({value:?},{sort:?})"),
            Self::Set(elems) => {
                let parts: Vec<String> = elems.iter().map(Self::display_compact).collect();
                format!("{{{}}}", parts.join(", "))
            }
            Self::Apply { label, args } => {
                if args.is_empty() {
                    format!("{label}()")
                } else {
                    let parts: Vec<String> = args.iter().map(Self::display_compact).collect();
                    format!("{label}({})", parts.join(", "))
                }
            }
        }
    }
}

/// Structural ruling pattern parsed from `[expect] ends` or `[[waiver]] reaches`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RulingPattern {
    /// Wildcard `_` matching any subterm.
    Wildcard,
    /// Pattern variable (for example `T`) bound during matching and checked by `requires`.
    Var(String),
    /// Constructor application.
    Apply {
        /// KAST symbol label.
        label: String,
        /// Ordered child patterns.
        args: Vec<RulingPattern>,
    },
    /// Order-insensitive set pattern.
    Set(Vec<RulingPattern>),
    /// Decoded semantic K `String` literal.
    String(String),
    /// Non-string lexical token.
    Token {
        /// Lexical spelling.
        value: String,
        /// Token sort name.
        sort: String,
    },
}

impl RulingPattern {
    /// Converts a ground pattern (with no wildcards or variables) into an [`AnswerTerm`].
    #[must_use]
    pub fn to_ground_answer(&self) -> Option<AnswerTerm> {
        match self {
            Self::Wildcard | Self::Var(_) => None,
            Self::String(s) => Some(AnswerTerm::String(s.clone())),
            Self::Token { value, sort } => Some(AnswerTerm::Token {
                value: value.clone(),
                sort: sort.clone(),
            }),
            Self::Set(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(elem.to_ground_answer()?);
                }
                Some(AnswerTerm::set(out))
            }
            Self::Apply { label, args } => {
                let mut out = Vec::with_capacity(args.len());
                for arg in args {
                    out.push(arg.to_ground_answer()?);
                }
                Some(AnswerTerm::Apply {
                    label: label.clone(),
                    args: out,
                })
            }
        }
    }

    /// Returns the head constructor [`AnswerKind`] if the outer pattern fixes it.
    #[must_use]
    pub fn head_answer_kind(&self) -> Option<AnswerKind> {
        let Self::Apply { label, args } = self else {
            return None;
        };
        match (label.as_str(), args.len()) {
            ("done", 1) => Some(AnswerKind::Finals),
            ("nomodel", 1) => Some(AnswerKind::Nomodel),
            ("unsupported", 1) => Some(AnswerKind::Ticket),
            ("open", 1) => Some(AnswerKind::OpenPoint),
            ("refused", 1) => Some(AnswerKind::Refused),
            ("unwritable", 2) => Some(AnswerKind::Unwritable),
            ("undetermined", 1) => Some(AnswerKind::Undetermined),
            _ => None,
        }
    }

    /// Concise diagnostic rendering for reports.
    #[must_use]
    pub fn display_compact(&self) -> String {
        match self {
            Self::Wildcard => "_".to_owned(),
            Self::Var(name) => name.clone(),
            Self::String(s) => format!("{s:?}"),
            Self::Token { value, sort } => format!("#token({value:?},{sort:?})"),
            Self::Set(elems) => {
                let parts: Vec<String> = elems.iter().map(Self::display_compact).collect();
                format!("{{{}}}", parts.join(", "))
            }
            Self::Apply { label, args } => {
                if args.is_empty() {
                    format!("{label}()")
                } else {
                    let parts: Vec<String> = args.iter().map(Self::display_compact).collect();
                    format!("{label}({})", parts.join(", "))
                }
            }
        }
    }
}

/// Side-condition predicate attached to a [`RulingEnd`] (e.g. `` `Set:in`(T, ...) ``).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RulingPredicate {
    /// Checks that the string bound to `var` belongs to `members`.
    SetIn {
        /// Bound pattern variable name.
        var: String,
        /// Admitted decoded string values.
        members: BTreeSet<String>,
    },
}

/// One admitted end configuration inside a [`Ruling`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulingEnd {
    /// Cell-name to expected structural pattern map (typically `{"answer": ...}`).
    pub cells: BTreeMap<String, RulingPattern>,
    /// Optional side condition restricting variables bound while matching `cells`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requires: Option<RulingPredicate>,
}

/// Complete structural ruling for a corpus case (`terminology.toml`).
#[derive(Clone, Debug, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Ruling {
    /// Disjunction of admitted ends (any matching end satisfies the ruling).
    pub ends: Vec<RulingEnd>,
}

impl Ruling {
    /// Returns `true` if any admitted end declares a `refused(...)` answer.
    #[must_use]
    pub fn has_refused_end(&self) -> bool {
        self.ends.iter().any(|end| {
            end.cells
                .get("answer")
                .and_then(RulingPattern::head_answer_kind)
                == Some(AnswerKind::Refused)
        })
    }

    /// Returns `true` if the ruling's primary (first) end is `done(...)`.
    #[must_use]
    pub fn primary_is_finals(&self) -> bool {
        self.ends
            .first()
            .and_then(|end| end.cells.get("answer"))
            .and_then(RulingPattern::head_answer_kind)
            == Some(AnswerKind::Finals)
    }
}

/// Structured first-difference witness between an expected and actual answer (`C-04`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructuralDiff {
    /// Structural path from the root answer cell to the first mismatching subterm.
    pub path: Vec<String>,
    /// Expected subterm description.
    pub expected: String,
    /// Actual subterm description.
    pub actual: String,
    /// Human-readable reason for the mismatch.
    pub reason: String,
}

// -------------------------------------------------------------------------------------------------
// Structural KAST Parser (parses `[expect] ends` and `[[waiver]] reaches`)
// -------------------------------------------------------------------------------------------------

struct KastCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> KastCursor<'a> {
    const fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn starts_with(&self, prefix: &str) -> bool {
        self.src[self.pos..].starts_with(prefix)
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), CheckError> {
        self.skip_ws();
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(CheckError::Serialization(format!(
                "KAST parse error at byte {}: expected '{}'",
                self.pos, expected as char
            )))
        }
    }

    fn parse_quoted_string(&mut self) -> Result<String, CheckError> {
        self.skip_ws();
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let ch = self.src[self.pos..].chars().next().ok_or_else(|| {
                CheckError::Serialization("unexpected EOF inside KAST string".to_owned())
            })?;
            self.pos += ch.len_utf8();
            if ch == '"' {
                return Ok(out);
            }
            if ch == '\\' {
                let esc = self.src[self.pos..].chars().next().ok_or_else(|| {
                    CheckError::Serialization("unexpected EOF inside KAST escape".to_owned())
                })?;
                self.pos += esc.len_utf8();
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'f' => out.push('\u{000C}'),
                    'x' => {
                        let hex = self.take_hex(2)?;
                        out.push(char::from(u8::try_from(hex).map_err(|_| {
                            CheckError::Serialization("invalid \\x escape".to_owned())
                        })?));
                    }
                    'u' => {
                        let hex = self.take_hex(4)?;
                        let decoded = char::from_u32(hex).ok_or_else(|| {
                            CheckError::Serialization(format!("invalid \\u escape 0x{hex:x}"))
                        })?;
                        out.push(decoded);
                    }
                    'U' => {
                        let hex = self.take_hex(8)?;
                        let decoded = char::from_u32(hex).ok_or_else(|| {
                            CheckError::Serialization(format!("invalid \\U escape 0x{hex:x}"))
                        })?;
                        out.push(decoded);
                    }
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push(ch);
            }
        }
        Err(CheckError::Serialization(
            "unterminated quoted string in KAST".to_owned(),
        ))
    }

    fn take_hex(&mut self, digits: usize) -> Result<u32, CheckError> {
        if self.pos + digits > self.bytes.len() {
            return Err(CheckError::Serialization(
                "truncated hex escape in KAST string".to_owned(),
            ));
        }
        let slice = &self.src[self.pos..self.pos + digits];
        self.pos += digits;
        u32::from_str_radix(slice, 16)
            .map_err(|err| CheckError::Serialization(format!("invalid hex escape '{slice}': {err}")))
    }

    fn parse_backtick_label(&mut self) -> Result<String, CheckError> {
        self.expect_byte(b'`')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let ch = self.src[self.pos..].chars().next().ok_or_else(|| {
                CheckError::Serialization("unexpected EOF inside backtick label".to_owned())
            })?;
            self.pos += ch.len_utf8();
            if ch == '`' {
                return Ok(out);
            }
            if ch == '\\' {
                let esc = self.src[self.pos..].chars().next().ok_or_else(|| {
                    CheckError::Serialization("unexpected EOF inside label escape".to_owned())
                })?;
                self.pos += esc.len_utf8();
                match esc {
                    '`' => out.push('`'),
                    '\\' => out.push('\\'),
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push(ch);
            }
        }
        Err(CheckError::Serialization(
            "unterminated backtick label in KAST".to_owned(),
        ))
    }

    fn parse_bare_ident(&mut self) -> Result<String, CheckError> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'-' | b':' | b'.') {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(CheckError::Serialization(format!(
                "expected identifier at byte {}",
                self.pos
            )));
        }
        Ok(self.src[start..self.pos].to_owned())
    }

    fn parse_arg_list(&mut self) -> Result<Vec<RulingPattern>, CheckError> {
        self.expect_byte(b'(')?;
        self.skip_ws();
        if self.peek() == Some(b')') {
            self.pos += 1;
            return Ok(Vec::new());
        }
        if self.starts_with(".KList") {
            let after = self.pos + ".KList".len();
            let mut look = after;
            while look < self.bytes.len() && self.bytes[look].is_ascii_whitespace() {
                look += 1;
            }
            if self.bytes.get(look) == Some(&b')') {
                self.pos = look + 1;
                return Ok(Vec::new());
            }
        }
        let mut args = Vec::new();
        loop {
            args.push(self.parse_pattern()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b')') => {
                    self.pos += 1;
                    return Ok(args);
                }
                _ => {
                    return Err(CheckError::Serialization(format!(
                        "expected ',' or ')' in KAST argument list at byte {}",
                        self.pos
                    )));
                }
            }
        }
    }

    fn parse_pattern(&mut self) -> Result<RulingPattern, CheckError> {
        self.skip_ws();
        if self.starts_with("#token") {
            self.pos += "#token".len();
            self.expect_byte(b'(')?;
            let raw_val = self.parse_quoted_string()?;
            self.expect_byte(b',')?;
            let sort = self.parse_quoted_string()?;
            self.expect_byte(b')')?;
            if sort == "String" {
                let decoded = decode_k_string_token(&raw_val);
                return Ok(RulingPattern::String(decoded));
            }
            return Ok(RulingPattern::Token {
                value: raw_val,
                sort,
            });
        }

        if self.peek() == Some(b'`') {
            let label = self.parse_backtick_label()?;
            let args = self.parse_arg_list()?;
            return Ok(normalize_ruling_apply(label, args));
        }

        let ident = self.parse_bare_ident()?;
        self.skip_ws();
        if self.peek() == Some(b'(') {
            let args = self.parse_arg_list()?;
            return Ok(normalize_ruling_apply(ident, args));
        }
        if ident == "_" {
            return Ok(RulingPattern::Wildcard);
        }
        if is_valid_k_var(&ident) {
            return Ok(RulingPattern::Var(ident));
        }
        Err(CheckError::Serialization(format!(
            "invalid bare KAST token `{ident}`: expected `_`, an uppercase pattern variable, or a constructor application `label(...)`"
        )))
    }
}

fn is_valid_k_var(ident: &str) -> bool {
    ident.starts_with(|c: char| c.is_ascii_uppercase())
        && ident
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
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

fn quote_kast_string(s: &str) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{000C}' => out.push_str("\\f"),
            c if c.is_ascii() && !c.is_ascii_control() => out.push(c),
            c if (c as u32) <= 0xFF => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c if (c as u32) <= 0xFFFF => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => {
                let _ = write!(out, "\\U{:08x}", c as u32);
            }
        }
    }
    out.push('"');
    out
}

/// Decodes a quoted K string token payload into its raw Rust string.
#[must_use]
pub fn decode_k_string_token(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.starts_with('"') && trimmed.ends_with('"') && trimmed.len() >= 2 {
        let mut cur = KastCursor::new(trimmed);
        if let Ok(inner) = cur.parse_quoted_string() {
            cur.skip_ws();
            if cur.pos == cur.bytes.len() {
                return inner;
            }
        }
    }
    raw.to_owned()
}

/// Normalizes a KAST constructor application into a canonical [`RulingPattern`] (flattening sets).
#[must_use]
pub fn normalize_ruling_apply(label: String, args: Vec<RulingPattern>) -> RulingPattern {
    match (label.as_str(), args.len()) {
        (".Set", 0) => RulingPattern::Set(Vec::new()),
        ("SetItem", 1) => {
            let mut iter = args.into_iter();
            let elem = iter.next().into_iter().collect();
            RulingPattern::Set(elem)
        }
        ("_Set_", 2) => {
            let mut elems = Vec::new();
            for arg in args {
                match arg {
                    RulingPattern::Set(sub) => elems.extend(sub),
                    other => elems.push(other),
                }
            }
            RulingPattern::Set(elems)
        }
        _ => RulingPattern::Apply { label, args },
    }
}

/// Converts a structural [`KastTerm`] into a canonical [`RulingPattern`].
#[must_use]
pub fn kast_term_to_ruling_pattern(kast: &KastTerm) -> RulingPattern {
    match kast {
        KastTerm::Token { value, sort } => {
            if sort == "String" {
                RulingPattern::String(decode_k_string_token(value))
            } else {
                RulingPattern::Token {
                    value: value.clone(),
                    sort: sort.clone(),
                }
            }
        }
        KastTerm::Apply { label, args } => {
            let converted = args.iter().map(kast_term_to_ruling_pattern).collect();
            normalize_ruling_apply(label.clone(), converted)
        }
    }
}

/// Parses a KAST ruling pattern string into a structural [`RulingPattern`].
///
/// # Errors
/// Returns [`CheckError::Serialization`] if the KAST syntax is malformed.
pub fn parse_ruling_pattern(src: &str) -> Result<RulingPattern, CheckError> {
    let mut cursor = KastCursor::new(src);
    let pat = cursor.parse_pattern()?;
    cursor.skip_ws();
    if cursor.pos != cursor.bytes.len() {
        return Err(CheckError::Serialization(format!(
            "trailing KAST characters at byte {}: {:?}",
            cursor.pos,
            &src[cursor.pos..]
        )));
    }
    Ok(pat)
}

/// Parses a ground KAST answer string into a canonical [`AnswerTerm`].
///
/// # Errors
/// Returns [`CheckError::Serialization`] if parsing fails or the term contains variables/wildcards.
pub fn parse_ground_answer(src: &str) -> Result<AnswerTerm, CheckError> {
    let pat = parse_ruling_pattern(src)?;
    pat.to_ground_answer().ok_or_else(|| {
        CheckError::Serialization("expected ground KAST answer with no wildcards or variables".to_owned())
    })
}

/// Parses a `[expect]` `requires` side-condition expression (for example `` `Set:in`(T, ...) ``).
///
/// # Errors
/// Returns [`CheckError::Serialization`] if the predicate syntax is unsupported or malformed.
pub fn parse_ruling_predicate(src: &str) -> Result<RulingPredicate, CheckError> {
    let pat = parse_ruling_pattern(src)?;
    let RulingPattern::Apply { label, args } = pat else {
        return Err(CheckError::Serialization(
            "requires predicate must be an application".to_owned(),
        ));
    };
    if label != "Set:in" || args.len() != 2 {
        return Err(CheckError::Serialization(format!(
            "unsupported requires predicate `{label}` with {} arguments",
            args.len()
        )));
    }
    let mut iter = args.into_iter();
    let Some(RulingPattern::Var(var)) = iter.next() else {
        return Err(CheckError::Serialization(
            "`Set:in` first argument must be a pattern variable".to_owned(),
        ));
    };
    let Some(RulingPattern::Set(elements)) = iter.next() else {
        return Err(CheckError::Serialization(
            "`Set:in` second argument must be a Set of string tokens".to_owned(),
        ));
    };
    let mut members = BTreeSet::new();
    for elem in elements {
        let RulingPattern::String(s) = elem else {
            return Err(CheckError::Serialization(
                "`Set:in` set element must be a String token".to_owned(),
            ));
        };
        members.insert(s);
    }
    Ok(RulingPredicate::SetIn { var, members })
}

const BUILTIN_KAST_LABELS: [&str; 12] = [
    ".Set", "SetItem", "_Set_", ".List", "ListItem", "_List_", ".Map", "_|->_", "_Map_", "dotk",
    "kseq", "inj",
];

/// Collects all KAST symbol labels declared in `def` (plus standard built-in and KORE syntax
/// labels) for validating `[expect]` ruling cells against a compiled specification.
#[must_use]
pub fn collect_known_kast_labels(def: &Definition) -> FxHashSet<String> {
    let mut labels: FxHashSet<String> = FxHashSet::default();
    for builtin in BUILTIN_KAST_LABELS {
        labels.insert(builtin.to_owned());
    }
    for (kast_lbl, _) in KORE_NIL_LIST_LABELS {
        labels.insert(kast_lbl.to_owned());
    }
    for &(kast_lbl, _, _) in ALL_KORE_SYNTAX_SYMBOLS {
        labels.insert(kast_lbl.to_owned());
    }
    for module in &def.modules {
        for sentence in &module.sentences {
            let (sym_name, attrs) = match sentence {
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, attributes, ..
                } => (symbol.as_str(), attributes),
                _ => continue,
            };
            labels.insert(decode_kore_label(sym_name));
            if let Some(lbl) = attrs.string_arg("symbol'Kywd'") {
                labels.insert(lbl.to_owned());
            }
            if let Some(lbl) = attrs.string_arg("klabel") {
                labels.insert(lbl.to_owned());
            }
        }
    }
    labels
}

/// Validates every constructor label and pattern variable in `ruling` against `known_labels`.
///
/// Rejects:
/// - Any [`RulingPattern::Apply`] whose `label` is absent from `known_labels`.
/// - Any [`RulingPattern::Var`] that is not a valid K uppercase variable or is not bound by the
///   enclosing [`RulingEnd::requires`] predicate (use `_` for an unconstrained wildcard).
///
/// # Errors
/// Returns [`CheckError::Serialization`] naming `case_id` and the offending label or variable.
pub fn validate_ruling_against_spec<S: BuildHasher>(
    case_id: &str,
    ruling: &Ruling,
    known_labels: &HashSet<String, S>,
) -> Result<(), CheckError> {
    for (end_idx, end) in ruling.ends.iter().enumerate() {
        let mut bound_vars: FxHashSet<&str> = FxHashSet::default();
        if let Some(pred) = &end.requires {
            match pred {
                RulingPredicate::SetIn { var, .. } => {
                    bound_vars.insert(var.as_str());
                }
            }
        }
        for (cell_name, pattern) in &end.cells {
            validate_ruling_pattern_against_spec(
                case_id,
                end_idx,
                cell_name,
                pattern,
                &bound_vars,
                known_labels,
            )?;
        }
    }
    Ok(())
}

fn validate_ruling_pattern_against_spec<S: BuildHasher>(
    case_id: &str,
    end_idx: usize,
    cell_name: &str,
    pattern: &RulingPattern,
    bound_vars: &FxHashSet<&str>,
    known_labels: &HashSet<String, S>,
) -> Result<(), CheckError> {
    match pattern {
        RulingPattern::Wildcard | RulingPattern::String(_) | RulingPattern::Token { .. } => Ok(()),
        RulingPattern::Var(name) => {
            if !is_valid_k_var(name) {
                return Err(CheckError::Serialization(format!(
                    "case `{case_id}` [expect] end[{end_idx}] cell `{cell_name}`: invalid bare pattern variable `{name}` (use `_` for a wildcard)"
                )));
            }
            if !bound_vars.contains(name.as_str()) {
                return Err(CheckError::Serialization(format!(
                    "case `{case_id}` [expect] end[{end_idx}] cell `{cell_name}`: unbound pattern variable `{name}` is not constrained by `requires` (use `_` for a wildcard)"
                )));
            }
            Ok(())
        }
        RulingPattern::Set(elems) => {
            for elem in elems {
                validate_ruling_pattern_against_spec(
                    case_id,
                    end_idx,
                    cell_name,
                    elem,
                    bound_vars,
                    known_labels,
                )?;
            }
            Ok(())
        }
        RulingPattern::Apply { label, args } => {
            if !known_labels.contains(label.as_str()) {
                return Err(CheckError::Serialization(format!(
                    "case `{case_id}` [expect] end[{end_idx}] cell `{cell_name}`: unknown KAST symbol label `{label}` not declared in specification"
                )));
            }
            for arg in args {
                validate_ruling_pattern_against_spec(
                    case_id,
                    end_idx,
                    cell_name,
                    arg,
                    bound_vars,
                    known_labels,
                )?;
            }
            Ok(())
        }
    }
}

// -------------------------------------------------------------------------------------------------
// Hooked-Sort Domain-Value Canonicalization & Structural Ruling Judge
// -------------------------------------------------------------------------------------------------

const MAX_CANONICAL_MINT_WIDTH: u32 = 65_536;

/// Maps KORE sort constructor names (for example `"SortF"`, `"SortM"`, `"SortInt"`) to their
/// declared hook attributes (for example `"FLOAT.Float"`, `"MINT.MInt"`, `"INT.Int"`).
///
/// Built from a case's `.kore` definition so user-named hooked sorts are normalized by value
/// without relying on sort names.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SortHookMap {
    hooks: BTreeMap<String, String>,
}

impl SortHookMap {
    /// Returns an empty sort-hook map (no hooked-sort literal normalization).
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            hooks: BTreeMap::new(),
        }
    }

    /// Returns a map populated with standard K builtin sort names (`SortBool`, `SortInt`,
    /// `SortFloat`, `SortMInt`, `SortString`, `SortBytes`).
    #[must_use]
    pub fn standard_defaults() -> Self {
        Self::from_pairs([
            ("SortBool", "BOOL.Bool"),
            ("SortInt", "INT.Int"),
            ("SortFloat", "FLOAT.Float"),
            ("SortMInt", "MINT.MInt"),
            ("SortString", "STRING.String"),
            ("SortBytes", "BYTES.Bytes"),
        ])
    }

    /// Constructs a [`SortHookMap`] from an iterator of `(sort_name, hook_name)` pairs.
    #[must_use]
    pub fn from_pairs<I, K, V>(pairs: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>,
        K: Into<String>,
        V: Into<String>,
    {
        let mut hooks = BTreeMap::new();
        for (sort_name, hook_name) in pairs {
            hooks.insert(sort_name.into(), hook_name.into());
        }
        Self { hooks }
    }

    /// Extracts all `hooked-sort` hook attributes from `def` within the transitive import closure
    /// of `main_module` (or across all modules when `main_module` is `None` or absent).
    #[must_use]
    pub fn from_kore_definition(def: &Definition, main_module: Option<&str>) -> Self {
        let mut by_name: FxHashMap<&str, usize> = FxHashMap::default();
        for (idx, module) in def.modules.iter().enumerate() {
            by_name.insert(module.name.as_str(), idx);
        }

        let reachable: Vec<usize> = if let Some(root_name) = main_module
            && let Some(&root_idx) = by_name.get(root_name)
        {
            let mut visited: FxHashSet<usize> = FxHashSet::default();
            let mut queue = vec![root_idx];
            let mut order = Vec::new();
            while let Some(idx) = queue.pop() {
                if !visited.insert(idx) {
                    continue;
                }
                order.push(idx);
                for sentence in &def.modules[idx].sentences {
                    if let Sentence::Import { module, .. } = sentence
                        && let Some(&imp_idx) = by_name.get(module.as_str())
                        && !visited.contains(&imp_idx)
                    {
                        queue.push(imp_idx);
                    }
                }
            }
            order
        } else {
            (0..def.modules.len()).collect()
        };

        let mut hooks = BTreeMap::new();
        for idx in reachable {
            for sentence in &def.modules[idx].sentences {
                if let Sentence::HookedSortDecl {
                    name, attributes, ..
                } = sentence
                    && let Some(hook) = attributes.string_arg("hook")
                {
                    hooks.insert(name.as_str().to_owned(), hook.to_owned());
                }
            }
        }
        Self { hooks }
    }

    /// Parses KORE definition source text and extracts its [`SortHookMap`], returning an empty map
    /// if the definition does not parse (for example malformed KORE control inputs).
    #[must_use]
    pub fn from_kore_source(def_source: &str, main_module: Option<&str>) -> Self {
        parse_definition(def_source)
            .map_or_else(|_| Self::empty(), |def| Self::from_kore_definition(&def, main_module))
    }

    /// Extracts the [`SortHookMap`] for a [`FlowCase`] from its `DEF` and optional `MODULE` inputs.
    ///
    /// Cases with a `DEF` input use only the `hooked-sort` declarations in that definition
    /// (falling back to empty on malformed KORE). Cases without `DEF` use standard builtin defaults.
    #[must_use]
    pub fn from_case(case: &FlowCase) -> Self {
        let Some(def_input) = case.inputs.get("DEF") else {
            return Self::standard_defaults();
        };
        let Ok(def_text) = def_input.load_text() else {
            return Self::empty();
        };
        let module = case
            .inputs
            .get("MODULE")
            .and_then(|input| input.load_text().ok())
            .map(|m| m.trim().to_owned())
            .filter(|m| !m.is_empty());
        Self::from_kore_source(&def_text, module.as_deref())
    }

    fn from_loaded(loaded: &LoadedCaseInputs) -> Self {
        let Some(def_text) = loaded.text("DEF") else {
            return Self::standard_defaults();
        };
        let module = loaded
            .text("MODULE")
            .map(str::trim)
            .filter(|m| !m.is_empty());
        Self::from_kore_source(def_text, module)
    }

    /// Returns the declared hook name for `sort_name`, if any.
    #[must_use]
    pub fn get(&self, sort_name: &str) -> Option<&str> {
        self.hooks.get(sort_name).map(String::as_str)
    }

    /// Looks up the hook for a KAST token sort (checking `sort` directly and `"Sort{sort}"`).
    #[must_use]
    fn get_for_token_sort(&self, token_sort: &str) -> Option<&str> {
        if let Some(hook) = self.get(token_sort) {
            return Some(hook);
        }
        if !token_sort.starts_with("Sort") {
            let prefixed = format!("Sort{token_sort}");
            return self.get(&prefixed);
        }
        None
    }

    /// Returns `true` when no sort hooks are recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.hooks.is_empty()
    }

    /// Returns the number of mapped hooked sorts.
    #[must_use]
    pub fn len(&self) -> usize {
        self.hooks.len()
    }
}

fn canonicalize_hooked_unquoted_literal(hook: &str, text: &str) -> Option<String> {
    match hook {
        "FLOAT.Float" => {
            let lit = FloatLiteral::parse(text).ok()?;
            if let Some(negative) = lit.infinity_sign() {
                let sign = if negative { "-" } else { "" };
                Some(format!("{sign}Infinity{}", lit.format.format_suffix()))
            } else {
                Some(lit.format_exact_decimal())
            }
        }
        "INT.Int" => SmallInt::parse_radix(text, 10).ok().map(|n| n.to_string()),
        "MINT.MInt" => {
            let (_, width_str) = text.rsplit_once(['p', 'P'])?;
            let width = width_str.parse::<u32>().ok()?;
            if width == 0 || width > MAX_CANONICAL_MINT_WIDTH {
                return None;
            }
            MIntValue::parse_literal(text)
                .ok()
                .map(|mint| mint.format_canonical())
        }
        "BOOL.Bool" => match text {
            "true" => Some("true".to_owned()),
            "false" => Some("false".to_owned()),
            _ => None,
        },
        _ => None,
    }
}

fn canonicalize_hooked_kore_string(hook: &str, raw_quoted: &str) -> Option<String> {
    match hook {
        "STRING.String" => {
            let ks = unquote_as(raw_quoted, LiteralEncoding::Utf8).ok()?;
            Some(quote_as(&ks, LiteralEncoding::Utf8))
        }
        "BYTES.Bytes" => {
            let ks = unquote_as(raw_quoted, LiteralEncoding::Bytes).ok()?;
            Some(quote_as(&ks, LiteralEncoding::Bytes))
        }
        "FLOAT.Float" | "INT.Int" | "MINT.MInt" | "BOOL.Bool" => {
            let ks = unquote(raw_quoted).ok()?;
            let text = ks.as_utf8().ok()?;
            let canon = canonicalize_hooked_unquoted_literal(hook, text)?;
            Some(quote_str(&canon))
        }
        _ => None,
    }
}

fn canonicalize_hooked_token(hook: &str, value: &str) -> Option<String> {
    match hook {
        "STRING.String" => {
            if value.starts_with('"') && value.ends_with('"') && value.len() >= 2 {
                let ks = unquote_as(value, LiteralEncoding::Utf8).ok()?;
                Some(quote_as(&ks, LiteralEncoding::Utf8))
            } else {
                None
            }
        }
        "BYTES.Bytes" => {
            if let Some(quoted) = value.strip_prefix('b')
                && quoted.starts_with('"')
                && quoted.ends_with('"')
                && quoted.len() >= 2
            {
                let ks = unquote_as(quoted, LiteralEncoding::Bytes).ok()?;
                Some(format!("b{}", quote_as(&ks, LiteralEncoding::Bytes)))
            } else if value.starts_with('"') && value.ends_with('"') && value.len() >= 2 {
                let ks = unquote_as(value, LiteralEncoding::Bytes).ok()?;
                Some(quote_as(&ks, LiteralEncoding::Bytes))
            } else {
                None
            }
        }
        _ => canonicalize_hooked_unquoted_literal(hook, value),
    }
}

fn extract_kore_sort_app_name_answer(term: &AnswerTerm) -> Option<&str> {
    if let AnswerTerm::Apply { label, args } = term
        && label == "kore'Sort'App"
        && let Some(AnswerTerm::Token { value, sort }) = args.first()
        && sort == "KoreId"
    {
        return Some(value.as_str());
    }
    None
}

fn extract_kore_sort_app_name_ruling(pat: &RulingPattern) -> Option<&str> {
    if let RulingPattern::Apply { label, args } = pat
        && label == "kore'Sort'App"
        && let Some(RulingPattern::Token { value, sort }) = args.first()
        && sort == "KoreId"
    {
        return Some(value.as_str());
    }
    None
}

/// Returns a copy of `term` with every domain-value literal at a hooked sort in `sort_hooks`
/// rewritten to its canonical value spelling (re-sorting and deduplicating `AnswerTerm::Set` nodes).
#[must_use]
pub fn normalize_answer_term(term: &AnswerTerm, sort_hooks: &SortHookMap) -> AnswerTerm {
    if sort_hooks.is_empty() {
        return term.clone();
    }
    match term {
        AnswerTerm::String(_) => term.clone(),
        AnswerTerm::Token { value, sort } => {
            if let Some(hook) = sort_hooks.get_for_token_sort(sort)
                && let Some(canon) = canonicalize_hooked_token(hook, value)
            {
                AnswerTerm::Token {
                    value: canon,
                    sort: sort.clone(),
                }
            } else {
                term.clone()
            }
        }
        AnswerTerm::Set(elems) => {
            let normalized = elems
                .iter()
                .map(|e| normalize_answer_term(e, sort_hooks))
                .collect();
            AnswerTerm::set(normalized)
        }
        AnswerTerm::Apply { label, args } => {
            if label == "kore'Dv"
                && let [sort_arg, val_arg] = args.as_slice()
                && let Some(sort_name) = extract_kore_sort_app_name_answer(sort_arg)
                && let Some(hook) = sort_hooks.get(sort_name)
                && let AnswerTerm::Token { value, sort } = val_arg
                && sort == "KoreString"
                && let Some(canon_quoted) = canonicalize_hooked_kore_string(hook, value)
            {
                return AnswerTerm::Apply {
                    label: label.clone(),
                    args: vec![
                        sort_arg.clone(),
                        AnswerTerm::Token {
                            value: canon_quoted,
                            sort: sort.clone(),
                        },
                    ],
                };
            }
            let normalized_args = args
                .iter()
                .map(|a| normalize_answer_term(a, sort_hooks))
                .collect();
            AnswerTerm::Apply {
                label: label.clone(),
                args: normalized_args,
            }
        }
    }
}

fn normalize_ruling_pattern(pattern: &RulingPattern, sort_hooks: &SortHookMap) -> RulingPattern {
    if sort_hooks.is_empty() {
        return pattern.clone();
    }
    match pattern {
        RulingPattern::Wildcard | RulingPattern::Var(_) | RulingPattern::String(_) => {
            pattern.clone()
        }
        RulingPattern::Token { value, sort } => {
            if let Some(hook) = sort_hooks.get_for_token_sort(sort)
                && let Some(canon) = canonicalize_hooked_token(hook, value)
            {
                RulingPattern::Token {
                    value: canon,
                    sort: sort.clone(),
                }
            } else {
                pattern.clone()
            }
        }
        RulingPattern::Set(elems) => RulingPattern::Set(
            elems
                .iter()
                .map(|e| normalize_ruling_pattern(e, sort_hooks))
                .collect(),
        ),
        RulingPattern::Apply { label, args } => {
            if label == "kore'Dv"
                && let [sort_arg, val_arg] = args.as_slice()
                && let Some(sort_name) = extract_kore_sort_app_name_ruling(sort_arg)
                && let Some(hook) = sort_hooks.get(sort_name)
                && let RulingPattern::Token { value, sort } = val_arg
                && sort == "KoreString"
                && let Some(canon_quoted) = canonicalize_hooked_kore_string(hook, value)
            {
                return RulingPattern::Apply {
                    label: label.clone(),
                    args: vec![
                        sort_arg.clone(),
                        RulingPattern::Token {
                            value: canon_quoted,
                            sort: sort.clone(),
                        },
                    ],
                };
            }
            RulingPattern::Apply {
                label: label.clone(),
                args: args
                    .iter()
                    .map(|a| normalize_ruling_pattern(a, sort_hooks))
                    .collect(),
            }
        }
    }
}

/// Compares two ground [`AnswerTerm`] values structurally (order-insensitive on sets, normalizing
/// domain values at standard hooked sorts by value).
///
/// Returns `None` when equal, or `Some(StructuralDiff)` locating the first difference.
#[must_use]
pub fn compare_answer_terms(expected: &AnswerTerm, actual: &AnswerTerm) -> Option<StructuralDiff> {
    let defaults = SortHookMap::standard_defaults();
    compare_answer_terms_with_hooks(expected, actual, &defaults)
}

/// Compares two ground [`AnswerTerm`] values structurally, normalizing domain-value literals by
/// canonical value for every hooked sort declared in `sort_hooks`.
///
/// Returns `None` when equal by value, or `Some(StructuralDiff)` locating the first difference.
#[must_use]
pub fn compare_answer_terms_with_hooks(
    expected: &AnswerTerm,
    actual: &AnswerTerm,
    sort_hooks: &SortHookMap,
) -> Option<StructuralDiff> {
    let mut path = Vec::new();
    if sort_hooks.is_empty() {
        return compare_answer_terms_at(expected, actual, &mut path);
    }
    let norm_expected = normalize_answer_term(expected, sort_hooks);
    let norm_actual = normalize_answer_term(actual, sort_hooks);
    compare_answer_terms_at(&norm_expected, &norm_actual, &mut path)
}

fn compare_answer_terms_at(
    expected: &AnswerTerm,
    actual: &AnswerTerm,
    path: &mut Vec<String>,
) -> Option<StructuralDiff> {
    // Structural KORE AST fast-check when both sides decode to `kayo_kore::Pattern`.
    if let (Some(exp_pat), Some(act_pat)) = (expected.to_kore_pattern(), actual.to_kore_pattern())
        && exp_pat == act_pat
    {
        return None;
    }

    match (expected, actual) {
        (AnswerTerm::String(a), AnswerTerm::String(b)) if a == b => None,
        (
            AnswerTerm::Token {
                value: va,
                sort: sa,
            },
            AnswerTerm::Token {
                value: vb,
                sort: sb,
            },
        ) if va == vb && sa == sb => None,
        (AnswerTerm::Set(ea), AnswerTerm::Set(eb)) => {
            if ea == eb {
                return None;
            }
            if ea.len() != eb.len() {
                return Some(StructuralDiff {
                    path: path.clone(),
                    expected: expected.display_compact(),
                    actual: actual.display_compact(),
                    reason: format!("set cardinality mismatch: expected {}, got {}", ea.len(), eb.len()),
                });
            }
            let empty_hooks = SortHookMap::default();
            let mut norm_a: Vec<AnswerTerm> = ea
                .iter()
                .map(|t| normalize_answer_term(t, &empty_hooks))
                .collect();
            let mut norm_b: Vec<AnswerTerm> = eb
                .iter()
                .map(|t| normalize_answer_term(t, &empty_hooks))
                .collect();
            norm_a.sort();
            norm_b.sort();
            for (idx, (a, b)) in norm_a.iter().zip(norm_b.iter()).enumerate() {
                if a != b {
                    path.push(format!("set[{idx}]"));
                    if let Some(diff) = compare_answer_terms_at(a, b, path) {
                        path.pop();
                        return Some(diff);
                    }
                    path.pop();
                }
            }
            None
        }
        (
            AnswerTerm::Apply {
                label: la,
                args: aa,
            },
            AnswerTerm::Apply {
                label: lb,
                args: ab,
            },
        ) => {
            if la != lb || aa.len() != ab.len() {
                return Some(StructuralDiff {
                    path: path.clone(),
                    expected: expected.display_compact(),
                    actual: actual.display_compact(),
                    reason: format!(
                        "constructor mismatch: expected `{la}`/{}, got `{lb}`/{}",
                        aa.len(),
                        ab.len()
                    ),
                });
            }
            for (idx, (a, b)) in aa.iter().zip(ab.iter()).enumerate() {
                path.push(format!("{la}[{idx}]"));
                if let Some(diff) = compare_answer_terms_at(a, b, path) {
                    path.pop();
                    return Some(diff);
                }
                path.pop();
            }
            None
        }
        _ => Some(StructuralDiff {
            path: path.clone(),
            expected: expected.display_compact(),
            actual: actual.display_compact(),
            reason: "structural term kind mismatch".to_owned(),
        }),
    }
}

fn match_ruling_pattern(
    pattern: &RulingPattern,
    actual: &AnswerTerm,
    bindings: &mut BTreeMap<String, AnswerTerm>,
) -> bool {
    // Fast path for ground patterns: structural comparison (includes `kayo_kore::Pattern` check).
    if let Some(ground) = pattern.to_ground_answer() {
        return compare_answer_terms_at(&ground, actual, &mut Vec::new()).is_none();
    }

    match (pattern, actual) {
        (RulingPattern::Wildcard, _) => true,
        (RulingPattern::Var(name), val) => {
            if let Some(existing) = bindings.get(name) {
                compare_answer_terms_at(existing, val, &mut Vec::new()).is_none()
            } else {
                bindings.insert(name.clone(), val.clone());
                true
            }
        }
        (RulingPattern::String(a), AnswerTerm::String(b)) => a == b,
        (
            RulingPattern::Token {
                value: va,
                sort: sa,
            },
            AnswerTerm::Token {
                value: vb,
                sort: sb,
            },
        ) => va == vb && sa == sb,
        (
            RulingPattern::Apply {
                label: pl,
                args: pa,
            },
            AnswerTerm::Apply {
                label: al,
                args: aa,
            },
        ) => {
            if pl != al || pa.len() != aa.len() {
                return false;
            }
            for (p, a) in pa.iter().zip(aa.iter()) {
                if !match_ruling_pattern(p, a, bindings) {
                    return false;
                }
            }
            true
        }
        (RulingPattern::Set(pe), AnswerTerm::Set(ae)) => {
            if pe.len() != ae.len() {
                return false;
            }
            let mut used = vec![false; ae.len()];
            match_set_elements(pe, ae, 0, &mut used, bindings)
        }
        _ => false,
    }
}

fn match_set_elements(
    patterns: &[RulingPattern],
    actuals: &[AnswerTerm],
    pat_idx: usize,
    used: &mut [bool],
    bindings: &mut BTreeMap<String, AnswerTerm>,
) -> bool {
    if pat_idx == patterns.len() {
        return true;
    }
    for (act_idx, act) in actuals.iter().enumerate() {
        if used[act_idx] {
            continue;
        }
        let mut trial = bindings.clone();
        if match_ruling_pattern(&patterns[pat_idx], act, &mut trial) {
            used[act_idx] = true;
            if match_set_elements(patterns, actuals, pat_idx + 1, used, &mut trial) {
                *bindings = trial;
                return true;
            }
            used[act_idx] = false;
        }
    }
    false
}

fn evaluate_ruling_predicate(
    pred: &RulingPredicate,
    bindings: &BTreeMap<String, AnswerTerm>,
) -> bool {
    match pred {
        RulingPredicate::SetIn { var, members } => {
            matches!(bindings.get(var), Some(AnswerTerm::String(s)) if members.contains(s))
        }
    }
}

/// Checks whether `actual` satisfies any admitted end in `ruling`, normalizing domain values at
/// standard builtin hooked sorts.
#[must_use]
pub fn answer_matches_ruling(actual: &AnswerTerm, ruling: &Ruling) -> bool {
    let defaults = SortHookMap::standard_defaults();
    answer_matches_ruling_with_hooks(actual, ruling, &defaults)
}

/// Checks whether `actual` satisfies any admitted end in `ruling`, normalizing domain-value
/// literals by value at every hooked sort declared in `sort_hooks`.
#[must_use]
pub fn answer_matches_ruling_with_hooks(
    actual: &AnswerTerm,
    ruling: &Ruling,
    sort_hooks: &SortHookMap,
) -> bool {
    let norm_actual = if sort_hooks.is_empty() {
        None
    } else {
        Some(normalize_answer_term(actual, sort_hooks))
    };
    let effective_actual = norm_actual.as_ref().unwrap_or(actual);

    for end in &ruling.ends {
        let Some(answer_pat) = end.cells.get("answer") else {
            continue;
        };
        let norm_pat = if sort_hooks.is_empty() {
            None
        } else {
            Some(normalize_ruling_pattern(answer_pat, sort_hooks))
        };
        let effective_pat = norm_pat.as_ref().unwrap_or(answer_pat);
        let mut bindings = BTreeMap::new();
        if !match_ruling_pattern(effective_pat, effective_actual, &mut bindings) {
            continue;
        }
        if let Some(pred) = &end.requires
            && !evaluate_ruling_predicate(pred, &bindings)
        {
            continue;
        }
        return true;
    }
    false
}

/// Result of judging an executed `<answer>` against a case's [`Ruling`], boundary, and [`Waiver`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RulingJudgment {
    /// Final determination (`Holds`, `DoesNotHold`, or `Inconclusive`).
    pub determination: Determination,
    /// `true` when the case holds via an active expectation [`Waiver`].
    pub waived: bool,
    /// `true` when an expectation waiver was present but the spec already satisfied its ruling.
    pub waiver_lapsed: bool,
    /// Comparison relation that justified the determination.
    pub relation: Relation,
    /// First structural difference when `determination == Determination::DoesNotHold`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub difference: Option<StructuralDiff>,
    /// Observed answer kind.
    pub answer_kind: AnswerKind,
}

/// Judges a live specification `<answer>` structurally against its [`Ruling`], `BOUNDARY.toml`
/// status, and any active expectation [`Waiver`], normalizing standard builtin hooked sorts by value.
#[must_use]
pub fn judge_answer_against_ruling(
    actual: Option<&AnswerTerm>,
    k_cell_empty: bool,
    stop_reason: StopReason,
    ruling: Option<&Ruling>,
    boundary: Option<BoundaryStatus>,
    waiver: Option<&Waiver>,
) -> RulingJudgment {
    let defaults = SortHookMap::standard_defaults();
    judge_answer_against_ruling_with_hooks(
        actual,
        k_cell_empty,
        stop_reason,
        ruling,
        boundary,
        waiver,
        &defaults,
    )
}

/// Judges a live specification `<answer>` structurally against its [`Ruling`], `BOUNDARY.toml`
/// status, and any active expectation [`Waiver`], comparing domain-value literals by canonical
/// value for every hooked sort declared in `sort_hooks`.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "sequential 4-stage ruling judge (stop/stuck, direct match, boundary, waiver, diff)"
)]
pub fn judge_answer_against_ruling_with_hooks(
    actual: Option<&AnswerTerm>,
    k_cell_empty: bool,
    stop_reason: StopReason,
    ruling: Option<&Ruling>,
    boundary: Option<BoundaryStatus>,
    waiver: Option<&Waiver>,
    sort_hooks: &SortHookMap,
) -> RulingJudgment {
    // Non-terminating runs (budget/step/poll/wall/memory/host-refused halts) are always Inconclusive.
    if stop_reason != StopReason::Finished {
        return RulingJudgment {
            determination: Determination::Inconclusive,
            waived: false,
            waiver_lapsed: false,
            relation: Relation::SetMember,
            difference: None,
            answer_kind: answer_kind_for_stop(actual, stop_reason),
        };
    }

    let Some(ans) = actual else {
        return RulingJudgment {
            determination: Determination::DoesNotHold,
            waived: false,
            waiver_lapsed: false,
            relation: Relation::StructuralEqual,
            difference: Some(StructuralDiff {
                path: vec!["answer".to_owned()],
                expected: "declared answer cell".to_owned(),
                actual: "<missing answer cell>".to_owned(),
                reason: if k_cell_empty {
                    "execution halted with no <answer> cell".to_owned()
                } else {
                    "stuck leaf: non-empty <k> and empty <answer>".to_owned()
                },
            }),
            answer_kind: AnswerKind::Stuck,
        };
    };

    let kind = ans.answer_kind();
    if kind == AnswerKind::Stuck {
        return RulingJudgment {
            determination: Determination::DoesNotHold,
            waived: false,
            waiver_lapsed: false,
            relation: Relation::StructuralEqual,
            difference: Some(StructuralDiff {
                path: vec!["answer".to_owned()],
                expected: "declared answer constructor".to_owned(),
                actual: ans.display_compact(),
                reason: if k_cell_empty {
                    "unrecognized <answer> cell term".to_owned()
                } else {
                    "stuck leaf: non-empty <k> and non-answer <answer>".to_owned()
                },
            }),
            answer_kind: AnswerKind::Stuck,
        };
    }

    // No ruling: reachable only for programs that opted out of an oracle (`unruled = true`,
    // `files` globs, inline programs without `expect`); the loader rejects a case document that
    // lost its ruling (`unruled_case_error`).
    let Some(ruling) = ruling else {
        return RulingJudgment {
            determination: Determination::Holds,
            waived: false,
            waiver_lapsed: false,
            relation: Relation::SetMember,
            difference: None,
            answer_kind: kind,
        };
    };

    // 1. Direct structural match against `[expect] ends`.
    if answer_matches_ruling_with_hooks(ans, ruling, sort_hooks) {
        return RulingJudgment {
            determination: Determination::Holds,
            waived: false,
            waiver_lapsed: waiver.is_some(),
            relation: Relation::SetMember,
            difference: None,
            answer_kind: kind,
        };
    }

    // 2. Boundary acceptance (`BOUNDARY.toml`): outside or unjudged programs accept
    //    `unsupported(_)` beside non-refusal ends.
    if kind == AnswerKind::Ticket
        && boundary.is_some_and(BoundaryStatus::admits_unsupported)
        && !ruling.has_refused_end()
    {
        return RulingJudgment {
            determination: Determination::Holds,
            waived: false,
            waiver_lapsed: waiver.is_some(),
            relation: Relation::BoundaryAdmitted,
            difference: None,
            answer_kind: kind,
        };
    }

    // 3. Active expectation waiver (`[[waiver]]` with `check = "expectation"`).
    if let Some(w) = waiver {
        let reaches_ok = w
            .reaches
            .as_ref()
            .is_some_and(|reaches| answer_matches_ruling_with_hooks(ans, reaches, sort_hooks));
        if reaches_ok {
            return RulingJudgment {
                determination: Determination::Holds,
                waived: true,
                waiver_lapsed: false,
                relation: Relation::SetMember,
                difference: None,
                answer_kind: kind,
            };
        }
    }

    // 4. Compute a structural diff against the primary expected end.
    let diff = ruling
        .ends
        .first()
        .and_then(|end| end.cells.get("answer"))
        .map_or_else(
            || StructuralDiff {
                path: vec!["answer".to_owned()],
                expected: "<empty ruling>".to_owned(),
                actual: ans.display_compact(),
                reason: "actual answer matched no admitted end".to_owned(),
            },
            |primary_pat| {
                primary_pat
                    .to_ground_answer()
                    .and_then(|ground| compare_answer_terms_with_hooks(&ground, ans, sort_hooks))
                    .unwrap_or_else(|| StructuralDiff {
                        path: vec!["answer".to_owned()],
                        expected: primary_pat.display_compact(),
                        actual: ans.display_compact(),
                        reason: "actual answer did not match expected ruling pattern".to_owned(),
                    })
            },
        );

    RulingJudgment {
        determination: Determination::DoesNotHold,
        waived: false,
        waiver_lapsed: false,
        relation: Relation::StructuralEqual,
        difference: Some(diff),
        answer_kind: kind,
    }
}

// -------------------------------------------------------------------------------------------------
// FlowConfig Loader (FLOW.toml, LEGACY-FLOW.toml, and kayo.toml)
// -------------------------------------------------------------------------------------------------

/// `[spec]` section of a flow manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowSpecConfig {
    /// Entry `.k` source file (resolved against manifest directory).
    pub entry: PathBuf,
    /// Original relative entry filename from the manifest.
    pub entry_relative: PathBuf,
    /// Main semantic module name.
    pub main_module: String,
    /// Optional syntax module name (for example a custom grammar module).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub syntax_module: Option<String>,
    /// Additional include directories searched for `requires`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub include_dirs: Vec<PathBuf>,
    /// Optional literate Markdown selector.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub md_selector: Option<String>,
    /// Critical-pair findings assumed joined.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assume_joined: Vec<String>,
}

/// `[budget]` section of a flow manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowBudgetConfig {
    /// Declared per-run memory hint in MiB.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub memory_mb: Option<u64>,
    /// Wall clock cap per run in milliseconds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub time_ms: Option<u64>,
    /// Maximum rewrite step depth.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_depth: Option<u64>,
    /// Baseline visited-state work cap.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub baseline_max_work: Option<u64>,
    /// Baseline poll bound.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub baseline_max_polls: Option<u64>,
    /// Mutant work multiplier relative to baseline polls (defaults to 5 when omitted).
    pub work_factor: u64,
    /// Optional SMT solver resource limit (`rlimit`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub smt_resource_limit: Option<u64>,
    /// Declared peak memory of resolving a single mutant in MiB.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resolve_memory_mb: Option<u64>,
}

impl Default for FlowBudgetConfig {
    fn default() -> Self {
        Self {
            memory_mb: None,
            time_ms: None,
            max_depth: None,
            baseline_max_work: None,
            baseline_max_polls: None,
            work_factor: DEFAULT_WORK_FACTOR,
            smt_resource_limit: None,
            resolve_memory_mb: None,
        }
    }
}

/// Declared end classifier (`[[end]]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclaredEnd {
    /// End class (`"finished"`, `"refused"`, `"incomplete"`).
    pub class: String,
    /// Specification predicate function name (for example `"answerFinished"`).
    pub function: String,
    /// Optional reason extractor function name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// `true` when this end marks an incomplete coverage gap (`unsupported(_)`).
    #[serde(default)]
    pub incomplete: bool,
}

/// `[run]` configuration flags.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowRunConfig {
    /// Whether determinacy host-read checking is enabled.
    #[serde(default)]
    pub determinacy: bool,
    /// Whether a mutation campaign stops a row at its first kill across projections.
    #[serde(default)]
    pub executed_cells_only: bool,
    /// Whether agreement pruning is enabled.
    #[serde(default)]
    pub prune: bool,
}

/// Determinacy invariance pair (`[[same_theory]]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SameTheoryPair {
    /// First case identifier.
    pub left: String,
    /// Second case identifier.
    pub right: String,
    /// Stated invariance relation (`"reorder"`, `"reprint"`, etc.).
    pub relation: String,
    /// When `true`, a ticket (`unsupported(_)`) on one side and a non-ticket answer on the other
    /// side is reported as a disagreement rather than exempted. Defaults to `false`.
    #[serde(default)]
    pub same_kind: bool,
    /// When `true`, `done(Fs)` answers are compared by exact parsed form (skipping hooked-sort
    /// domain-value canonicalization) so distinct spellings of one element disagree. Defaults to
    /// `false`.
    #[serde(default)]
    pub same_spelling: bool,
}

/// Single case input value (`{ "$file" = ... }` or inline string).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CaseInput {
    /// Path to a file on disk holding the input text.
    File(PathBuf),
    /// Inline UTF-8 input text.
    Inline(String),
}

impl CaseInput {
    /// Reads the input's UTF-8 text.
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] if a file-backed input cannot be read.
    pub fn load_text(&self) -> Result<String, CheckError> {
        match self {
            Self::File(path) => Ok(fs::read_to_string(path)?),
            Self::Inline(text) => Ok(text.clone()),
        }
    }
}

/// Discovered corpus case ready for live evaluation and ruling judgment.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowCase {
    /// Canonical forward-slash identifier relative to `corpus_root`.
    pub id: String,
    /// Optional filesystem path to the case document (`.toml`) or program file.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub case_path: Option<PathBuf>,
    /// Case configuration inputs (`DEF`, `PGM`, `MODULE`, `READINGS`, or general `$VAR` names).
    pub inputs: BTreeMap<String, CaseInput>,
    /// Parsed structural ruling (`[expect] ends`), if present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ruling: Option<Ruling>,
    /// Optional explicit start sort for inline/file programs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub start_sort: Option<String>,
}

/// Complete loaded flow configuration covering `FLOW.toml`, `LEGACY-FLOW.toml`, and `kayo.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowConfig {
    /// Directory containing the loaded manifest file.
    pub manifest_dir: PathBuf,
    /// Resolved corpus root directory.
    pub corpus_root: PathBuf,
    /// Specification metadata.
    pub spec: FlowSpecConfig,
    /// Execution budget limits.
    pub budget: FlowBudgetConfig,
    /// Declared specification ends.
    pub ends: Vec<DeclaredEnd>,
    /// Declared observation projections.
    pub projections: Vec<FlowProjection>,
    /// Deterministically sorted, deduplicated corpus cases.
    pub cases: Vec<FlowCase>,
    /// Active expectation and mutation waivers.
    pub waivers: Vec<Waiver>,
    /// Programs that owe a value (`OWED.toml`).
    pub owed: BTreeSet<String>,
    /// Programs judged directly by their ruling document (`RULED.toml`).
    pub ruled: BTreeMap<String, RuledWhy>,
    /// Boundary classification per program (`BOUNDARY.toml`).
    pub boundary: BTreeMap<String, BoundaryStatus>,
    /// Determinacy invariance pairs (`[[same_theory]]`).
    pub same_theory: Vec<SameTheoryPair>,
    /// Execution mode flags (`[run]`).
    pub run: FlowRunConfig,
    /// Corpus `<answer>` shape validator applied to every finished `done(_)` answer.
    #[serde(skip)]
    pub answer_shape: Option<AnswerShapeCheck>,
}

/// Corpus-specific `<answer>` shape validator, installed by the corpus loader.
///
/// The gate applies it to every finished `done(_)` answer, baseline and mutant alike. A violation
/// is `DoesNotHold` whatever the ruling says: a ruling constrains values, not shape, so a wildcard
/// end such as `done(_)` never vouches for a malformed set.
#[derive(Clone, Copy)]
pub struct AnswerShapeCheck {
    name: &'static str,
    violation: fn(&AnswerTerm) -> Option<String>,
}

impl AnswerShapeCheck {
    /// Names `violation` (which returns `Some(reason)` for a malformed answer) as `name`.
    #[must_use]
    pub const fn new(name: &'static str, violation: fn(&AnswerTerm) -> Option<String>) -> Self {
        Self { name, violation }
    }

    /// Stable name of this validator; validators compare equal by name.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// Returns the shape violation of `answer`, if any.
    #[must_use]
    pub fn violation(&self, answer: &AnswerTerm) -> Option<String> {
        (self.violation)(answer)
    }
}

impl PartialEq for AnswerShapeCheck {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}

impl Eq for AnswerShapeCheck {}

impl std::fmt::Debug for AnswerShapeCheck {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("AnswerShapeCheck").field(&self.name).finish()
    }
}

/// The finished-answer shape violation `check` reports, as a structural difference.
fn answer_shape_difference(
    check: Option<AnswerShapeCheck>,
    stop: StopReason,
    answer: Option<&AnswerTerm>,
) -> Option<StructuralDiff> {
    let check = check?;
    let answer = answer?;
    if stop != StopReason::Finished || answer.answer_kind() != AnswerKind::Finals {
        return None;
    }
    let reason = check.violation(answer)?;
    Some(StructuralDiff {
        path: vec!["answer".to_owned()],
        expected: "a well-shaped `done(Set)` answer".to_owned(),
        actual: answer.to_expect_cell(),
        reason: format!("{}: {reason}", check.name()),
    })
}

/// Parameters for deriving corpus boundary, owed, and ruled ledgers via [`FlowDerivationProvider`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FlowBoundaryRequest {
    /// Optional ticket name marking inadmissible reading blocks.
    pub inadmissible_ticket: Option<String>,
    /// Excluded text identifiers configured in `[boundary]`.
    pub exclude_texts: Vec<String>,
    /// Optional flag controlling whether case entries are included in boundary derivation.
    pub include_cases: Option<bool>,
    /// Optional CAS directory for caching derived boundary results.
    pub cas_dir: Option<PathBuf>,
}

/// Derived boundary, owed, and ruled ledgers returned by [`FlowDerivationProvider`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DerivedBoundaryLedger {
    /// Per-program boundary classifications.
    pub entries: BTreeMap<String, BoundaryStatus>,
    /// Program identifiers whose argued values are owed.
    pub owed: BTreeSet<String>,
    /// Program identifiers ruled directly by their end documents.
    pub ruled: BTreeMap<String, RuledWhy>,
}

/// Per-case metadata returned alongside a [`FlowCase`] by [`EndSourceDeriver`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedEndMeta {
    /// Boundary classification for the program directory.
    pub boundary: BoundaryStatus,
    /// Optional ruled classification when judged directly by its document.
    pub ruled_why: Option<RuledWhy>,
    /// `true` when this case owes its argued value.
    pub owes_value: bool,
}

/// Stateful per-manifest deriver producing [`FlowCase`] entries from end-specification documents.
pub trait EndSourceDeriver {
    /// Derives all cases and metadata from `end_source_path`.
    ///
    /// # Errors
    /// Returns [`CheckError`] on I/O, parse, or schema errors.
    fn derive_cases(
        &self,
        end_source_path: &Path,
    ) -> Result<Vec<(FlowCase, DerivedEndMeta)>, CheckError>;
}

/// Pluggable corpus-specific derivation hook for [`FlowConfig`].
///
/// Allows isolated corpus crates (such as `kayo-kore-corpus`) to supply derived boundary/owed/ruled
/// ledgers and `end.toml`/`entry.toml` ruling synthesis without coupling `kayo-check` to any
/// specific specification's corpus conventions.
pub trait FlowDerivationProvider {
    /// Computes derived boundary, owed, and ruled ledgers for `corpus_root`.
    ///
    /// # Errors
    /// Returns [`CheckError`] on I/O or corpus analysis failures.
    fn derive_boundary_ledger(
        &self,
        corpus_root: &Path,
        request: &FlowBoundaryRequest,
    ) -> Result<DerivedBoundaryLedger, CheckError>;

    /// Initializes a stateful [`EndSourceDeriver`] for `corpus_root`.
    ///
    /// # Errors
    /// Returns [`CheckError`] if shared corpus tables fail to load.
    fn prepare_end_deriver(
        &self,
        corpus_root: &Path,
        boundary: &BTreeMap<String, BoundaryStatus>,
        inadmissible_ticket: Option<&str>,
    ) -> Result<Box<dyn EndSourceDeriver>, CheckError>;
}

impl FlowConfig {
    /// Loads and resolves a `FLOW.toml`, `LEGACY-FLOW.toml`, or `kayo.toml` manifest from disk.
    ///
    /// # Errors
    /// Returns [`CheckError`] on I/O, TOML decode, or malformed ruling/ledger errors.
    pub fn load(manifest_path: &Path) -> Result<Self, CheckError> {
        Self::load_with_provider(manifest_path, None, None)
    }

    /// Loads and resolves a flow manifest from disk with an optional CAS directory and
    /// corpus-specific [`FlowDerivationProvider`].
    ///
    /// `cas_dir = None` keeps the manifest default (`[boundary] cas_dir`, else an existing
    /// `<manifest>/.kayo`); use [`Self::load_with_cache`] with [`CacheMode::Disabled`] to forbid
    /// every persistent cache.
    ///
    /// # Errors
    /// Returns [`CheckError`] on I/O, TOML decode, or malformed ruling/ledger errors.
    pub fn load_with_provider(
        manifest_path: &Path,
        cas_dir: Option<&Path>,
        provider: Option<&dyn FlowDerivationProvider>,
    ) -> Result<Self, CheckError> {
        let cache = cas_dir.map(|dir| CacheMode::Dir(dir.to_path_buf()));
        Self::load_resolved(manifest_path, cache.as_ref(), provider)
    }

    /// Loads and resolves a flow manifest from disk under an explicit cache decision.
    ///
    /// [`CacheMode::Disabled`] (`--no-cache`) never reads or writes a CAS: neither the
    /// manifest's `[boundary] cas_dir` nor a repository-relative `.kayo/` is consulted.
    ///
    /// # Errors
    /// Returns [`CheckError`] on I/O, TOML decode, or malformed ruling/ledger errors.
    pub fn load_with_cache(
        manifest_path: &Path,
        cache: &CacheMode,
        provider: Option<&dyn FlowDerivationProvider>,
    ) -> Result<Self, CheckError> {
        Self::load_resolved(manifest_path, Some(cache), provider)
    }

    fn load_resolved(
        manifest_path: &Path,
        cache: Option<&CacheMode>,
        provider: Option<&dyn FlowDerivationProvider>,
    ) -> Result<Self, CheckError> {
        let content = fs::read_to_string(manifest_path)?;
        let manifest_dir = manifest_path
            .parent()
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
        Self::from_toml_str_resolved(&content, &manifest_dir, cache, provider)
    }

    /// Parses a flow manifest string using `manifest_dir` as the base for relative paths.
    ///
    /// # Errors
    /// Returns [`CheckError`] on TOML decode, case loading, or ledger parsing errors.
    pub fn from_toml_str(content: &str, manifest_dir: &Path) -> Result<Self, CheckError> {
        Self::from_toml_str_with_provider(content, manifest_dir, None, None)
    }

    /// Parses a flow manifest string using `manifest_dir` as the base for relative paths, an
    /// optional CAS directory, and an optional corpus-specific [`FlowDerivationProvider`].
    ///
    /// `cas_dir = None` keeps the manifest default; see [`Self::load_with_provider`].
    ///
    /// # Errors
    /// Returns [`CheckError`] on TOML decode, case loading, or ledger parsing errors.
    pub fn from_toml_str_with_provider(
        content: &str,
        manifest_dir: &Path,
        cas_dir: Option<&Path>,
        provider: Option<&dyn FlowDerivationProvider>,
    ) -> Result<Self, CheckError> {
        let cache = cas_dir.map(|dir| CacheMode::Dir(dir.to_path_buf()));
        Self::from_toml_str_resolved(content, manifest_dir, cache.as_ref(), provider)
    }

    /// Parses a flow manifest string under an explicit cache decision; see
    /// [`Self::load_with_cache`].
    ///
    /// # Errors
    /// Returns [`CheckError`] on TOML decode, case loading, or ledger parsing errors.
    pub fn from_toml_str_with_cache(
        content: &str,
        manifest_dir: &Path,
        cache: &CacheMode,
        provider: Option<&dyn FlowDerivationProvider>,
    ) -> Result<Self, CheckError> {
        Self::from_toml_str_resolved(content, manifest_dir, Some(cache), provider)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "parses all top-level FLOW.toml / LEGACY-FLOW.toml / kayo.toml sections cohesively"
    )]
    fn from_toml_str_resolved(
        content: &str,
        manifest_dir: &Path,
        cache: Option<&CacheMode>,
        provider: Option<&dyn FlowDerivationProvider>,
    ) -> Result<Self, CheckError> {
        let raw: RawFlowManifest = toml::from_str(content)
            .map_err(|err| CheckError::Serialization(format!("flow manifest decode: {err}")))?;

        let corpus_root = raw
            .corpus
            .as_ref()
            .and_then(|c| c.root.as_deref())
            .map_or_else(|| manifest_dir.to_path_buf(), |rel| manifest_dir.join(rel));

        let spec = FlowSpecConfig {
            entry: manifest_dir.join(&raw.spec.entry),
            entry_relative: raw.spec.entry,
            main_module: raw.spec.main_module,
            syntax_module: raw.spec.syntax_module,
            include_dirs: raw
                .spec
                .include_dirs
                .into_iter()
                .map(|dir| manifest_dir.join(dir))
                .collect(),
            md_selector: raw.spec.md_selector,
            assume_joined: raw.spec.assume_joined,
        };

        let budget = raw.budget.map_or_else(FlowBudgetConfig::default, |b| {
            FlowBudgetConfig {
                memory_mb: b.memory_mb,
                time_ms: b.time_ms,
                max_depth: b.max_depth,
                baseline_max_work: b.baseline_max_work,
                baseline_max_polls: b.baseline_max_polls,
                work_factor: b.work_factor.unwrap_or(DEFAULT_WORK_FACTOR),
                smt_resource_limit: b.smt_resource_limit,
                resolve_memory_mb: b.resolve_memory_mb,
            }
        });

        let ends = raw
            .end
            .into_iter()
            .map(|e| DeclaredEnd {
                class: e.class,
                function: e.function,
                reason: e.reason,
                incomplete: e.incomplete,
            })
            .collect();

        let mut explicit_boundary_path: Option<PathBuf> = None;
        let mut projection_boundary_derived = false;
        let projections = raw
            .projection
            .into_iter()
            .map(|p| {
                if let Some(ref b) = p.boundary {
                    if b == "derived" {
                        projection_boundary_derived = true;
                    } else if explicit_boundary_path.is_none() {
                        explicit_boundary_path = Some(manifest_dir.join(b));
                    }
                }
                match p.kind.as_str() {
                    "end" => FlowProjection::End {
                        name: p.name,
                        compare: p.compare,
                        domain: p.domain,
                        boundary: p.boundary,
                    },
                    "accepts" => FlowProjection::Accepts {
                        name: p.name,
                        domain: p.domain,
                    },
                    "cell" => FlowProjection::Cell {
                        name: p.name,
                        target: p.target.unwrap_or_else(|| "answer".to_owned()),
                    },
                    _ => FlowProjection::Classify {
                        name: p.name,
                        target: p.target.unwrap_or_else(|| p.kind.clone()),
                    },
                }
            })
            .collect();

        let mut waivers = Vec::with_capacity(raw.waiver.len());
        for w in raw.waiver {
            let kind = match w.check.as_str() {
                "expectation" => WaiverKind::Expectation,
                "mutation" => WaiverKind::Mutation,
                other => {
                    return Err(CheckError::Serialization(format!(
                        "unknown [[waiver]] check kind `{other}`"
                    )));
                }
            };
            let waiver_ctx = w
                .program
                .as_deref()
                .or(w.mutation.as_deref())
                .unwrap_or("waiver");
            if kind == WaiverKind::Expectation && w.reaches.is_none() {
                return Err(CheckError::Serialization(format!(
                    "expectation waiver `{waiver_ctx}` has no `reaches`: an expectation waiver must name the end it settles at"
                )));
            }
            let reaches = w
                .reaches
                .map(|r| parse_raw_ruling_for(&format!("waiver `{waiver_ctx}`"), r))
                .transpose()?;
            waivers.push(Waiver {
                kind,
                program: w.program,
                mutation: w.mutation,
                reaches,
                cites: w.cites,
                ticket: w.ticket,
                reason: w.reason,
                while_waived: w.while_waived,
            });
        }

        let boundary_sec = raw.boundary.as_ref();
        let boundary_derived = projection_boundary_derived
            || boundary_sec
                .is_some_and(|b| b.derived || b.programs.as_deref() == Some("derived"));
        let owed_derived = raw
            .owed
            .as_ref()
            .is_some_and(|o| o.programs.as_os_str() == "derived");
        let ruled_derived = raw
            .ruled
            .as_ref()
            .is_some_and(|r| r.programs.as_os_str() == "derived");
        let inadmissible_ticket = boundary_sec
            .and_then(|b| b.inadmissible_ticket.as_deref())
            .map(ToOwned::to_owned);

        let derived_ledger = if boundary_derived || owed_derived || ruled_derived {
            let Some(derivation) = provider else {
                return Err(CheckError::Serialization(
                    "flow manifest requests derived boundary/owed/ruled ledgers, which requires a corpus derivation provider".to_owned(),
                ));
            };
            let resolved_cas = resolve_boundary_cas(
                cache,
                boundary_sec.and_then(|b| b.cas_dir.as_deref()),
                manifest_dir,
            );
            let request = FlowBoundaryRequest {
                inadmissible_ticket: inadmissible_ticket.clone(),
                exclude_texts: boundary_sec
                    .map(|sec| sec.exclude_texts.clone())
                    .unwrap_or_default(),
                include_cases: boundary_sec.and_then(|sec| sec.include_cases),
                cas_dir: resolved_cas,
            };
            Some(derivation.derive_boundary_ledger(&corpus_root, &request)?)
        } else {
            None
        };

        let mut owed = if owed_derived || (raw.owed.is_none() && boundary_derived) {
            derived_ledger
                .as_ref()
                .map(|ledger| ledger.owed.clone())
                .unwrap_or_default()
        } else if let Some(owed_sec) = raw.owed {
            load_owed_ledger(&manifest_dir.join(owed_sec.programs))?
        } else {
            BTreeSet::new()
        };

        let mut ruled = if ruled_derived || (raw.ruled.is_none() && boundary_derived) {
            derived_ledger
                .as_ref()
                .map(|ledger| ledger.ruled.clone())
                .unwrap_or_default()
        } else if let Some(ruled_sec) = raw.ruled {
            load_ruled_ledger(&manifest_dir.join(ruled_sec.programs))?
        } else {
            BTreeMap::new()
        };

        let mut boundary = if boundary_derived {
            derived_ledger
                .as_ref()
                .map(|ledger| ledger.entries.clone())
                .unwrap_or_default()
        } else {
            let section_path = boundary_sec
                .and_then(|b| b.programs.as_deref())
                .filter(|p| *p != "derived")
                .map(|p| manifest_dir.join(p));
            let boundary_path = section_path.or(explicit_boundary_path).or_else(|| {
                let candidate = manifest_dir.join("BOUNDARY.toml");
                candidate.is_file().then_some(candidate)
            });
            if let Some(path) = boundary_path {
                load_boundary_ledger(&path)?
            } else {
                BTreeMap::new()
            }
        };

        let same_theory = raw
            .same_theory
            .into_iter()
            .enumerate()
            .map(|(row, st)| same_theory_pair(row, st))
            .collect::<Result<Vec<_>, _>>()?;

        let run = raw.run.map_or_else(FlowRunConfig::default, |r| FlowRunConfig {
            determinacy: r.determinacy,
            executed_cells_only: r.executed_cells_only,
            prune: r.prune,
        });

        let cases = discover_flow_cases(
            &corpus_root,
            &raw.program,
            &mut boundary,
            &mut owed,
            &mut ruled,
            inadmissible_ticket.as_deref(),
            provider,
        )?;

        Ok(Self {
            manifest_dir: manifest_dir.to_path_buf(),
            corpus_root,
            spec,
            budget,
            ends,
            projections,
            cases,
            waivers,
            owed,
            ruled,
            boundary,
            same_theory,
            run,
            answer_shape: None,
        })
    }

    /// Installs the corpus `<answer>` shape validator.
    #[must_use]
    pub fn with_answer_shape(mut self, check: AnswerShapeCheck) -> Self {
        self.answer_shape = Some(check);
        self
    }

    /// Looks up the `BOUNDARY.toml` status for a case identifier (checking exact ID and parent dir).
    #[must_use]
    pub fn boundary_status(&self, case_id: &str) -> Option<BoundaryStatus> {
        if let Some(&status) = self.boundary.get(case_id) {
            return Some(status);
        }
        let dir = case_id.rsplit_once('/').map_or(case_id, |(prefix, _)| prefix);
        self.boundary.get(dir).copied()
    }

    /// Looks up an active expectation waiver for `case_id`.
    #[must_use]
    pub fn expectation_waiver(&self, case_id: &str) -> Option<&Waiver> {
        self.waivers
            .iter()
            .find(|w| w.kind == WaiverKind::Expectation && w.program.as_deref() == Some(case_id))
    }

    /// Looks up an active mutation waiver for `mutation_id`.
    #[must_use]
    pub fn mutation_waiver(&self, mutation_id: &str) -> Option<&Waiver> {
        self.waivers
            .iter()
            .find(|w| w.kind == WaiverKind::Mutation && w.mutation.as_deref() == Some(mutation_id))
    }

    /// Builds the [`KCompileRequest`] compiling this flow's `[spec]` from disk.
    #[must_use]
    pub fn compile_request(&self) -> KCompileRequest {
        KCompileRequest {
            sources: KSourceSet::Disk,
            main_file: self.spec.entry.clone(),
            main_module: self.spec.main_module.clone(),
            syntax_module: self.spec.syntax_module.clone(),
            include_dirs: self.spec.include_dirs.clone(),
            emit_standard_kore: false,
        }
    }
}

// Raw TOML deserialization structs (accepting FLOW.toml, LEGACY-FLOW.toml, and kayo.toml cleanly)

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawFlowManifest {
    spec: RawSpecSection,
    #[serde(default)]
    corpus: Option<RawCorpusSection>,
    #[serde(default)]
    budget: Option<RawBudgetSection>,
    #[expect(dead_code, reason = "validated as known manifest section")]
    #[serde(default)]
    citations: Option<RawCitationsSection>,
    #[expect(dead_code, reason = "validated as known manifest section")]
    #[serde(default)]
    coverage: Option<RawCoverageSection>,
    #[serde(default)]
    end: Vec<RawEndEntry>,
    #[serde(default)]
    projection: Vec<RawProjectionEntry>,
    #[serde(default)]
    program: Vec<RawProgramEntry>,
    #[serde(default)]
    waiver: Vec<RawWaiverEntry>,
    #[serde(default)]
    owed: Option<RawLedgerRef>,
    #[serde(default)]
    ruled: Option<RawLedgerRef>,
    #[serde(default)]
    boundary: Option<RawBoundarySection>,
    #[serde(default)]
    same_theory: Vec<RawSameTheoryEntry>,
    #[serde(default)]
    run: Option<RawRunSection>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCitationsSection {
    #[expect(dead_code, reason = "validated as known manifest field")]
    #[serde(default)]
    form: Option<String>,
    #[expect(dead_code, reason = "validated as known manifest field")]
    #[serde(default)]
    required: bool,
    #[expect(dead_code, reason = "validated as known manifest field")]
    #[serde(default)]
    pattern: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCoverageSection {
    #[expect(dead_code, reason = "validated as known manifest field")]
    #[serde(default)]
    depth: Option<u64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawBoundarySection {
    #[serde(default)]
    derived: bool,
    #[serde(default)]
    programs: Option<String>,
    #[serde(default)]
    exclude_texts: Vec<String>,
    #[serde(default)]
    inadmissible_ticket: Option<String>,
    #[serde(default)]
    cas_dir: Option<PathBuf>,
    #[serde(default)]
    include_cases: Option<bool>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSpecSection {
    entry: PathBuf,
    main_module: String,
    #[serde(default)]
    syntax_module: Option<String>,
    #[serde(default)]
    include_dirs: Vec<PathBuf>,
    #[serde(default)]
    md_selector: Option<String>,
    #[serde(default)]
    assume_joined: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCorpusSection {
    #[serde(default)]
    root: Option<PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawBudgetSection {
    #[serde(default)]
    memory_mb: Option<u64>,
    #[serde(default)]
    time_ms: Option<u64>,
    #[serde(default)]
    max_depth: Option<u64>,
    #[serde(default)]
    baseline_max_work: Option<u64>,
    #[serde(default)]
    baseline_max_polls: Option<u64>,
    #[serde(default)]
    work_factor: Option<u64>,
    #[serde(default)]
    smt_resource_limit: Option<u64>,
    #[serde(default)]
    resolve_memory_mb: Option<u64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawEndEntry {
    class: String,
    function: String,
    #[serde(default)]
    reason: Option<String>,
    #[serde(default)]
    incomplete: bool,
    #[expect(dead_code, reason = "validated as known manifest field")]
    #[serde(default)]
    facts: BTreeMap<String, String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawProjectionEntry {
    name: String,
    kind: String,
    #[serde(default)]
    compare: Vec<String>,
    #[serde(default)]
    target: Option<String>,
    #[serde(default)]
    domain: Option<String>,
    #[serde(default)]
    boundary: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawProgramEntry {
    #[serde(default)]
    cases: Option<String>,
    #[serde(default)]
    files: Option<String>,
    #[serde(default)]
    exclude: Vec<String>,
    #[serde(default)]
    id: Option<String>,
    #[serde(default)]
    file: Option<String>,
    #[serde(default)]
    text: Option<String>,
    #[serde(default)]
    variables: BTreeMap<String, RawInputValue>,
    #[serde(default)]
    start_sort: Option<String>,
    #[serde(default)]
    expect: Option<RawExpectSection>,
    /// Explicit opt-in for `cases` documents that carry no ruling: without it, a case document
    /// with no `[expect]` and no sibling `end.toml`/`entry.toml` fails to load (it would hold
    /// vacuously).
    #[serde(default)]
    unruled: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawWaiverEntry {
    check: String,
    #[serde(default)]
    program: Option<String>,
    #[serde(default)]
    mutation: Option<String>,
    #[serde(default)]
    reaches: Option<RawExpectSection>,
    #[serde(default)]
    cites: Option<String>,
    #[serde(default)]
    ticket: Option<String>,
    reason: String,
    #[serde(default)]
    while_waived: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLedgerRef {
    programs: PathBuf,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSameTheoryEntry {
    #[serde(default)]
    program: Option<String>,
    #[serde(default)]
    same_theory_as: Option<String>,
    #[serde(default)]
    left: Option<String>,
    #[serde(default)]
    right: Option<String>,
    #[serde(default)]
    programs: Vec<String>,
    #[serde(default)]
    relation: Option<String>,
    #[serde(default)]
    same_kind: bool,
    #[serde(default)]
    same_spelling: bool,
}

/// Chooses the CAS for derived boundary ledgers.
///
/// An explicit caller decision is final: [`CacheMode::Disabled`] yields `None` and
/// [`CacheMode::Dir`] its directory. Only a caller with no decision (`None`) falls back to the
/// manifest's `[boundary] cas_dir`, then to an existing `<manifest>/.kayo`.
fn resolve_boundary_cas(
    cache: Option<&CacheMode>,
    declared: Option<&Path>,
    manifest_dir: &Path,
) -> Option<PathBuf> {
    match cache {
        Some(mode) => mode.dir().map(Path::to_path_buf),
        None => declared.map(|dir| manifest_dir.join(dir)).or_else(|| {
            let dot_kayo = manifest_dir.join(".kayo");
            dot_kayo.is_dir().then_some(dot_kayo)
        }),
    }
}

fn same_theory_pair(row: usize, st: RawSameTheoryEntry) -> Result<SameTheoryPair, CheckError> {
    let malformed = |why: &str| {
        CheckError::Serialization(format!(
            "[[same_theory]] row {}: {why}; write either `program`/`same_theory_as` (or `left`/`right`) or `programs = [a, b]`",
            row + 1
        ))
    };
    if st.program.is_some() && st.left.is_some() {
        return Err(malformed("both `program` and `left` name the left case"));
    }
    if st.same_theory_as.is_some() && st.right.is_some() {
        return Err(malformed("both `same_theory_as` and `right` name the right case"));
    }
    let left = st.program.or(st.left);
    let right = st.same_theory_as.or(st.right);
    let (left, right) = match (left, right, st.programs.as_slice()) {
        (Some(left), Some(right), []) => (left, right),
        (None, None, [left, right]) => (left.clone(), right.clone()),
        (None, None, []) => return Err(malformed("no cases named")),
        (None, None, programs) => {
            return Err(malformed(&format!(
                "`programs` lists {} case(s), not exactly 2",
                programs.len()
            )));
        }
        (Some(_), Some(_), _) => return Err(malformed("mixes a named pair with `programs`")),
        (Some(_), None, _) | (None, Some(_), _) => {
            return Err(malformed("names only one side of the pair"));
        }
    };
    if left == right {
        return Err(malformed(&format!("pairs case `{left}` with itself")));
    }
    Ok(SameTheoryPair {
        left,
        right,
        relation: st.relation.unwrap_or_else(|| "same_theory".to_owned()),
        same_kind: st.same_kind,
        same_spelling: st.same_spelling,
    })
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawRunSection {
    #[serde(default)]
    determinacy: bool,
    #[serde(default)]
    executed_cells_only: bool,
    #[serde(default)]
    prune: bool,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum RawInputValue {
    Inline(String),
    FileRef {
        #[serde(rename = "$file")]
        file: String,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawExpectSection {
    #[serde(default)]
    ends: Vec<RawExpectEnd>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawExpectEnd {
    #[serde(default)]
    cells: BTreeMap<String, String>,
    #[serde(default)]
    requires: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCaseDocument {
    #[serde(default)]
    inputs: BTreeMap<String, RawInputValue>,
    #[serde(default)]
    expect: Option<RawExpectSection>,
    #[serde(default)]
    start_sort: Option<String>,
}

fn parse_raw_ruling_for(context: &str, raw: RawExpectSection) -> Result<Ruling, CheckError> {
    let mut ends = Vec::with_capacity(raw.ends.len());
    for (end_idx, end) in raw.ends.into_iter().enumerate() {
        let mut cells = BTreeMap::new();
        for (cell_name, kast_src) in end.cells {
            let pat = parse_ruling_pattern(&kast_src).map_err(|err| {
                CheckError::Serialization(format!(
                    "{context}: [expect] end[{end_idx}] cell `{cell_name}`: {err}"
                ))
            })?;
            cells.insert(cell_name, pat);
        }
        let requires = end
            .requires
            .as_deref()
            .map(|src| {
                parse_ruling_predicate(src).map_err(|err| {
                    CheckError::Serialization(format!(
                        "{context}: [expect] end[{end_idx}] requires: {err}"
                    ))
                })
            })
            .transpose()?;
        ends.push(RulingEnd { cells, requires });
    }
    Ok(Ruling { ends })
}

fn resolve_input_value(base_dir: &Path, raw: RawInputValue) -> CaseInput {
    match raw {
        RawInputValue::Inline(s) => CaseInput::Inline(s),
        RawInputValue::FileRef { file } => CaseInput::File(base_dir.join(file)),
    }
}

fn load_case_document(corpus_root: &Path, path: &Path) -> Result<FlowCase, CheckError> {
    let content = fs::read_to_string(path)?;
    let raw: RawCaseDocument = toml::from_str(&content).map_err(|err| {
        CheckError::Serialization(format!("case document `{}` decode: {err}", path.display()))
    })?;
    let case_dir = path.parent().unwrap_or(corpus_root);
    let mut inputs = BTreeMap::new();
    for (k, v) in raw.inputs {
        inputs.insert(k, resolve_input_value(case_dir, v));
    }
    let id = relative_forward_slash(corpus_root, path);
    let ruling = raw
        .expect
        .map(|e| parse_raw_ruling_for(&id, e))
        .transpose()?;
    Ok(FlowCase {
        id,
        case_path: Some(path.to_path_buf()),
        inputs,
        ruling,
        start_sort: raw.start_sort,
    })
}

fn unruled_case_error(case_id: &str) -> CheckError {
    CheckError::Serialization(format!(
        "case `{case_id}` has no `[expect]` and no sibling `end.toml`/`entry.toml`, so it has no ruling and would hold vacuously; add an oracle or set `unruled = true` on its `[[program]]` entry"
    ))
}

fn dir_has_kore_k_toml(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    for entry in entries.flatten() {
        if let Some(name) = entry.file_name().to_str()
            && name.starts_with("kore-k")
            && Path::new(name)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("toml"))
            && entry.path().is_file()
        {
            return true;
        }
    }
    false
}

#[expect(
    clippy::too_many_lines,
    reason = "discovers explicit case documents, end.toml/entry.toml sources, auto-discovered end.toml controls, and inline cases"
)]
fn discover_flow_cases(
    corpus_root: &Path,
    entries: &[RawProgramEntry],
    boundary: &mut BTreeMap<String, BoundaryStatus>,
    owed: &mut BTreeSet<String>,
    ruled: &mut BTreeMap<String, RuledWhy>,
    inadmissible_ticket: Option<&str>,
    provider: Option<&dyn FlowDerivationProvider>,
) -> Result<Vec<FlowCase>, CheckError> {
    let mut by_id: BTreeMap<String, FlowCase> = BTreeMap::new();
    let mut deriver: Option<Box<dyn EndSourceDeriver>> = None;

    let ensure_deriver = |slot: &mut Option<Box<dyn EndSourceDeriver>>,
                          boundary_ref: &BTreeMap<String, BoundaryStatus>|
     -> Result<(), CheckError> {
        if slot.is_none() {
            let Some(p) = provider else {
                return Err(CheckError::Serialization(
                    "flow manifest requires end-document derivation, which requires a corpus derivation provider".to_owned(),
                ));
            };
            *slot = Some(p.prepare_end_deriver(corpus_root, boundary_ref, inadmissible_ticket)?);
        }
        Ok(())
    };

    for entry in entries {
        if let Some(pattern) = &entry.cases {
            let paths = expand_glob(corpus_root, pattern, &entry.exclude)?;
            let is_end_source_glob = pattern.ends_with("/end.toml")
                || pattern == "end.toml"
                || pattern.ends_with("/entry.toml")
                || pattern == "entry.toml";
            if is_end_source_glob {
                ensure_deriver(&mut deriver, boundary)?;
                let active_deriver = deriver.as_deref().ok_or_else(|| {
                    CheckError::StoreIntegrity("derivation provider missing".to_owned())
                })?;
                for path in paths {
                    for (case, derived) in active_deriver.derive_cases(&path)? {
                        let prog_dir = case
                            .id
                            .rsplit_once('/')
                            .map_or(case.id.as_str(), |(prefix, _)| prefix)
                            .to_owned();
                        boundary.entry(prog_dir).or_insert(derived.boundary);
                        if derived.owes_value {
                            owed.insert(case.id.clone());
                        }
                        if let Some(why) = derived.ruled_why {
                            ruled.entry(case.id.clone()).or_insert(why);
                        }
                        by_id.entry(case.id.clone()).or_insert(case);
                    }
                }
            } else {
                for path in paths {
                    let mut case = load_case_document(corpus_root, &path)?;
                    if case.ruling.is_none()
                        && let Some(dir) = path.parent()
                    {
                        let sibling_source = [dir.join("end.toml"), dir.join("entry.toml")]
                            .into_iter()
                            .find(|candidate| candidate.is_file());
                        if let Some(end_path) = sibling_source {
                            ensure_deriver(&mut deriver, boundary)?;
                            let active_deriver = deriver.as_deref().ok_or_else(|| {
                                CheckError::StoreIntegrity("derivation provider missing".to_owned())
                            })?;
                            let derived_entries = active_deriver.derive_cases(&end_path)?;
                            let matched = derived_entries
                                .into_iter()
                                .find(|(derived_case, _)| derived_case.id == case.id);
                            let Some((derived_case, meta)) = matched else {
                                return Err(CheckError::Serialization(format!(
                                    "case `{}` has no `[expect]` and sibling `{}` defines no matching end for it",
                                    case.id,
                                    end_path.display()
                                )));
                            };
                            if derived_case.ruling.is_none() {
                                return Err(CheckError::Serialization(format!(
                                    "case `{}` has no `[expect]` and sibling `{}` yielded no ruling",
                                    case.id,
                                    end_path.display()
                                )));
                            }
                            let prog_dir = case
                                .id
                                .rsplit_once('/')
                                .map_or(case.id.as_str(), |(prefix, _)| prefix)
                                .to_owned();
                            boundary.entry(prog_dir).or_insert(meta.boundary);
                            if meta.owes_value {
                                owed.insert(case.id.clone());
                            }
                            if let Some(why) = meta.ruled_why {
                                ruled.entry(case.id.clone()).or_insert(why);
                            }
                            case.ruling = derived_case.ruling;
                        }
                    }
                    if case.ruling.is_none() && !entry.unruled {
                        return Err(unruled_case_error(&case.id));
                    }
                    by_id.entry(case.id.clone()).or_insert(case);
                }

                if let Some(dir_pattern) = pattern.strip_suffix("/kore-k.toml") {
                    let end_pattern = format!("{dir_pattern}/end.toml");
                    let end_paths = expand_glob(corpus_root, &end_pattern, &entry.exclude)?;
                    for end_path in end_paths {
                        let Some(dir) = end_path.parent() else {
                            continue;
                        };
                        if dir_has_kore_k_toml(dir) {
                            continue;
                        }
                        ensure_deriver(&mut deriver, boundary)?;
                        let active_deriver = deriver.as_deref().ok_or_else(|| {
                            CheckError::StoreIntegrity("derivation provider missing".to_owned())
                        })?;
                        for (case, derived) in active_deriver.derive_cases(&end_path)? {
                            let prog_dir = case
                                .id
                                .rsplit_once('/')
                                .map_or(case.id.as_str(), |(prefix, _)| prefix)
                                .to_owned();
                            boundary.entry(prog_dir).or_insert(derived.boundary);
                            if derived.owes_value {
                                owed.insert(case.id.clone());
                            }
                            if let Some(why) = derived.ruled_why {
                                ruled.entry(case.id.clone()).or_insert(why);
                            }
                            by_id.entry(case.id.clone()).or_insert(case);
                        }
                    }
                }
            }
        } else if let Some(pattern) = &entry.files {
            let paths = expand_glob(corpus_root, pattern, &entry.exclude)?;
            for path in paths {
                let id = relative_forward_slash(corpus_root, &path);
                let mut inputs = BTreeMap::new();
                inputs.insert("PGM".to_owned(), CaseInput::File(path.clone()));
                for (k, v) in &entry.variables {
                    let resolved = match v {
                        RawInputValue::Inline(s) => CaseInput::Inline(s.clone()),
                        RawInputValue::FileRef { file } => CaseInput::File(corpus_root.join(file)),
                    };
                    inputs.insert(k.clone(), resolved);
                }
                by_id.entry(id.clone()).or_insert(FlowCase {
                    id,
                    case_path: Some(path),
                    inputs,
                    ruling: None,
                    start_sort: entry.start_sort.clone(),
                });
            }
        } else if entry.id.is_some() || entry.file.is_some() || entry.text.is_some() {
            let id = entry
                .id
                .clone()
                .or_else(|| entry.file.clone())
                .unwrap_or_else(|| format!("inline-{}", by_id.len()));
            let mut inputs = BTreeMap::new();
            if let Some(file) = &entry.file {
                inputs.insert("PGM".to_owned(), CaseInput::File(corpus_root.join(file)));
            } else if let Some(text) = &entry.text {
                inputs.insert("PGM".to_owned(), CaseInput::Inline(text.clone()));
            }
            for (k, v) in &entry.variables {
                let resolved = match v {
                    RawInputValue::Inline(s) => CaseInput::Inline(s.clone()),
                    RawInputValue::FileRef { file } => CaseInput::File(corpus_root.join(file)),
                };
                inputs.insert(k.clone(), resolved);
            }
            let ruling = entry
                .expect
                .as_ref()
                .map(|e| {
                    let raw_copy = RawExpectSection {
                        ends: e
                            .ends
                            .iter()
                            .map(|end| RawExpectEnd {
                                cells: end.cells.clone(),
                                requires: end.requires.clone(),
                            })
                            .collect(),
                    };
                    parse_raw_ruling_for(&id, raw_copy)
                })
                .transpose()?;
            by_id.entry(id.clone()).or_insert(FlowCase {
                id,
                case_path: entry.file.as_ref().map(|f| corpus_root.join(f)),
                inputs,
                ruling,
                start_sort: entry.start_sort.clone(),
            });
        }
    }

    Ok(by_id.into_values().collect())
}

fn load_owed_ledger(path: &Path) -> Result<BTreeSet<String>, CheckError> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawOwed {
        #[serde(default)]
        programs: Vec<String>,
    }
    let content = fs::read_to_string(path)?;
    let raw: RawOwed = toml::from_str(&content)
        .map_err(|err| CheckError::Serialization(format!("OWED ledger decode: {err}")))?;
    Ok(raw.programs.into_iter().collect())
}

fn load_ruled_ledger(path: &Path) -> Result<BTreeMap<String, RuledWhy>, CheckError> {
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum RawRuledItem {
        Plain(String),
        Detailed {
            program: String,
            #[serde(default)]
            why: Option<String>,
        },
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawRuled {
        #[serde(default)]
        programs: Vec<RawRuledItem>,
    }
    let content = fs::read_to_string(path)?;
    let raw: RawRuled = toml::from_str(&content)
        .map_err(|err| CheckError::Serialization(format!("RULED ledger decode: {err}")))?;
    let mut map = BTreeMap::new();
    for item in raw.programs {
        match item {
            RawRuledItem::Plain(p) => {
                map.insert(p, RuledWhy::Other(String::new()));
            }
            RawRuledItem::Detailed { program, why } => {
                map.insert(program, RuledWhy::from_tag(why.as_deref()));
            }
        }
    }
    Ok(map)
}

fn load_boundary_ledger(path: &Path) -> Result<BTreeMap<String, BoundaryStatus>, CheckError> {
    #[derive(Deserialize)]
    struct RawBoundaryProgram {
        id: String,
        verdict: String,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawBoundary {
        #[serde(default)]
        program: Vec<RawBoundaryProgram>,
    }
    let content = fs::read_to_string(path)?;
    let raw: RawBoundary = toml::from_str(&content)
        .map_err(|err| CheckError::Serialization(format!("BOUNDARY ledger decode: {err}")))?;
    let mut map = BTreeMap::new();
    for entry in raw.program {
        let status = match entry.verdict.as_str() {
            "inside" => BoundaryStatus::Inside,
            "outside" => BoundaryStatus::Outside,
            "unjudged" => BoundaryStatus::Unjudged,
            other => {
                return Err(CheckError::Serialization(format!(
                    "unknown BOUNDARY verdict `{other}` for `{}`",
                    entry.id
                )));
            }
        };
        map.insert(entry.id, status);
    }
    Ok(map)
}

/// Formats `path` relative to `root` using forward-slash separators.
#[must_use]
pub fn relative_forward_slash(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    rel.components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// Deterministic glob expansion supporting `*`, `?`, and `**` path segments.
///
/// # Errors
/// Returns [`CheckError`] on directory traversal I/O errors.
pub fn expand_glob(
    root: &Path,
    pattern: &str,
    excludes: &[String],
) -> Result<Vec<PathBuf>, CheckError> {
    let segments: Vec<&str> = pattern.split('/').filter(|s| !s.is_empty()).collect();
    let mut out = Vec::new();
    walk_glob_segments(root, &segments, &mut out)?;
    out.sort();
    out.dedup();
    if !excludes.is_empty() {
        out.retain(|path| {
            let rel = relative_forward_slash(root, path);
            !excludes.iter().any(|ex| glob_path_matches(ex, &rel))
        });
    }
    Ok(out)
}

fn walk_glob_segments(
    dir: &Path,
    segments: &[&str],
    out: &mut Vec<PathBuf>,
) -> Result<(), CheckError> {
    let Some((&first, rest)) = segments.split_first() else {
        if dir.is_file() {
            out.push(dir.to_path_buf());
        }
        return Ok(());
    };

    if first == "**" {
        walk_glob_segments(dir, rest, out)?;
        if dir.is_dir() {
            for entry in sorted_dir_entries(dir)? {
                if entry.is_dir() {
                    walk_glob_segments(&entry, segments, out)?;
                }
            }
        }
        return Ok(());
    }

    if !first.contains('*') && !first.contains('?') {
        let next = dir.join(first);
        if next.exists() {
            walk_glob_segments(&next, rest, out)?;
        }
        return Ok(());
    }

    if !dir.is_dir() {
        return Ok(());
    }

    for entry in sorted_dir_entries(dir)? {
        let Some(name) = entry.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if glob_segment_matches(first, name) {
            walk_glob_segments(&entry, rest, out)?;
        }
    }
    Ok(())
}

fn sorted_dir_entries(dir: &Path) -> Result<Vec<PathBuf>, CheckError> {
    let mut entries = Vec::new();
    for entry in fs::read_dir(dir)? {
        entries.push(entry?.path());
    }
    entries.sort();
    Ok(entries)
}

fn glob_segment_matches(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let (mut p_idx, mut t_idx) = (0_usize, 0_usize);
    let mut star_pattern_idx: Option<usize> = None;
    let mut star_text_idx = 0_usize;

    while t_idx < t.len() {
        if p_idx < p.len() && (p[p_idx] == '?' || p[p_idx] == t[t_idx]) {
            p_idx += 1;
            t_idx += 1;
        } else if p_idx < p.len() && p[p_idx] == '*' {
            star_pattern_idx = Some(p_idx);
            star_text_idx = t_idx;
            p_idx += 1;
        } else if let Some(sp) = star_pattern_idx {
            p_idx = sp + 1;
            star_text_idx += 1;
            t_idx = star_text_idx;
        } else {
            return false;
        }
    }
    while p_idx < p.len() && p[p_idx] == '*' {
        p_idx += 1;
    }
    p_idx == p.len()
}

fn glob_path_matches(pattern: &str, rel: &str) -> bool {
    let p_segs: Vec<&str> = pattern.split('/').filter(|s| !s.is_empty()).collect();
    let r_segs: Vec<&str> = rel.split('/').filter(|s| !s.is_empty()).collect();
    glob_path_segments_match(&p_segs, &r_segs)
}

fn glob_path_segments_match(pattern: &[&str], path: &[&str]) -> bool {
    match (pattern.first(), path.first()) {
        (None, None) => true,
        (Some(&"**"), _) => {
            glob_path_segments_match(&pattern[1..], path)
                || (!path.is_empty() && glob_path_segments_match(pattern, &path[1..]))
        }
        (Some(&p), Some(&seg)) => {
            glob_segment_matches(p, seg) && glob_path_segments_match(&pattern[1..], &path[1..])
        }
        _ => false,
    }
}

// -------------------------------------------------------------------------------------------------
// Compiled Specification & KAST/Earley Input Assembly
// -------------------------------------------------------------------------------------------------

/// Precompiled specification ready for shared read-only parallel execution across all cases
/// and incremental rule patching for mutations.
pub struct CompiledFlowSpec {
    /// Compiled frontend workspace (retains grammar, outer modules, and incremental patch tables).
    pub workspace: Arc<dyn KWorkspace>,
    /// Frontend that compiled [`Self::workspace`] and patches it for mutations.
    frontend: Arc<dyn KFrontend>,
    /// Shared read-only internalized native theory (`Arc`-shared across all worker threads).
    pub theory: Arc<NativeTheory>,
    /// Canonical BLAKE3 digest of the compiled specification definition.
    pub definition_digest: ContentDigest,
    /// KAST label -> native [`Symbol`] lookup table.
    kast_to_symbol: FxHashMap<String, Symbol>,
    /// KORE symbol name -> KAST label lookup table.
    kore_to_kast: FxHashMap<String, String>,
    /// All known KAST symbol labels declared in the compiled spec (plus builtins) for validating
    /// `[expect]` cells.
    known_kast_labels: FxHashSet<String>,
    /// Optional fallback syntax-module parser for non-standard/malformed inputs.
    syntax_fallback: Option<Arc<dyn KSyntaxParser>>,
    /// Deterministic BLAKE3 digest of the fallback grammar closure (if configured).
    fallback_grammar_digest: Option<ContentDigest>,
}

impl CompiledFlowSpec {
    /// Compiles `[spec]` ONCE via [`RustKFrontend`] and internalizes ONCE into
    /// `Arc<NativeTheory>`.
    ///
    /// # Errors
    /// Returns [`CheckError`] if frontend compilation or native theory internalization fails.
    pub fn compile(flow: &FlowConfig, telemetry: &dyn TelemetrySink) -> Result<Self, CheckError> {
        Self::compile_with_frontend(flow, Arc::new(RustKFrontend), telemetry)
    }

    /// Compiles `[spec]` ONCE via `frontend` and internalizes ONCE into `Arc<NativeTheory>`.
    ///
    /// # Errors
    /// Returns [`CheckError`] if frontend compilation, the syntax fallback, or native theory
    /// internalization fails.
    pub fn compile_with_frontend(
        flow: &FlowConfig,
        frontend: Arc<dyn KFrontend>,
        telemetry: &dyn TelemetrySink,
    ) -> Result<Self, CheckError> {
        let workspace = frontend.compile(&flow.compile_request(), telemetry)?;
        Self::from_workspace(
            frontend,
            workspace,
            &flow.spec.main_module,
            flow.spec.syntax_module.as_deref(),
        )
    }

    /// Builds a [`CompiledFlowSpec`] from a workspace compiled by `frontend`.
    ///
    /// # Errors
    /// Returns [`CheckError`] if native theory internalization fails, or
    /// `syntax-fallback-unavailable` if `syntax_module` is set but its parser cannot be built.
    pub fn from_workspace(
        frontend: Arc<dyn KFrontend>,
        workspace: Arc<dyn KWorkspace>,
        main_module: &str,
        syntax_module: Option<&str>,
    ) -> Result<Self, CheckError> {
        let def = workspace.definition();
        let theory = Arc::new(internalize_kore_definition(def, main_module)?);
        let definition_digest = workspace.definition_digest();
        let kast_to_symbol = build_kast_label_map(def, &theory.symbol_table);
        let kore_to_kast = build_kore_to_kast_label_map(def);
        let known_kast_labels = collect_known_kast_labels(def);
        let syntax_fallback = match syntax_module {
            None => None,
            Some(module) => match frontend.syntax_parser(&*workspace, module) {
                Ok(parser) => Some(parser),
                Err(err) if err.code == SYNTAX_FALLBACK_UNAVAILABLE => None,
                Err(err) => {
                    return Err(CheckError::Serialization(format!(
                        "syntax fallback for `{module}` rejected: {err}"
                    )));
                }
            },
        };
        let fallback_grammar_digest = syntax_fallback
            .as_deref()
            .map(KSyntaxParser::grammar_digest);

        Ok(Self {
            workspace,
            frontend,
            theory,
            definition_digest,
            kast_to_symbol,
            kore_to_kast,
            known_kast_labels,
            syntax_fallback,
            fallback_grammar_digest,
        })
    }

    /// Returns the set of all known KAST symbol labels declared by this specification (plus
    /// built-in KAST labels).
    #[must_use]
    pub const fn known_kast_labels(&self) -> &FxHashSet<String> {
        &self.known_kast_labels
    }

    /// Parses a KORE definition or pattern text into a [`KastTerm`], using the fast-path
    /// `kayo-kore` parser first and falling back to the spec's `syntax_module` Earley parser
    /// when `KastBridgeError::RequiresFallbackParser` fires (for example raw control/non-ASCII
    /// non-ASCII/control-character string literals in negative cases).
    ///
    /// # Errors
    /// Returns [`CheckError::Serialization`] if both the fast path and fallback parser fail.
    pub fn parse_kore_input_to_kast(
        &self,
        source: &str,
        is_definition: bool,
    ) -> Result<KastTerm, CheckError> {
        parse_kore_with_syntax_fallback(source, is_definition, self.syntax_fallback.as_deref())
    }

    /// Returns the frontend that compiled this specification.
    #[must_use]
    pub fn frontend(&self) -> &dyn KFrontend {
        &*self.frontend
    }

    /// Assembles the initial native [`Term`] configuration (`LblinitGeneratedTopCell`) for `case`.
    ///
    /// # Errors
    /// Returns [`CheckError`] if input files cannot be read, parsed, or coerced to their sorts.
    pub fn build_initial_config(
        &self,
        case: &FlowCase,
    ) -> Result<(Term, ContentDigest), CheckError> {
        let loaded = load_case_inputs(case)?;
        let term = self.build_initial_config_from_loaded(&loaded)?;
        Ok((term, loaded.digest))
    }

    pub(crate) fn build_initial_config_from_loaded(
        &self,
        loaded: &LoadedCaseInputs,
    ) -> Result<Term, CheckError> {
        let table = &self.theory.symbol_table;
        let sort_def = sort_id_required(table, "SortKoreDefinition")?;
        let sort_pat = sort_id_required(table, "SortKorePattern")?;
        let sort_id = sort_id_required(table, "SortKoreId")?;
        let sort_cfg_var = sort_id_required(table, "SortKConfigVar")?;
        let sort_kitem = sort_id_required(table, "SortKItem")?;
        let sort_map = sort_id_required(table, "SortMap")?;

        let mut entries: Vec<(Term, Term)> = Vec::with_capacity(loaded.texts.len());
        for (var_name, text) in &loaded.texts {
            let value_term = match var_name.as_str() {
                "DEF" => {
                    let kast = self.parse_kore_input_to_kast(text, true)?;
                    kast_to_native_term(&kast, sort_def, &self.kast_to_symbol, table)?
                }
                "PGM" | "READINGS" => {
                    let kast = self.parse_kore_input_to_kast(text, false)?;
                    kast_to_native_term(&kast, sort_pat, &self.kast_to_symbol, table)?
                }
                "MODULE" => Term::canonical_domain_value(sort_id, text.trim(), table),
                _ => {
                    let sort_str = sort_id_required(table, "SortString")?;
                    Term::string_literal(sort_str, text.clone())
                }
            };

            let key_label = if var_name.starts_with('$') {
                var_name.clone()
            } else {
                format!("${var_name}")
            };
            let key = Term::injection(
                sort_cfg_var,
                sort_kitem,
                Term::canonical_domain_value(sort_cfg_var, key_label.as_str(), table),
            );
            entries.push((key, wrap_config_value(value_term, table)?));
        }

        entries.sort_by(|(ka, _), (kb, _)| cmp_term(ka, kb));
        let init_map = Term::builtin_map(sort_map, entries);
        let init_top = table
            .symbol_by_name("LblinitGeneratedTopCell")
            .ok_or_else(|| {
                CheckError::Serialization("missing `LblinitGeneratedTopCell` symbol".to_owned())
            })?
            .clone();

        Ok(Term::application(init_top, [init_map]))
    }

    /// Converts a native `<answer>` cell [`Term`] into a canonical structural [`AnswerTerm`].
    #[must_use]
    pub fn answer_term_from_native(&self, term: &Term) -> AnswerTerm {
        answer_term_from_native(term, &self.kore_to_kast, &self.theory.symbol_table)
    }
}

/// Parses a KORE definition or pattern directly via the compiled `syntax_module` parser (used
/// both as the fallback parser and for fast-path vs Earley parser parity verification).
///
/// # Errors
/// Returns [`CheckError`] if lexing, Earley parsing, or KAST conversion fails.
pub fn parse_kore_via_earley_to_kast(
    source: &str,
    is_definition: bool,
    parser: &dyn KSyntaxParser,
) -> Result<KastTerm, CheckError> {
    parser
        .parse_to_kast(source, is_definition)
        .map_err(CheckError::from)
}

/// Parses a KORE definition or pattern to KAST via the fast path, falling back to `syntax_module`
/// when `KastBridgeError::RequiresFallbackParser` fires.
///
/// # Errors
/// Returns [`CheckError::Serialization`] if both fast-path and fallback parsing fail.
pub fn parse_kore_with_syntax_fallback(
    source: &str,
    is_definition: bool,
    fallback: Option<&dyn KSyntaxParser>,
) -> Result<KastTerm, CheckError> {
    let fast = if is_definition {
        parse_definition_to_kast(source)
    } else {
        parse_pattern_to_kast(source)
    };
    match fast {
        Ok(term) => Ok(term),
        Err(KastBridgeError::RequiresFallbackParser(fast_err)) => {
            let parser = fallback.ok_or_else(|| {
                CheckError::Serialization(format!(
                    "KORE fast-path requires fallback parser ({fast_err}), but none was supplied"
                ))
            })?;
            parse_kore_via_earley_to_kast(source, is_definition, parser).map_err(|fb_err| {
                CheckError::Serialization(format!(
                    "KORE fast-path ({fast_err}) and syntax fallback ({fb_err}) both failed"
                ))
            })
        }
        Err(other) => Err(CheckError::Serialization(format!(
            "KORE KAST bridge error: {other}"
        ))),
    }
}

const KORE_NIL_LIST_LABELS: [(&str, &str); 6] = [
    (
        ".List{\"kore'Sorts\"}",
        "Lbl'Stop'List'LBraQuot'kore'Apos'Sorts'QuotRBra'",
    ),
    (
        ".List{\"kore'SortVars\"}",
        "Lbl'Stop'List'LBraQuot'kore'Apos'SortVars'QuotRBra'",
    ),
    (
        ".List{\"kore'Patterns\"}",
        "Lbl'Stop'List'LBraQuot'kore'Apos'Patterns'QuotRBra'",
    ),
    (
        ".List{\"kore'AppList\"}",
        "Lbl'Stop'List'LBraQuot'kore'Apos'AppList'QuotRBra'",
    ),
    (
        ".List{\"kore'Sentences\"}",
        "Lbl'Stop'List'LBraQuot'kore'Apos'Sentences'QuotRBra'",
    ),
    (
        ".List{\"kore'Modules\"}",
        "Lbl'Stop'List'LBraQuot'kore'Apos'Modules'QuotRBra'",
    ),
];

fn build_kast_label_map(def: &Definition, table: &SymbolTable) -> FxHashMap<String, Symbol> {
    let mut map = FxHashMap::default();
    for module in &def.modules {
        for sentence in &module.sentences {
            let (sym_name, attrs) = match sentence {
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, attributes, ..
                } => (symbol.as_str(), attributes),
                _ => continue,
            };
            if let Some(lbl) = attrs
                .string_arg("symbol'Kywd'")
                .or_else(|| attrs.string_arg("klabel"))
                && let Some(sym) = table.symbol_by_name(sym_name)
            {
                map.insert(lbl.to_owned(), sym.clone());
            }
        }
    }
    for (kast_lbl, kore_name) in KORE_NIL_LIST_LABELS {
        if let Some(sym) = table.symbol_by_name(kore_name) {
            map.insert(kast_lbl.to_owned(), sym.clone());
        }
    }
    map
}

fn build_kore_to_kast_label_map(def: &Definition) -> FxHashMap<String, String> {
    let mut map = FxHashMap::default();
    for module in &def.modules {
        for sentence in &module.sentences {
            let (sym_name, attrs) = match sentence {
                Sentence::SymbolDecl {
                    symbol, attributes, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, attributes, ..
                } => (symbol.as_str(), attributes),
                _ => continue,
            };
            if let Some(lbl) = attrs
                .string_arg("symbol'Kywd'")
                .or_else(|| attrs.string_arg("klabel"))
            {
                map.insert(sym_name.to_owned(), lbl.to_owned());
            }
        }
    }
    for (kast_lbl, kore_name) in KORE_NIL_LIST_LABELS {
        map.insert(kore_name.to_owned(), kast_lbl.to_owned());
    }
    map
}

fn sort_id_required(table: &SymbolTable, name: &str) -> Result<SortId, CheckError> {
    table
        .sort_by_name(name)
        .map(kayo_symbolic::native::symbol::SortRef::id)
        .ok_or_else(|| CheckError::Serialization(format!("missing sort `{name}` in compiled spec")))
}

fn kast_to_native_term(
    kast: &KastTerm,
    expected_sort: SortId,
    label_map: &FxHashMap<String, Symbol>,
    table: &SymbolTable,
) -> Result<Term, CheckError> {
    let raw = match kast {
        KastTerm::Token { value, sort } => {
            let sort_name = format!("Sort{sort}");
            let sort_id = sort_id_required(table, &sort_name)?;
            Term::canonical_domain_value(sort_id, value.as_str(), table)
        }
        KastTerm::Apply { label, args } => {
            let sym = label_map.get(label).ok_or_else(|| {
                CheckError::Serialization(format!("missing KORE symbol for KAST label `{label}`"))
            })?;
            if sym.arity() != args.len() {
                return Err(CheckError::Serialization(format!(
                    "arity mismatch for `{label}`: expected {}, got {}",
                    sym.arity(),
                    args.len()
                )));
            }
            let mut converted = Vec::with_capacity(args.len());
            for (arg, &arg_sort) in args.iter().zip(sym.arg_sorts().iter()) {
                converted.push(kast_to_native_term(arg, arg_sort, label_map, table)?);
            }
            Term::application(sym.clone(), converted)
        }
    };

    if raw.sort() == expected_sort {
        Ok(raw)
    } else if table.is_strict_subsort(raw.sort(), expected_sort) {
        Ok(Term::injection(raw.sort(), expected_sort, raw))
    } else {
        Err(CheckError::Serialization(format!(
            "cannot coerce term of sort `{}` to `{}`",
            table.sort(raw.sort()).map_or("?", |s| s.name()),
            table.sort(expected_sort).map_or("?", |s| s.name()),
        )))
    }
}

fn wrap_config_value(val: Term, table: &SymbolTable) -> Result<Term, CheckError> {
    let sort_kitem = sort_id_required(table, "SortKItem")?;
    let kseq = table
        .symbol_by_name("kseq")
        .ok_or_else(|| CheckError::Serialization("missing `kseq` symbol".to_owned()))?
        .clone();
    let dotk = table
        .symbol_by_name("dotk")
        .ok_or_else(|| CheckError::Serialization("missing `dotk` symbol".to_owned()))?
        .clone();
    let box_sym = table
        .symbol_by_name("Lbl'Hash'KConfigValue")
        .ok_or_else(|| CheckError::Serialization("missing `#KConfigValue` symbol".to_owned()))?
        .clone();

    let item = if val.sort() == sort_kitem {
        val
    } else {
        Term::injection(val.sort(), sort_kitem, val)
    };
    let k_val = Term::application(kseq, [item, Term::application(dotk, [])]);
    Ok(Term::application(box_sym, [k_val]))
}

fn extract_cell<'a>(state: &'a Term, cell_symbol: &str) -> Option<&'a Term> {
    let mut stack = vec![state];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Application { symbol, args } => {
                if symbol.name() == cell_symbol && args.len() == 1 {
                    return Some(&args[0]);
                }
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
            TermKind::Injection { child, .. } => stack.push(child),
            _ => {}
        }
    }
    None
}

fn unwrap_kseq_single(term: &Term) -> &Term {
    if let TermKind::Application { symbol, args } = term.kind()
        && symbol.name() == "kseq"
        && args.len() == 2
        && let TermKind::Application { symbol: tail, .. } = args[1].kind()
        && tail.name() == "dotk"
    {
        if let TermKind::Injection { child, .. } = args[0].kind() {
            return child;
        }
        return &args[0];
    }
    term
}

fn is_k_cell_empty(k_cell: Option<&Term>) -> bool {
    let Some(term) = k_cell else {
        return true;
    };
    let inner = match term.kind() {
        TermKind::Injection { child, .. } => child,
        _ => term,
    };
    matches!(
        inner.kind(),
        TermKind::Application { symbol, args } if symbol.name() == "dotk" && args.is_empty()
    )
}

/// Converts a native symbolic [`Term`] (typically the `<answer>` cell) into a canonical
/// structural [`AnswerTerm`] with zero string round-tripping.
#[must_use]
pub fn answer_term_from_native<S: BuildHasher>(
    term: &Term,
    kore_to_kast: &HashMap<String, String, S>,
    table: &SymbolTable,
) -> AnswerTerm {
    let unwrapped = unwrap_kseq_single(term);
    match unwrapped.kind() {
        TermKind::Injection { child, .. } => answer_term_from_native(child, kore_to_kast, table),
        TermKind::String(s) => AnswerTerm::String(s.to_string()),
        TermKind::Int(n) => AnswerTerm::Token {
            value: n.to_string(),
            sort: "Int".to_owned(),
        },
        TermKind::Bool(b) => AnswerTerm::Token {
            value: b.to_string(),
            sort: "Bool".to_owned(),
        },
        TermKind::DomainValue { sort, value } => {
            let sort_name = table
                .sort(*sort)
                .map_or("Unknown", |s| s.name())
                .strip_prefix("Sort")
                .unwrap_or("Unknown");
            if sort_name == "String" {
                AnswerTerm::String(decode_k_string_token(value))
            } else {
                AnswerTerm::Token {
                    value: value.to_string(),
                    sort: sort_name.to_owned(),
                }
            }
        }
        TermKind::BuiltinSet { elements, .. } => {
            let converted = elements
                .iter()
                .map(|e| answer_term_from_native(e, kore_to_kast, table))
                .collect();
            AnswerTerm::set(converted)
        }
        TermKind::Application { symbol, args } => {
            let label = kore_to_kast
                .get(symbol.name())
                .map_or_else(|| symbol.name().to_owned(), Clone::clone);
            match (label.as_str(), args.len()) {
                (".Set", 0) => AnswerTerm::Set(Vec::new()),
                ("SetItem", 1) => {
                    AnswerTerm::set(vec![answer_term_from_native(&args[0], kore_to_kast, table)])
                }
                ("_Set_", 2) => {
                    let mut elems = Vec::new();
                    for arg in args {
                        match answer_term_from_native(arg, kore_to_kast, table) {
                            AnswerTerm::Set(sub) => elems.extend(sub),
                            other => elems.push(other),
                        }
                    }
                    AnswerTerm::set(elems)
                }
                _ => {
                    let converted_args = args
                        .iter()
                        .map(|a| answer_term_from_native(a, kore_to_kast, table))
                        .collect();
                    AnswerTerm::Apply {
                        label,
                        args: converted_args,
                    }
                }
            }
        }
        other => AnswerTerm::Token {
            value: format!("{other:?}"),
            sort: "Other".to_owned(),
        },
    }
}

// -------------------------------------------------------------------------------------------------
// Content-Addressed Run Cache & Live Baseline Execution (`run_flow_gate`)
// -------------------------------------------------------------------------------------------------

/// Cached raw execution output for one `(spec, case, budget, smt_mode)` run.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedCaseRun {
    answer: Option<AnswerTerm>,
    answer_kore: Option<String>,
    answer_kind: AnswerKind,
    k_cell_empty: bool,
    steps: u64,
    polls: u64,
    stop_reason: StopReason,
    stop_detail: Option<String>,
    hit_rules: Vec<u32>,
    consulted_buckets: Vec<ConsultedBucket>,
    #[serde(skip)]
    poll_profile: Option<PollProfile>,
}

fn flow_engine_identity() -> Option<String> {
    flow_engine_identity_for(current_exe_digest())
}

fn flow_engine_identity_for(exe_digest: Option<&str>) -> Option<String> {
    exe_digest.map(|exe| format!("v{FLOW_CACHE_SCHEMA_VERSION}:{}:{exe}", env!("CARGO_PKG_VERSION")))
}

/// Whether a run that stopped for `stop` may be replayed from CAS.
///
/// Host limits, timeouts, and host refusals depend on the machine. `OpenReading` and `PollLimit`
/// can be the downstream effect of a solver failure the decider mapped to `unknown`, so they are
/// re-executed rather than frozen as a cached outcome.
const fn is_persistable_stop(stop: StopReason) -> bool {
    !matches!(
        stop,
        StopReason::DeadlineExceeded
            | StopReason::MemoryLimit
            | StopReason::HostRefused
            | StopReason::Incomplete
            | StopReason::OpenReading
            | StopReason::PollLimit
    )
}

fn persist_flow_gate_runs(
    store: &CasStore,
    executed_misses: &[(usize, ContentDigest, CachedCaseRun, bool)],
) -> Result<(), CheckError> {
    let mut blobs = Vec::with_capacity(executed_misses.len());
    let mut keys = Vec::with_capacity(executed_misses.len());
    for (_, run_key, run, nondeterministic_smt) in executed_misses {
        // Never persist non-deterministic host-limit / timeout / host-refusal outcomes, nor any
        // run that observed a load-dependent solver answer (Z3 timeout / unexplained unknown).
        if *nondeterministic_smt {
            continue;
        }
        if !is_persistable_stop(run.stop_reason) {
            continue;
        }
        let bytes = postcard::to_allocvec(run)
            .map_err(|err| CheckError::Serialization(format!("case run encode: {err}")))?;
        blobs.push((ArtifactKind::RunArtifact, bytes));
        keys.push(*run_key);
    }
    if !blobs.is_empty() {
        let digests = store.put_blobs_batch(&blobs)?;
        let ref_pairs: Vec<(ContentDigest, ContentDigest)> =
            keys.into_iter().zip(digests).collect();
        store.put_refs_batch(FLOW_CACHE_NAMESPACE, &ref_pairs)?;
    }
    Ok(())
}

/// Every execution input folded into [`flow_run_cache_key`].
#[derive(Clone, Copy, Debug)]
pub struct FlowRunKeyInputs<'a> {
    /// Canonical digest of the compiled specification.
    pub spec_digest: ContentDigest,
    /// Digest of the Earley syntax fallback grammar, when one is attached.
    pub fallback_grammar_digest: Option<ContentDigest>,
    /// Digest of the case input texts (see [`CompiledFlowSpec::build_initial_config`]).
    pub inputs_digest: ContentDigest,
    /// Poll bound.
    pub max_polls: Option<u64>,
    /// Step depth bound.
    pub max_depth: Option<u64>,
    /// Memory bound in MiB.
    pub memory_mb: Option<u64>,
    /// Whether dense rule-hit coverage is collected.
    pub track_coverage: bool,
    /// SMT mode used for execution.
    pub smt_mode: SmtMode,
    /// Resolved Z3 binary identity; folded only under [`SmtMode::Z3`].
    pub z3: Option<&'a ResolvedZ3>,
    /// Cache identity of attached external hooks, when any.
    pub external_hooks: Option<ContentDigest>,
    /// Engine identity string (schema, crate version, executable fingerprint).
    pub engine_version: &'a str,
}

/// Computes the deterministic content-addressed key for a case execution.
#[must_use]
pub fn flow_run_cache_key(inputs: &FlowRunKeyInputs<'_>) -> ContentDigest {
    let mut cfg = Vec::with_capacity(128);
    match inputs.fallback_grammar_digest {
        Some(digest) => {
            cfg.push(1);
            cfg.extend_from_slice(digest.as_bytes());
        }
        None => cfg.push(0),
    }
    for bound in [inputs.max_polls, inputs.max_depth, inputs.memory_mb] {
        cfg.extend_from_slice(&bound.unwrap_or(0).to_le_bytes());
        cfg.push(u8::from(bound.is_some()));
    }
    cfg.push(u8::from(inputs.track_coverage));
    match inputs.smt_mode {
        SmtMode::Disabled => cfg.push(0),
        SmtMode::Z3 { rlimit, timeout_ms } => {
            cfg.push(1);
            cfg.extend_from_slice(&rlimit.to_le_bytes());
            cfg.extend_from_slice(&timeout_ms.unwrap_or(0).to_le_bytes());
            cfg.push(u8::from(timeout_ms.is_some()));
            match inputs.z3 {
                Some(z3) => {
                    cfg.push(1);
                    cfg.extend_from_slice(&z3.identity_bytes());
                }
                None => cfg.push(0),
            }
        }
    }
    match inputs.external_hooks {
        Some(digest) => {
            cfg.push(1);
            cfg.extend_from_slice(digest.as_bytes());
        }
        None => cfg.push(0),
    }
    crate::cas::CasCacheKey::new(
        FLOW_RUN_KEY_DOMAIN,
        u16::try_from(FLOW_CACHE_SCHEMA_VERSION).unwrap_or(u16::MAX),
        inputs.engine_version,
        &[inputs.spec_digest.as_bytes(), inputs.inputs_digest.as_bytes(), &cfg],
    )
    .digest()
}

/// Options controlling [`run_flow_gate`].
#[derive(Clone, Debug)]
pub struct FlowGateOptions {
    /// RAM headroom kept free when sizing worker threads (default `20 GiB`).
    pub reserve_ram_gib: u64,
    /// Estimated memory per worker in MiB (default `512 MiB`).
    pub per_worker_mib: u64,
    /// Optional explicit worker count override (when `None`, sized dynamically from free RAM).
    pub max_workers: Option<usize>,
    /// Optional poll bound override (when `None`, uses `flow.budget.baseline_max_polls`).
    pub poll_limit_override: Option<u64>,
    /// Optional step depth override (when `None`, uses `flow.budget.max_depth`).
    pub max_depth_override: Option<u64>,
    /// SMT mode for execution (default `SmtMode::Disabled`).
    pub smt_mode: SmtMode,
    /// Whether to collect dense rule-hit coverage during baseline runs.
    pub track_coverage: bool,
    /// Whether to collect per-symbol and per-rule poll attribution (bypasses CAS cache).
    pub profile_polls: bool,
    /// Optional subset filter of case IDs to execute (empty = run all cases).
    pub filter_cases: BTreeSet<String>,
}

impl Default for FlowGateOptions {
    fn default() -> Self {
        Self {
            reserve_ram_gib: DEFAULT_RESERVE_RAM_GIB,
            per_worker_mib: DEFAULT_PER_WORKER_MIB,
            max_workers: None,
            poll_limit_override: None,
            max_depth_override: None,
            smt_mode: SmtMode::Disabled,
            track_coverage: true,
            profile_polls: false,
            filter_cases: BTreeSet::new(),
        }
    }
}

/// Resolves a single case query (exact ID, directory basename, or unambiguous substring) against
/// `flow.cases` for `--profile <case>`.
///
/// # Errors
/// Returns [`CheckError::Serialization`] if zero or multiple cases match `query`.
pub fn resolve_profile_case<'a>(
    flow: &'a FlowConfig,
    query: &str,
) -> Result<&'a FlowCase, CheckError> {
    let trimmed = query.trim();
    if trimmed.is_empty() {
        return Err(CheckError::Serialization(
            "--profile query must not be empty".to_owned(),
        ));
    }

    if let Some(exact) = flow.cases.iter().find(|c| c.id == trimmed) {
        return Ok(exact);
    }

    let normalized = trimmed.trim_end_matches('/');
    let by_name: Vec<&FlowCase> = flow
        .cases
        .iter()
        .filter(|c| {
            let without_toml = c.id.strip_suffix("/kore-k.toml").unwrap_or(&c.id);
            without_toml == normalized
                || Path::new(&c.id)
                    .parent()
                    .and_then(Path::file_name)
                    .and_then(std::ffi::OsStr::to_str)
                    == Some(normalized)
        })
        .collect();
    if by_name.len() == 1 {
        return Ok(by_name[0]);
    }
    if by_name.len() > 1 {
        let listed: Vec<&str> = by_name.iter().take(10).map(|c| c.id.as_str()).collect();
        return Err(CheckError::Serialization(format!(
            "--profile `{trimmed}` is ambiguous ({} matches): {}",
            by_name.len(),
            listed.join(", ")
        )));
    }

    let by_sub: Vec<&FlowCase> = flow
        .cases
        .iter()
        .filter(|c| c.id.contains(normalized))
        .collect();
    match by_sub.as_slice() {
        [] => Err(CheckError::Serialization(format!(
            "--profile `{trimmed}` matched no case in flow ({} cases available)",
            flow.cases.len()
        ))),
        [only] => Ok(only),
        many => {
            let listed: Vec<&str> = many.iter().take(10).map(|c| c.id.as_str()).collect();
            Err(CheckError::Serialization(format!(
                "--profile `{trimmed}` is ambiguous ({} matches): {}",
                many.len(),
                listed.join(", ")
            )))
        }
    }
}

/// Single evaluated case outcome inside [`FlowGateReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "outcome report fields directly reflect distinct orthogonal report flags (waived, lapsed, k_cell_empty, cached)"
)]
pub struct CaseGateOutcome {
    /// Canonical case identifier.
    pub id: String,
    /// Subject evaluated (`Subject::Specification`).
    pub subject: Subject,
    /// Final determination (`Holds`, `DoesNotHold`, or `Inconclusive`).
    pub determination: Determination,
    /// `true` when the case holds via an active expectation waiver.
    pub waived: bool,
    /// `true` when an expectation waiver lapsed because the spec now satisfies its ruling.
    pub waiver_lapsed: bool,
    /// Observed `<answer>` kind.
    pub answer_kind: AnswerKind,
    /// Parsed structural `<answer>` cell, when present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub answer: Option<AnswerTerm>,
    /// Canonical KORE rendering of the `<answer>` cell, when present.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub answer_kore: Option<String>,
    /// Exact backticked KAST `[expect]` / `[[waiver]] reaches` cell rendering of `<answer>`,
    /// suitable for copying directly into a waiver's `reaches = { ends = [{ cells = { answer = ... } }] }`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub answer_expect: Option<String>,
    /// `true` when the `<k>` cell was empty (`.K`) upon halting.
    pub k_cell_empty: bool,
    /// Rewrite steps executed.
    pub steps: u64,
    /// Simplification and matching polls consumed.
    pub polls: u64,
    /// Engine stop reason.
    pub stop_reason: StopReason,
    /// Optional diagnostic detail accompanying non-`Finished` stop reasons.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stop_detail: Option<String>,
    /// Dense rule sentence indices hit during execution.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hit_rules: Vec<u32>,
    /// Pre-narrowing rule buckets consulted during baseline execution (used for sound mutant pruning).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub consulted_buckets: Vec<ConsultedBucket>,
    /// Optional per-symbol and per-rule poll profile (populated when `FlowGateOptions::profile_polls` is `true`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub poll_profile: Option<PollProfile>,
    /// First structural difference when `determination == Determination::DoesNotHold`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub difference: Option<StructuralDiff>,
    /// `true` if served from the content-addressed store.
    pub cached: bool,
}

/// Disagreement on a `[[same_theory]]` determinacy pair.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SameTheoryFinding {
    /// First case identifier.
    pub left: String,
    /// Second case identifier.
    pub right: String,
    /// Declared relation (`reorder`, `reprint`, etc.).
    pub relation: String,
    /// Structural explanation of the disagreement.
    pub reason: String,
}

/// Complete report returned by [`run_flow_gate`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowGateReport {
    /// Canonical digest of the evaluated specification.
    pub spec_digest: ContentDigest,
    /// Worker count used (sized from free host RAM).
    pub workers_used: usize,
    /// Total cases judged.
    pub total: usize,
    /// Cases whose ruling holds without a waiver.
    pub holds: usize,
    /// Cases holding under an active expectation waiver.
    pub waived: usize,
    /// Cases whose ruling does not hold.
    pub does_not_hold: usize,
    /// Cases inconclusive due to budget or timeout exhaustion.
    pub inconclusive: usize,
    /// Baseline runs served from CAS.
    pub cache_hits: usize,
    /// Baseline runs executed live.
    pub cache_misses: usize,
    /// Why a supplied CAS was not consulted (`None` when caching ran or no CAS was supplied).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache_bypass: Option<String>,
    /// Per-case outcomes in deterministic sorted order.
    pub cases: Vec<CaseGateOutcome>,
    /// Any `[[same_theory]]` baseline determinacy disagreements.
    pub same_theory_findings: Vec<SameTheoryFinding>,
}

impl FlowGateReport {
    /// Projects this KORE flow report into the unified fail-closed [`VerifyLedger`].
    #[must_use]
    pub fn verify_ledger(&self) -> VerifyLedger {
        let mut obligations = Vec::new();
        if self.total == 0 {
            obligations.push(ObligationOutcome {
                name: "non-empty-corpus".to_owned(),
                determination: Determination::DoesNotHold,
                detail: Some("zero cases evaluated".to_owned()),
            });
        }
        if !self.same_theory_findings.is_empty() {
            obligations.push(ObligationOutcome {
                name: "same-theory-determinacy".to_owned(),
                determination: Determination::DoesNotHold,
                detail: Some(format!(
                    "{} determinacy finding(s)",
                    self.same_theory_findings.len()
                )),
            });
        }
        let lapsed = self.lapsed_waivers();
        if !lapsed.is_empty() {
            obligations.push(ObligationOutcome {
                name: "waiver-lapsed".to_owned(),
                determination: Determination::DoesNotHold,
                detail: Some(format!(
                    "{} expectation waiver(s) lapsed (the spec now meets the ruling; retire the waiver): {}",
                    lapsed.len(),
                    lapsed.join(", ")
                )),
            });
        }
        VerifyLedger::from_counts(
            "kore-flow",
            self.holds + self.waived,
            self.does_not_hold,
            self.inconclusive,
            self.waived,
            obligations,
        )
    }

    /// Case identifiers whose expectation waiver lapsed, in report order.
    #[must_use]
    pub fn lapsed_waivers(&self) -> Vec<&str> {
        self.cases
            .iter()
            .filter(|case| case.waiver_lapsed)
            .map(|case| case.id.as_str())
            .collect()
    }

    /// Returns `true` ONLY when at least one obligation was checked, zero cases failed, zero were
    /// inconclusive, zero determinacy findings exist, and no expectation waiver lapsed.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.verify_ledger().is_clean()
    }
}

/// Pre-parsed case inputs shared read-only across all mutants so `.kore` files are parsed once.
enum PreParsedInputValue {
    Def(KastTerm),
    Pat(KastTerm),
    Module(String),
    Str(String),
}

struct PreParsedCaseInputs {
    entries: Vec<(String, PreParsedInputValue)>,
    sort_hooks: SortHookMap,
}

fn preparse_case_inputs(
    compiled: &CompiledFlowSpec,
    case: &FlowCase,
) -> Result<PreParsedCaseInputs, CheckError> {
    let loaded = load_case_inputs(case)?;
    let sort_hooks = SortHookMap::from_loaded(&loaded);
    let mut entries = Vec::with_capacity(loaded.texts.len());
    for (var_name, text) in loaded.texts {
        let val = match var_name.as_str() {
            "DEF" => PreParsedInputValue::Def(compiled.parse_kore_input_to_kast(&text, true)?),
            "PGM" | "READINGS" => {
                PreParsedInputValue::Pat(compiled.parse_kore_input_to_kast(&text, false)?)
            }
            "MODULE" => PreParsedInputValue::Module(text.trim().to_owned()),
            _ => PreParsedInputValue::Str(text),
        };
        entries.push((var_name, val));
    }
    Ok(PreParsedCaseInputs {
        entries,
        sort_hooks,
    })
}

fn build_initial_config_from_preparsed(
    preparsed: &PreParsedCaseInputs,
    theory: &NativeTheory,
    kast_to_symbol: &FxHashMap<String, Symbol>,
) -> Result<Term, CheckError> {
    let table = &theory.symbol_table;
    let sort_def = sort_id_required(table, "SortKoreDefinition")?;
    let sort_pat = sort_id_required(table, "SortKorePattern")?;
    let sort_id = sort_id_required(table, "SortKoreId")?;
    let sort_cfg_var = sort_id_required(table, "SortKConfigVar")?;
    let sort_kitem = sort_id_required(table, "SortKItem")?;
    let sort_map = sort_id_required(table, "SortMap")?;

    let mut entries: Vec<(Term, Term)> = Vec::with_capacity(preparsed.entries.len());
    for (var_name, val) in &preparsed.entries {
        let value_term = match val {
            PreParsedInputValue::Def(kast) => {
                kast_to_native_term(kast, sort_def, kast_to_symbol, table)?
            }
            PreParsedInputValue::Pat(kast) => {
                kast_to_native_term(kast, sort_pat, kast_to_symbol, table)?
            }
            PreParsedInputValue::Module(m) => {
                Term::canonical_domain_value(sort_id, m.as_str(), table)
            }
            PreParsedInputValue::Str(s) => {
                let sort_str = sort_id_required(table, "SortString")?;
                Term::string_literal(sort_str, s.clone())
            }
        };
        let key_label = if var_name.starts_with('$') {
            var_name.clone()
        } else {
            format!("${var_name}")
        };
        let key = Term::injection(
            sort_cfg_var,
            sort_kitem,
            Term::canonical_domain_value(sort_cfg_var, key_label.as_str(), table),
        );
        entries.push((key, wrap_config_value(value_term, table)?));
    }

    entries.sort_by(|(ka, _), (kb, _)| cmp_term(ka, kb));
    let init_map = Term::builtin_map(sort_map, entries);
    let init_top = table
        .symbol_by_name("LblinitGeneratedTopCell")
        .ok_or_else(|| {
            CheckError::Serialization("missing `LblinitGeneratedTopCell` symbol".to_owned())
        })?
        .clone();
    Ok(Term::application(init_top, [init_map]))
}

/// SMT backend shared by every case execution of one gate run.
///
/// Under [`SmtMode::Z3`] the subprocess factory keeps up to one idle Z3 process per worker
/// thread alive between validity calls ([`SubprocessSmtFactory::with_worker_pool`]).
/// Every case gets a fresh [`ValidityDecider`], so query caches never cross case boundaries.
#[derive(Clone, Debug)]
pub(crate) struct FlowSmtBackend {
    factory: SubprocessSmtFactory,
    rlimit: u32,
}

impl FlowSmtBackend {
    /// Builds the run-wide backend for `mode`, or `None` when SMT is disabled.
    ///
    /// # Errors
    /// Returns [`CheckError::Symbolic`] when `mode` requests Z3 but no `z3` binary resolved.
    pub(crate) fn for_mode(
        mode: SmtMode,
        z3: Option<&ResolvedZ3>,
        symbol_table: &Arc<SymbolTable>,
        workers: usize,
    ) -> Result<Option<Self>, CheckError> {
        let SmtMode::Z3 { rlimit, timeout_ms } = mode else {
            return Ok(None);
        };
        let z3 = z3.ok_or_else(|| {
            CheckError::Symbolic(kayo_symbolic::SymbolicError::Engine(
                "SmtMode::Z3 requested but no `z3` executable was found".to_owned(),
            ))
        })?;
        let config = SubprocessSmtConfig::z3(z3.path.clone())
            .with_rlimit(rlimit)
            .with_timeout_ms(timeout_ms);
        let factory = SubprocessSmtFactory::new(config)
            .with_symbol_table(Arc::clone(symbol_table))
            .with_worker_pool(workers.max(1));
        Ok(Some(Self { factory, rlimit }))
    }

    /// Rebinds the backend to `symbol_table` while sharing the same idle-process pool.
    fn rebind(&self, symbol_table: &Arc<SymbolTable>) -> Self {
        Self {
            factory: self.factory.clone().with_symbol_table(Arc::clone(symbol_table)),
            rlimit: self.rlimit,
        }
    }

    /// Builds a per-case decider whose solver sessions raise `nondeterministic` whenever Z3
    /// answers in a way that is not a pure function of the query and `rlimit`.
    fn decider(
        &self,
        theory: &NativeTheory,
        nondeterministic: &Arc<AtomicBool>,
    ) -> Arc<Mutex<ValidityDecider>> {
        let factory = NondeterminismProbe {
            inner: self.factory.clone(),
            tripped: Arc::clone(nondeterministic),
        };
        Arc::new(Mutex::new(ValidityDecider::with_rlimit(
            theory.symbol_table.epoch(),
            self.rlimit,
            Arc::new(factory),
            DEFAULT_SMT_CACHE_CAPACITY,
        )))
    }
}

/// Solver factory decorator that records non-reproducible solver answers.
///
/// A wall-clock timeout, cancellation, unexplained `unknown`, or solver failure depends on host
/// load rather than on the query, so a run that observed one must never be persisted to CAS:
/// replaying it from cache would freeze a load-dependent `OpenReading` forever.
///
/// Every session method is observed: an `Err` from `push`, `pop`, `assert_formula`, or
/// `check_sat` (a dead or killed subprocess, a broken pipe) trips the probe, as does a
/// `check_sat` answer that is not a pure function of the query and `rlimit`.
struct NondeterminismProbe<F> {
    inner: F,
    tripped: Arc<AtomicBool>,
}

impl<F: SmtSolverFactory> SmtSolverFactory for NondeterminismProbe<F> {
    fn is_enabled(&self) -> bool {
        self.inner.is_enabled()
    }

    fn new_scoped_session(
        &self,
        rlimit: u32,
    ) -> Result<Box<dyn SmtSolverSession>, kayo_symbolic::SymbolicError> {
        match self.inner.new_scoped_session(rlimit) {
            Ok(inner) => Ok(Box::new(ProbedSmtSession {
                inner,
                tripped: Arc::clone(&self.tripped),
            })),
            Err(err) => {
                self.tripped.store(true, Ordering::Relaxed);
                Err(err)
            }
        }
    }
}

struct ProbedSmtSession {
    inner: Box<dyn SmtSolverSession>,
    tripped: Arc<AtomicBool>,
}

impl ProbedSmtSession {
    fn observe<T>(
        &self,
        result: Result<T, kayo_symbolic::SymbolicError>,
    ) -> Result<T, kayo_symbolic::SymbolicError> {
        if result.is_err() {
            self.tripped.store(true, Ordering::Relaxed);
        }
        result
    }
}

impl SmtSolverSession for ProbedSmtSession {
    fn push(&mut self) -> Result<(), kayo_symbolic::SymbolicError> {
        let result = self.inner.push();
        self.observe(result)
    }

    fn pop(&mut self) -> Result<(), kayo_symbolic::SymbolicError> {
        let result = self.inner.pop();
        self.observe(result)
    }

    fn assert_formula(
        &mut self,
        formula: &kayo_symbolic::native::Predicate,
    ) -> Result<(), kayo_symbolic::SymbolicError> {
        let result = self.inner.assert_formula(formula);
        self.observe(result)
    }

    fn check_sat(&mut self) -> Result<SmtSatResult, kayo_symbolic::SymbolicError> {
        let result = self.inner.check_sat();
        if result.as_ref().is_ok_and(|r| !r.is_cacheable()) {
            self.tripped.store(true, Ordering::Relaxed);
        }
        self.observe(result)
    }
}

fn execute_native_case(
    kore_to_kast: &FxHashMap<String, String>,
    theory: &Arc<NativeTheory>,
    initial_term: Term,
    budget: ExecutionBudget,
    coverage: CoverageConfig,
    smt: Option<&FlowSmtBackend>,
) -> Result<CachedCaseRun, CheckError> {
    execute_native_case_tracked(kore_to_kast, theory, initial_term, budget, coverage, smt)
        .map(|(run, _)| run)
}

/// Executes one case and reports whether any solver answer was non-reproducible
/// (see [`NondeterminismProbe`]); such runs must not be persisted.
fn execute_native_case_tracked(
    kore_to_kast: &FxHashMap<String, String>,
    theory: &Arc<NativeTheory>,
    initial_term: Term,
    budget: ExecutionBudget,
    coverage: CoverageConfig,
    smt: Option<&FlowSmtBackend>,
) -> Result<(CachedCaseRun, bool), CheckError> {
    let nondeterministic = Arc::new(AtomicBool::new(false));
    let engine = RewriteEngine::new(Arc::clone(theory))
        .with_smt(smt.map(|backend| backend.decider(theory, &nondeterministic)));
    let initial_state = PatternState::from_term(initial_term);
    let outcome = engine.execute_single_path(
        initial_state,
        ReadingPolicy::strict_abort_open(),
        budget,
        coverage,
    )?;

    let (answer, answer_kore, answer_kind, k_cell_empty) =
        if let Some(final_state) = outcome.states.first() {
            let k_empty = is_k_cell_empty(extract_cell(&final_state.term, "Lbl'-LT-'k'-GT-'"));
            if let Some(ans_raw) = extract_cell(&final_state.term, "Lbl'-LT-'answer'-GT-'") {
                let unwrapped = unwrap_kseq_single(ans_raw);
                let ans_term =
                    answer_term_from_native(unwrapped, kore_to_kast, &theory.symbol_table);
                let kind = answer_kind_for_stop(Some(&ans_term), outcome.stop_reason);
                let kore_text = term_to_kore_pattern(unwrapped, &theory.symbol_table)
                    .ok()
                    .map(|pat| pat.to_kore_string());
                (Some(ans_term), kore_text, kind, k_empty)
            } else {
                (
                    None,
                    None,
                    answer_kind_for_stop(None, outcome.stop_reason),
                    k_empty,
                )
            }
        } else {
            (
                None,
                None,
                answer_kind_for_stop(None, outcome.stop_reason),
                true,
            )
        };

    let (hit_rules, consulted_buckets, poll_profile) = outcome.trace.map_or_else(
        || (Vec::new(), Vec::new(), None),
        |t| (t.hit_rules, t.consulted_buckets, t.poll_profile),
    );

    let run = CachedCaseRun {
        answer,
        answer_kore,
        answer_kind,
        k_cell_empty,
        steps: outcome.steps,
        polls: outcome.polls,
        stop_reason: outcome.stop_reason,
        stop_detail: outcome.stop_detail,
        hit_rules,
        consulted_buckets,
        poll_profile,
    };
    Ok((run, nondeterministic.load(Ordering::Relaxed)))
}

fn build_worker_pool(workers: usize) -> Result<rayon::ThreadPool, CheckError> {
    rayon::ThreadPoolBuilder::new()
        .num_threads(workers.max(1))
        .stack_size(kayo_par::WORKER_STACK_BYTES)
        .build()
        .map_err(|err| CheckError::StoreIntegrity(format!("failed to create worker pool: {err}")))
}

/// Case input texts read exactly once, in `FlowCase::inputs` order, plus their digest.
pub(crate) struct LoadedCaseInputs {
    pub(crate) digest: ContentDigest,
    pub(crate) texts: Vec<(String, String)>,
}

impl LoadedCaseInputs {
    fn text(&self, name: &str) -> Option<&str> {
        self.texts
            .iter()
            .find(|(var, _)| var == name)
            .map(|(_, text)| text.as_str())
    }
}

pub(crate) fn load_case_inputs(case: &FlowCase) -> Result<LoadedCaseInputs, CheckError> {
    let texts = case
        .inputs
        .iter()
        .map(|(var_name, input)| Ok((var_name.clone(), input.load_text()?)))
        .collect::<Result<Vec<_>, CheckError>>()?;
    let digest = hash_case_inputs(texts.iter().map(|(k, v)| (k.as_str(), v.as_str())));
    Ok(LoadedCaseInputs { digest, texts })
}

fn hash_case_inputs<'a>(texts: impl IntoIterator<Item = (&'a str, &'a str)>) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(FLOW_INPUTS_DIGEST_DOMAIN);
    for (var_name, text) in texts {
        hasher.update(var_name.as_bytes());
        hasher.update(&[0]);
        hasher.update(&(text.len() as u64).to_le_bytes());
        hasher.update(text.as_bytes());
    }
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

/// Evaluates all (or filtered) cases of `flow` against the live compiled specification with
/// content-addressed caching and structural KORE ruling judgment.
///
/// The CAS is consulted only when the running executable has a persistable fingerprint;
/// otherwise [`FlowGateReport::cache_bypass`] records why it was skipped.
///
/// # Errors
/// Returns [`CheckError`] on input I/O, parsing, CAS integrity, or symbolic execution failure.
pub fn run_flow_gate(
    flow: &FlowConfig,
    compiled: &CompiledFlowSpec,
    cas: Option<&CasStore>,
    options: &FlowGateOptions,
) -> Result<FlowGateReport, CheckError> {
    run_flow_gate_with_identity(flow, compiled, cas, options, flow_engine_identity())
}

#[expect(
    clippy::too_many_lines,
    reason = "5-stage baseline pipeline: parallel probe, parallel execution, batch persist, ruling judge, same_theory check"
)]
fn run_flow_gate_with_identity(
    flow: &FlowConfig,
    compiled: &CompiledFlowSpec,
    cas: Option<&CasStore>,
    options: &FlowGateOptions,
    engine_id: Option<String>,
) -> Result<FlowGateReport, CheckError> {
    let workers = resolve_worker_count(
        options.max_workers,
        options.reserve_ram_gib,
        options.per_worker_mib,
    )?;
    let max_polls = options
        .poll_limit_override
        .or(flow.budget.baseline_max_polls);
    let max_depth = options.max_depth_override.or(flow.budget.max_depth);

    let mut budget = ExecutionBudget::unbounded();
    if let Some(p) = max_polls {
        budget = budget.with_max_polls(p);
    }
    if let Some(d) = max_depth {
        budget = budget.with_max_steps(d);
    }
    if let Some(mb) = flow.budget.memory_mb {
        budget = budget.with_max_memory_bytes(mb.saturating_mul(1024 * 1024));
    }
    if let Some(ms) = flow.budget.time_ms {
        budget = budget.with_wall_deadline(Duration::from_millis(ms));
    }

    let coverage = CoverageConfig {
        track_rule_hits: options.track_coverage,
        track_consulted_buckets: options.track_coverage,
        retain_trace: false,
        profile_polls: options.profile_polls,
    };

    let cache_bypass = (cas.is_some() && !options.profile_polls && engine_id.is_none())
        .then(|| "ephemeral-toolchain".to_owned());
    let effective_cas = if options.profile_polls || engine_id.is_none() {
        None
    } else {
        cas
    };
    let engine_version = engine_id.unwrap_or_default();
    let z3 = if matches!(options.smt_mode, SmtMode::Z3 { .. }) {
        resolved_z3()
    } else {
        None
    };
    let smt = FlowSmtBackend::for_mode(
        options.smt_mode,
        z3,
        &compiled.theory.symbol_table,
        workers,
    )?;

    let selected: Vec<&FlowCase> = flow
        .cases
        .iter()
        .filter(|c| options.filter_cases.is_empty() || options.filter_cases.contains(&c.id))
        .collect();

    // 0. Validate every `[expect]` cell and active waiver `reaches` against the compiled spec
    //    before executing any case so malformed expectations fail loudly naming the program.
    for case in &selected {
        if let Some(ruling) = &case.ruling {
            validate_ruling_against_spec(&case.id, ruling, &compiled.known_kast_labels)?;
        }
        if let Some(waiver) = flow.expectation_waiver(&case.id)
            && let Some(reaches) = &waiver.reaches
        {
            validate_ruling_against_spec(
                &format!("waiver:{}", case.id),
                reaches,
                &compiled.known_kast_labels,
            )?;
        }
    }

    let _cas_lease = effective_cas
        .map(|store| store.acquire_lease("flow-gate"))
        .transpose()?;

    // 1. Read every case input exactly once in parallel, derive run keys and sort hooks, then
    //    probe the CAS with batched ref and blob reads.
    let pool = build_worker_pool(workers)?;
    let hook_memo = SortHookMemo::default();
    let loaded: Vec<ProbedCase> = pool.install(|| {
        selected
            .par_iter()
            .map(|case| {
                let inputs = load_case_inputs(case)?;
                let hooks = hook_memo.get(&inputs);
                let run_key = flow_run_cache_key(&FlowRunKeyInputs {
                    spec_digest: compiled.definition_digest,
                    fallback_grammar_digest: compiled.fallback_grammar_digest,
                    inputs_digest: inputs.digest,
                    max_polls,
                    max_depth,
                    memory_mb: flow.budget.memory_mb,
                    track_coverage: options.track_coverage,
                    smt_mode: options.smt_mode,
                    z3,
                    external_hooks: None,
                    engine_version: &engine_version,
                });
                Ok((run_key, inputs, hooks))
            })
            .collect::<Result<Vec<_>, CheckError>>()
    })?;
    let hits = probe_flow_cache(effective_cas, &loaded)?;

    let mut sort_hooks: Vec<Arc<SortHookMap>> = Vec::with_capacity(loaded.len());
    let mut runs_by_idx: Vec<Option<(CachedCaseRun, bool)>> = Vec::with_capacity(loaded.len());
    let mut misses: Vec<(usize, ContentDigest, LoadedCaseInputs)> = Vec::new();
    for (idx, ((run_key, inputs, hooks), hit)) in loaded.into_iter().zip(hits).enumerate() {
        sort_hooks.push(hooks);
        if let Some(run) = hit {
            runs_by_idx.push(Some((run, true)));
        } else {
            runs_by_idx.push(None);
            misses.push((idx, run_key, inputs));
        }
    }
    let cache_misses = misses.len();
    let cache_hits = runs_by_idx.len() - cache_misses;

    // 2. Execute all CAS misses in parallel on the RAM-sized thread pool, reusing the texts
    //    already read in step 1.
    let executed_misses: Vec<(usize, ContentDigest, CachedCaseRun, bool)> = pool.install(|| {
        misses
            .par_iter()
            .map(|(idx, run_key, inputs)| {
                let init_term = compiled.build_initial_config_from_loaded(inputs)?;
                let (run, nondeterministic_smt) = execute_native_case_tracked(
                    &compiled.kore_to_kast,
                    &compiled.theory,
                    init_term,
                    budget,
                    coverage,
                    smt.as_ref(),
                )?;
                Ok((*idx, *run_key, run, nondeterministic_smt))
            })
            .collect::<Result<Vec<_>, CheckError>>()
    })?;
    drop(misses);

    // 3. Batch-persist newly computed runs and locked refs into CAS.
    if let Some(store) = effective_cas
        && !executed_misses.is_empty()
    {
        persist_flow_gate_runs(store, &executed_misses)?;
    }

    for (idx, _, run, _) in executed_misses {
        runs_by_idx[idx] = Some((run, false));
    }

    // 4. Judge every case structurally against its ruling, boundary, and waiver.
    let mut outcomes = Vec::with_capacity(selected.len());
    let mut sort_hooks_by_id: FxHashMap<&str, Arc<SortHookMap>> = FxHashMap::default();
    let mut holds = 0_usize;
    let mut waived = 0_usize;
    let mut does_not_hold = 0_usize;
    let mut inconclusive = 0_usize;

    for ((case, slot), case_hooks) in selected.iter().zip(runs_by_idx).zip(sort_hooks) {
        let Some((run, was_cached)) = slot else {
            return Err(CheckError::StoreIntegrity(format!(
                "missing execution result for case `{}`",
                case.id
            )));
        };
        let boundary = flow.boundary_status(&case.id);
        let active_waiver = flow.expectation_waiver(&case.id);
        let mut judgment = judge_answer_against_ruling_with_hooks(
            run.answer.as_ref(),
            run.k_cell_empty,
            run.stop_reason,
            case.ruling.as_ref(),
            boundary,
            active_waiver,
            &case_hooks,
        );
        if let Some(diff) =
            answer_shape_difference(flow.answer_shape, run.stop_reason, run.answer.as_ref())
        {
            judgment.determination = Determination::DoesNotHold;
            judgment.waived = false;
            judgment.waiver_lapsed = false;
            judgment.difference = Some(diff);
        }
        sort_hooks_by_id.insert(case.id.as_str(), case_hooks);

        match (judgment.determination, judgment.waived) {
            (Determination::Holds, false) => holds += 1,
            (Determination::Holds, true) => waived += 1,
            (Determination::DoesNotHold, _) => does_not_hold += 1,
            (Determination::Inconclusive, _) => inconclusive += 1,
        }

        let answer_expect = run.answer.as_ref().map(AnswerTerm::to_expect_cell);
        outcomes.push(CaseGateOutcome {
            id: case.id.clone(),
            subject: Subject::Specification,
            determination: judgment.determination,
            waived: judgment.waived,
            waiver_lapsed: judgment.waiver_lapsed,
            answer_kind: judgment.answer_kind,
            answer: run.answer,
            answer_kore: run.answer_kore,
            answer_expect,
            k_cell_empty: run.k_cell_empty,
            steps: run.steps,
            polls: run.polls,
            stop_reason: run.stop_reason,
            stop_detail: run.stop_detail,
            hit_rules: run.hit_rules,
            consulted_buckets: run.consulted_buckets,
            poll_profile: run.poll_profile,
            difference: judgment.difference,
            cached: was_cached,
        });
    }

    // 5. Evaluate `[[same_theory]]` baseline determinacy pairs.
    let same_theory_findings =
        evaluate_same_theory_pairs(&flow.same_theory, &outcomes, &sort_hooks_by_id);

    Ok(FlowGateReport {
        spec_digest: compiled.definition_digest,
        workers_used: workers,
        total: outcomes.len(),
        holds,
        waived,
        does_not_hold,
        inconclusive,
        cache_hits,
        cache_misses,
        cache_bypass,
        cases: outcomes,
        same_theory_findings,
    })
}

fn probe_flow_cache(
    store: Option<&CasStore>,
    loaded: &[ProbedCase],
) -> Result<Vec<Option<CachedCaseRun>>, CheckError> {
    let Some(store) = store else {
        return Ok(loaded.iter().map(|_| None).collect());
    };
    let keys: Vec<ContentDigest> = loaded.iter().map(|(key, _, _)| *key).collect();
    let targets = store.get_refs_batch(FLOW_CACHE_NAMESPACE, &keys)?;
    let present: Vec<ContentDigest> = targets.iter().flatten().copied().collect();
    // Corrupt blobs and refs are already quarantined as misses by the store; a verified blob
    // whose payload no longer decodes is a per-case miss that re-execution overwrites.
    let blobs = match store.get_typed_batch::<CachedCaseRun>(ArtifactKind::RunArtifact, &present) {
        Ok(blobs) => blobs,
        Err(StoreError::Integrity(detail)) => {
            eprintln!("flow-gate cache: undecodable run entry treated as a miss: {detail}");
            present
                .iter()
                .map(|digest| {
                    store
                        .get_typed::<CachedCaseRun>(ArtifactKind::RunArtifact, digest)
                        .unwrap_or(None)
                })
                .collect()
        }
        Err(err) => return Err(err.into()),
    };
    let mut blobs = blobs.into_iter();
    Ok(targets
        .into_iter()
        .map(|target| target.and_then(|_| blobs.next().flatten()))
        .collect())
}

type SortHookKey = ([u8; 32], Option<String>);

type ProbedCase = (ContentDigest, LoadedCaseInputs, Arc<SortHookMap>);

#[derive(Default)]
struct SortHookMemo {
    defaults: std::sync::OnceLock<Arc<SortHookMap>>,
    by_definition: std::sync::Mutex<FxHashMap<SortHookKey, Arc<SortHookMap>>>,
}

impl SortHookMemo {
    fn get(&self, loaded: &LoadedCaseInputs) -> Arc<SortHookMap> {
        let Some(def_text) = loaded.text("DEF") else {
            return Arc::clone(
                self.defaults
                    .get_or_init(|| Arc::new(SortHookMap::standard_defaults())),
            );
        };
        let module = loaded
            .text("MODULE")
            .map(str::trim)
            .filter(|m| !m.is_empty())
            .map(str::to_owned);
        let key = (*blake3::hash(def_text.as_bytes()).as_bytes(), module);
        let cached = self
            .by_definition
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(&key)
            .cloned();
        if let Some(hit) = cached {
            return hit;
        }
        let computed = Arc::new(SortHookMap::from_kore_source(def_text, key.1.as_deref()));
        Arc::clone(
            self.by_definition
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .entry(key)
                .or_insert(computed),
        )
    }
}

// -------------------------------------------------------------------------------------------------
// Same-Theory Determinacy Comparison & Kill Classification
// -------------------------------------------------------------------------------------------------

/// Compares two case outcomes under the `[[same_theory]]` determinacy relation:
/// - A run that did not finish decides nothing: the pair is [`Determination::Inconclusive`], also
///   when both sides stopped for the same reason.
/// - Tickets (`unsupported(_)`) never constitute a disagreement unless `same_kind` is `true`
///   (see [`same_theory_answers_agree_with_mode`]).
/// - Finals (`done(Fs)`) compare **whole** structurally.
/// - Non-finals (`nomodel`, `refused`, `unwritable`, `undetermined`, `open`) compare **by kind only**.
#[must_use]
pub fn same_theory_answers_agree(
    left: Option<&AnswerTerm>,
    left_stop: StopReason,
    right: Option<&AnswerTerm>,
    right_stop: StopReason,
) -> Determination {
    same_theory_answers_agree_with_mode(left, left_stop, right, right_stop, false)
}

/// Compares two case outcomes under `[[same_theory]]`, optionally requiring identical answer kind
/// even when one side is a ticket (`same_kind = true`), normalizing domain values at standard
/// builtin hooked sorts.
#[must_use]
pub fn same_theory_answers_agree_with_mode(
    left: Option<&AnswerTerm>,
    left_stop: StopReason,
    right: Option<&AnswerTerm>,
    right_stop: StopReason,
    same_kind: bool,
) -> Determination {
    let defaults = SortHookMap::standard_defaults();
    same_theory_answers_agree_with_hooks(
        left,
        left_stop,
        &defaults,
        right,
        right_stop,
        &defaults,
        same_kind,
    )
}

/// Compares two case outcomes under `[[same_theory]]` using explicit per-side [`SortHookMap`]
/// tables so domain-value literals at hooked sorts are compared by canonical value.
#[must_use]
pub fn same_theory_answers_agree_with_hooks(
    left: Option<&AnswerTerm>,
    left_stop: StopReason,
    left_hooks: &SortHookMap,
    right: Option<&AnswerTerm>,
    right_stop: StopReason,
    right_hooks: &SortHookMap,
    same_kind: bool,
) -> Determination {
    if left_stop != StopReason::Finished || right_stop != StopReason::Finished {
        return Determination::Inconclusive;
    }
    let holds_when = |agree: bool| {
        if agree {
            Determination::Holds
        } else {
            Determination::DoesNotHold
        }
    };
    let (Some(l), Some(r)) = (left, right) else {
        return holds_when(left.is_none() && right.is_none());
    };
    let lk = l.answer_kind();
    let rk = r.answer_kind();
    if !same_kind && (lk.is_ticket() || rk.is_ticket()) {
        return Determination::Holds;
    }
    if lk != rk {
        return Determination::DoesNotHold;
    }
    if lk == AnswerKind::Finals {
        let norm_l = normalize_answer_term(l, left_hooks);
        let norm_r = normalize_answer_term(r, right_hooks);
        holds_when(compare_answer_terms_at(&norm_l, &norm_r, &mut Vec::new()).is_none())
    } else {
        Determination::Holds
    }
}

/// Compares two case outcomes under `[[same_theory]]` with explicit per-side [`SortHookMap`]
/// tables and pair options (`same_kind` and `same_spelling`).
///
/// When `same_spelling` is `true`, `done(Fs)` answers are compared by exact parsed form (skipping
/// hooked-sort domain-value canonicalization) so distinct spellings of one element disagree.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "explicit per-side outcomes, hook tables, and pair mode flags keep comparison pure"
)]
pub fn same_theory_answers_agree_with_options(
    left: Option<&AnswerTerm>,
    left_stop: StopReason,
    left_hooks: &SortHookMap,
    right: Option<&AnswerTerm>,
    right_stop: StopReason,
    right_hooks: &SortHookMap,
    same_kind: bool,
    same_spelling: bool,
) -> Determination {
    if same_spelling {
        let empty = SortHookMap::empty();
        same_theory_answers_agree_with_hooks(
            left,
            left_stop,
            &empty,
            right,
            right_stop,
            &empty,
            same_kind,
        )
    } else {
        same_theory_answers_agree_with_hooks(
            left,
            left_stop,
            left_hooks,
            right,
            right_stop,
            right_hooks,
            same_kind,
        )
    }
}

fn evaluate_same_theory_pairs<H: std::borrow::Borrow<SortHookMap>>(
    pairs: &[SameTheoryPair],
    outcomes: &[CaseGateOutcome],
    sort_hooks_by_id: &FxHashMap<&str, H>,
) -> Vec<SameTheoryFinding> {
    let by_id: FxHashMap<&str, &CaseGateOutcome> = outcomes
        .iter()
        .map(|o| (o.id.as_str(), o))
        .collect();
    let empty_hooks = SortHookMap::empty();
    let mut findings = Vec::new();
    for pair in pairs {
        let (Some(l), Some(r)) = (by_id.get(pair.left.as_str()), by_id.get(pair.right.as_str()))
        else {
            continue;
        };
        let l_hooks = sort_hooks_by_id
            .get(pair.left.as_str())
            .map_or(&empty_hooks, <H as std::borrow::Borrow<SortHookMap>>::borrow);
        let r_hooks = sort_hooks_by_id
            .get(pair.right.as_str())
            .map_or(&empty_hooks, <H as std::borrow::Borrow<SortHookMap>>::borrow);
        let determination = same_theory_answers_agree_with_options(
            l.answer.as_ref(),
            l.stop_reason,
            l_hooks,
            r.answer.as_ref(),
            r.stop_reason,
            r_hooks,
            pair.same_kind,
            pair.same_spelling,
        );
        if determination == Determination::DoesNotHold {
            findings.push(SameTheoryFinding {
                left: pair.left.clone(),
                right: pair.right.clone(),
                relation: pair.relation.clone(),
                reason: format!(
                    "same_theory ({}) disagreement: left={:?}, right={:?}",
                    pair.relation, l.answer_kind, r.answer_kind
                ),
            });
        }
    }
    findings
}

/// Returns `true` when `answer` is `done(Fs)` containing at least one conditioned final
/// (`kore'And` whose conjunct includes a predicate `kore'Ceil`, `kore'Not`, `kore'Equals`, or `kore'In`).
#[must_use]
pub fn is_conditioned_answer(answer: &AnswerTerm) -> bool {
    let AnswerTerm::Apply { label, args } = answer else {
        return false;
    };
    if label != "done" {
        return false;
    }
    let [AnswerTerm::Set(finals)] = args.as_slice() else {
        return false;
    };
    finals.iter().any(is_conditioned_kore_pattern)
}

fn is_conditioned_kore_pattern(term: &AnswerTerm) -> bool {
    let AnswerTerm::Apply { label, args } = term else {
        return false;
    };
    if label != "kore'And" {
        return false;
    }
    contains_condition_predicate(args)
}

fn contains_condition_predicate(terms: &[AnswerTerm]) -> bool {
    for term in terms {
        if let AnswerTerm::Apply { label, args } = term {
            if matches!(
                label.as_str(),
                "kore'Ceil" | "kore'Not" | "kore'Equals" | "kore'In" | "kore'Floor"
            ) {
                return true;
            }
            if contains_condition_predicate(args) {
                return true;
            }
        }
    }
    false
}

/// Returns `true` when `answer` is a conditioned final whose condition is a residual definedness
/// guard (`\ceil(...)` inside a conditioned `done(Fs)` final).
#[must_use]
pub fn is_residual_answer(answer: &AnswerTerm) -> bool {
    if !is_conditioned_answer(answer) {
        return false;
    }
    let AnswerTerm::Apply { args, .. } = answer else {
        return false;
    };
    let [AnswerTerm::Set(finals)] = args.as_slice() else {
        return false;
    };
    finals.iter().any(contains_ceil_predicate)
}

fn contains_ceil_predicate(term: &AnswerTerm) -> bool {
    match term {
        AnswerTerm::Apply { label, args } => {
            label == "kore'Ceil" || args.iter().any(contains_ceil_predicate)
        }
        AnswerTerm::Set(elems) => elems.iter().any(contains_ceil_predicate),
        _ => false,
    }
}

/// Input context for classifying a mutant run on a single corpus case.
#[derive(Clone, Copy, Debug)]
pub struct MutantKillContext<'a> {
    /// Canonical case identifier.
    pub case_id: &'a str,
    /// Baseline `<answer>` cell, when present.
    pub baseline_answer: Option<&'a AnswerTerm>,
    /// Baseline `<answer>` kind.
    pub baseline_kind: AnswerKind,
    /// Baseline stop reason (`StopReason::Finished` vs budget/timeout exhaustion).
    pub baseline_stop: StopReason,
    /// Baseline determination (`Holds`, `DoesNotHold`, or `Inconclusive`).
    pub baseline_determination: Determination,
    /// `true` when the baseline held without an expectation waiver.
    pub baseline_holds_unwaived: bool,
    /// Mutant `<answer>` cell, when present.
    pub mutant_answer: Option<&'a AnswerTerm>,
    /// `true` when the mutant `<k>` cell was empty upon halting.
    pub mutant_k_empty: bool,
    /// Mutant stop reason.
    pub mutant_stop: StopReason,
    /// `true` when a non-terminating mutant (`PollLimit` / `StepLimit`) exhausted at least the
    /// manifest's ruled poll/step bound (not merely a lower `work_factor` cap or wall deadline).
    pub mutant_hit_ruled_bound: bool,
    /// Case argued ruling (`[expect] ends`), when present.
    pub ruling: Option<&'a Ruling>,
    /// Boundary classification (`BOUNDARY.toml`), when present.
    pub boundary: Option<BoundaryStatus>,
    /// Active expectation waiver for this case, when present.
    pub waiver: Option<&'a Waiver>,
    /// Programs that owe their argued end (`OWED.toml`).
    pub owed: &'a BTreeSet<String>,
    /// Programs judged directly by their ruling document (`RULED.toml`).
    pub ruled: &'a BTreeMap<String, RuledWhy>,
    /// Hooked-sort map for value-based domain-value comparison.
    pub sort_hooks: &'a SortHookMap,
}

/// Classifies the kill outcome of a mutant run on a single case by grading the mutant against the
/// control's argued end rather than merely diffing against the baseline's answer.
///
/// Unified kill rule:
/// - At a control with a ruling (`ruling = Some(_)`), a mutant is killed **iff** its outcome is
///   rejected by the control's end while the baseline's answer was accepted (including deterministic
///   poll/step-bound exhaustion at an `Inside`, owed control whose baseline finished unwaived).
/// - When the baseline is [`Determination::Inconclusive`] (or did not finish), a mutant is NEVER
///   counted killed from a difference with the unfinished baseline: it is judged only against the
///   case's argued end (killed when the argued end refutes it, [`KillClass::Inconclusive`] otherwise).
/// - An answer equal to the finished baseline's, or ticket-against-ticket, is never a kill.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "unified control-end kill grading handles non-terminating, inconclusive-baseline, ruled, and fallback cases sequentially"
)]
pub fn classify_mutant_kill_with_context(ctx: &MutantKillContext<'_>) -> KillClass {
    let baseline_inconclusive = ctx.baseline_determination == Determination::Inconclusive
        || ctx.baseline_stop != StopReason::Finished;
    // Waived or unwaived, the baseline's answer was accepted by the case's end. Every kill below
    // step 2 requires it: a mutant that diverges from a rejected baseline proves nothing.
    let baseline_accepted =
        !baseline_inconclusive && ctx.baseline_determination == Determination::Holds;

    // 1. Non-terminating mutant (`PollLimit` / `StepLimit` / `DeadlineExceeded` / `OpenReading`):
    //    At an Inside, owed control whose baseline finished and held unwaived, exhausting the
    //    deterministic ruled poll/step bound is a totality kill (`KillClass::PollLimit`).
    if ctx.mutant_stop != StopReason::Finished {
        if !baseline_inconclusive
            && ctx.baseline_holds_unwaived
            && ctx.owed.contains(ctx.case_id)
            && ctx.boundary == Some(BoundaryStatus::Inside)
            && ctx.mutant_hit_ruled_bound
            && matches!(ctx.mutant_stop, StopReason::PollLimit | StopReason::StepLimit)
        {
            return KillClass::PollLimit;
        }
        return KillClass::Inconclusive;
    }

    // 2. Inconclusive baseline: never diff against an unfinished baseline. Judge only against the
    //    program's argued end: killed if the end refutes it, inconclusive otherwise.
    if baseline_inconclusive {
        let Some(ruling) = ctx.ruling else {
            return KillClass::Inconclusive;
        };
        let judgment = judge_answer_against_ruling_with_hooks(
            ctx.mutant_answer,
            ctx.mutant_k_empty,
            ctx.mutant_stop,
            Some(ruling),
            ctx.boundary,
            ctx.waiver,
            ctx.sort_hooks,
        );
        if judgment.determination != Determination::DoesNotHold {
            return KillClass::Inconclusive;
        }
        let mutant_kind = ctx
            .mutant_answer
            .map_or(AnswerKind::Stuck, AnswerTerm::answer_kind);
        if mutant_kind == AnswerKind::Stuck {
            return KillClass::StuckLeaf;
        }
        let Some(m_ans) = ctx.mutant_answer else {
            return KillClass::StuckLeaf;
        };
        return classify_value_or_conditioned_kill(None, m_ans);
    }

    if !baseline_accepted {
        return KillClass::Survived;
    }

    // 3. Stuck leaf: mutant halted with work remaining in <k> and missing/non-answer <answer>.
    let mutant_kind = ctx
        .mutant_answer
        .map_or(AnswerKind::Stuck, AnswerTerm::answer_kind);
    if mutant_kind == AnswerKind::Stuck && ctx.baseline_kind != AnswerKind::Stuck {
        return KillClass::StuckLeaf;
    }
    let Some(m_ans) = ctx.mutant_answer else {
        return if ctx.mutant_k_empty {
            KillClass::Survived
        } else {
            KillClass::StuckLeaf
        };
    };

    // An answer equal to the finished baseline's is never a kill.
    if let Some(b_ans) = ctx.baseline_answer
        && compare_answer_terms_with_hooks(b_ans, m_ans, ctx.sort_hooks).is_none()
    {
        return KillClass::Survived;
    }

    // Ticket-against-ticket (e.g. baseline was a waived or boundary-admitted ticket and mutant
    // also answers a ticket) is never a kill.
    if ctx.baseline_kind.is_ticket() && mutant_kind.is_ticket() {
        return KillClass::Survived;
    }

    // 4. Unified control-end grading when a ruling is present: a mutant is killed iff the
    //    control's end rejects its answer while the baseline's answer was accepted.
    if let Some(r) = ctx.ruling {
        // Promote `RuledWhy::TicketValue` without explicit boundary metadata to `Outside` so
        // boundary ticket admission is preserved for callers without full boundary maps.
        let effective_boundary = if ctx.boundary.is_none()
            && ctx.ruled.get(ctx.case_id) == Some(&RuledWhy::TicketValue)
        {
            Some(BoundaryStatus::Outside)
        } else {
            ctx.boundary
        };
        // When the baseline held unwaived (no waiver needed), do not let an obsolete waiver excuse
        // a mutant regression; when the baseline itself relied on a waiver, honour that waiver.
        let effective_waiver = if ctx.baseline_holds_unwaived {
            None
        } else {
            ctx.waiver
        };
        let judgment = judge_answer_against_ruling_with_hooks(
            Some(m_ans),
            ctx.mutant_k_empty,
            ctx.mutant_stop,
            Some(r),
            effective_boundary,
            effective_waiver,
            ctx.sort_hooks,
        );
        if judgment.determination == Determination::Holds {
            return KillClass::Survived;
        }
        return classify_value_or_conditioned_kill(ctx.baseline_answer, m_ans);
    }

    // 5. Fallback for synthetic/unruled cases (no `[expect]` / `end.toml`): compare against the
    //    finished baseline directly.
    if mutant_kind.is_ticket() {
        if !ctx.baseline_kind.is_ticket()
            && ctx.owed.contains(ctx.case_id)
            && ctx.baseline_holds_unwaived
        {
            return KillClass::ValueDiff;
        }
        return KillClass::Survived;
    }
    if ctx.baseline_kind.is_ticket() {
        return classify_value_or_conditioned_kill(ctx.baseline_answer, m_ans);
    }
    let Some(b_ans) = ctx.baseline_answer else {
        return KillClass::ValueDiff;
    };
    if compare_answer_terms_with_hooks(b_ans, m_ans, ctx.sort_hooks).is_none() {
        return KillClass::Survived;
    }
    classify_value_or_conditioned_kill(Some(b_ans), m_ans)
}

/// Grades [`classify_mutant_kill_with_context`] in the kill taxonomy shared with the lang-side
/// mutation gate.
#[must_use]
pub fn classify_mutant_kill(ctx: &MutantKillContext<'_>) -> MutantKillClass {
    classify_mutant_kill_with_context(ctx).into()
}

fn classify_value_or_conditioned_kill(
    baseline: Option<&AnswerTerm>,
    mutant: &AnswerTerm,
) -> KillClass {
    let base_residual = baseline.is_some_and(is_residual_answer);
    let mut_residual = is_residual_answer(mutant);
    if base_residual || mut_residual {
        return KillClass::Residual;
    }
    let base_cond = baseline.is_some_and(is_conditioned_answer);
    let mut_cond = is_conditioned_answer(mutant);
    if base_cond || mut_cond {
        return KillClass::Conditioned;
    }
    KillClass::ValueDiff
}

// -------------------------------------------------------------------------------------------------
// Multi-Module Mutation Resolution & Live Mutation Gate (`run_flow_mutations`)
// -------------------------------------------------------------------------------------------------

/// Resolution status of one `[[mutation]]` entry against a flow's `.k` source closure.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedMutationEntry {
    /// Mutation identifier.
    pub id: String,
    /// Relative paths of `.k` files modified by this mutation.
    pub target_files: Vec<PathBuf>,
    /// Optional error message if resolution failed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Summary of resolving an entire `MUTATIONS.toml` catalog against a flow's specification files
/// (works identically on single-file `kore.k` and 12-module `kore.k`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationResolutionReport {
    /// Total mutations inspected.
    pub total: usize,
    /// Mutations resolved cleanly with unique anchors.
    pub resolved: usize,
    /// Mutations that failed resolution (missing or ambiguous anchors).
    pub unresolved: usize,
    /// Per-mutation resolution details.
    pub entries: Vec<ResolvedMutationEntry>,
}

struct PatchedSources {
    sources: Vec<KSource>,
    modified_indices: Vec<usize>,
    rule_patches: Option<Vec<KRulePatch>>,
}

/// Verifies that applying `spec` via incremental rule patching ([`KFrontend::patch_rules`])
/// produces the exact same compiled KORE `Definition` and `definition_digest()` as a fresh
/// [`KFrontend::compile`] of the patched `.k` files.
///
/// Returns `Ok(true)` when incremental rule patching was eligible and matched fresh compile
/// bit-for-bit, or `Ok(false)` when the mutation fell back to fresh compile only.
///
/// # Errors
/// Returns [`CheckError`] if applying the mutation, compiling, or verifying parity fails.
pub fn verify_mutation_patch_parity(
    frontend: &dyn KFrontend,
    req: &KCompileRequest,
    default_entry: &Path,
    spec: &MutationSpec,
    base_ws: &dyn KWorkspace,
) -> Result<bool, CheckError> {
    let sources = frontend.load_sources(req)?;
    let patched =
        apply_mutation_to_closure(spec, &sources, default_entry, Some((frontend, base_ws)))?;
    let fresh_ws = frontend.compile(&req.with_sources(patched.sources), &NullTelemetrySink)?;
    if let Err(err) = kayo_kore::validate_definition(fresh_ws.definition()) {
        return Err(CheckError::Serialization(format!(
            "fresh compile invalid KORE for `{}`: {err}",
            spec.id
        )));
    }
    if let Some(rule_patches) = &patched.rule_patches {
        let patched_ws = match frontend.patch_rules(base_ws, rule_patches)? {
            KPatchOutcome::Applied { workspace, .. } => workspace,
            KPatchOutcome::FallbackRequired { reason } => {
                return Err(CheckError::Serialization(format!(
                    "incremental patch fell back ({reason}) for `{}`",
                    spec.id
                )));
            }
        };
        if patched_ws.definition_digest() != fresh_ws.definition_digest()
            || patched_ws.definition() != fresh_ws.definition()
        {
            return Err(CheckError::Serialization(format!(
                "patch-vs-fresh-compile mismatch for `{}` (patch={} vs fresh={})",
                spec.id,
                patched_ws.definition_digest(),
                fresh_ws.definition_digest()
            )));
        }
        return Ok(true);
    }
    Ok(false)
}

/// Resolves every mutation in `catalog` against `flow`'s `.k` specification source closure.
///
/// # Errors
/// Returns [`CheckError`] if loading the specification's `.k` source files fails.
pub fn resolve_flow_mutations(
    flow: &FlowConfig,
    catalog: &MutationCatalog,
) -> Result<MutationResolutionReport, CheckError> {
    let sources = RustKFrontend.load_sources(&flow.compile_request())?;
    let default_entry = flow
        .spec
        .entry_relative
        .file_name()
        .map_or_else(|| flow.spec.entry_relative.clone(), PathBuf::from);

    let mut entries = Vec::with_capacity(catalog.mutation.len());
    let mut resolved = 0_usize;
    let mut unresolved = 0_usize;

    for spec in &catalog.mutation {
        match apply_mutation_to_closure(spec, &sources, &default_entry, None) {
            Ok(patched) => {
                resolved += 1;
                let files = patched
                    .modified_indices
                    .into_iter()
                    .map(|idx| sources[idx].path.clone())
                    .collect();
                entries.push(ResolvedMutationEntry {
                    id: spec.id.clone(),
                    target_files: files,
                    error: None,
                });
            }
            Err(err) => {
                unresolved += 1;
                entries.push(ResolvedMutationEntry {
                    id: spec.id.clone(),
                    target_files: Vec::new(),
                    error: Some(err.to_string()),
                });
            }
        }
    }

    Ok(MutationResolutionReport {
        total: catalog.mutation.len(),
        resolved,
        unresolved,
        entries,
    })
}

fn is_disk_source(path: &Path) -> bool {
    // Embedded standard builtins have synthetic paths like `builtin/domains.md`.
    !path.starts_with("builtin/")
}

fn find_source_index(sources: &[KSource], target: &Path) -> Option<usize> {
    // Exact path suffix match first, then filename match.
    if let Some(pos) = sources
        .iter()
        .position(|s| is_disk_source(&s.path) && s.path.ends_with(target))
    {
        return Some(pos);
    }
    let target_name = target.file_name()?;
    sources
        .iter()
        .position(|s| is_disk_source(&s.path) && s.path.file_name() == Some(target_name))
}

#[expect(
    clippy::too_many_lines,
    reason = "applies single-file and multi-module fallback edits and module inserts atomically"
)]
fn apply_mutation_to_closure(
    spec: &MutationSpec,
    sources: &[KSource],
    default_entry: &Path,
    workspace: Option<(&dyn KFrontend, &dyn KWorkspace)>,
) -> Result<PatchedSources, CheckError> {
    let mut working: Vec<KSource> = sources.to_vec();
    let mut modified: BTreeSet<usize> = BTreeSet::new();
    let mut candidate_rule_patches: Vec<KRulePatch> = Vec::new();
    let mut incremental_eligible = spec.insert.is_empty();

    // Group edits by resolved file, supporting multi-module fallback when `file == default_entry`.
    for (edit_idx, edit) in spec.edit.iter().enumerate() {
        let single_edit_spec = MutationSpec {
            id: spec.id.clone(),
            misunderstanding: spec.misunderstanding.clone(),
            expect: spec.expect,
            edit: vec![edit.clone()],
            insert: Vec::new(),
            waived: None,
            while_waived: None,
            killers: Vec::new(),
        };
        let requested_file = edit.resolved_file(default_entry);

        // 1. Try the directly named file first.
        let direct_idx = find_source_index(&working, requested_file);
        let applied_idx = if let Some(idx) = direct_idx
            && let Ok(updated) = single_edit_spec.apply_to_source_with_default(
                requested_file,
                default_entry,
                &working[idx].contents,
            ) {
            if incremental_eligible
                && let Some((frontend, ws)) = workspace
                && let Some(rp) =
                    try_extract_rule_patch(frontend, ws, &working[idx].contents, &updated)
            {
                if let Some(existing) = candidate_rule_patches
                    .iter_mut()
                    .find(|p| p.sentence_index == rp.sentence_index)
                {
                    existing.replacement_source = rp.replacement_source;
                } else {
                    candidate_rule_patches.push(rp);
                }
            } else {
                incremental_eligible = false;
            }
            working[idx].contents = updated;
            idx
        } else {
            // 2. Multi-module fallback: when `kore.k` was split into modular `.k` files, search all
            //    disk `.k` files in the spec's `requires` closure and require a UNIQUE match!
            let mut matches: Vec<(usize, String)> = Vec::new();
            for (idx, sf) in working.iter().enumerate() {
                if !is_disk_source(&sf.path) {
                    continue;
                }
                if let Ok(updated) = single_edit_spec.apply_to_source_with_default(
                    requested_file,
                    default_entry,
                    &sf.contents,
                ) {
                    matches.push((idx, updated));
                }
            }
            match matches.len() {
                1 => {
                    let (idx, updated) = matches.remove(0);
                    if incremental_eligible
                        && let Some((frontend, ws)) = workspace
                        && let Some(rp) =
                            try_extract_rule_patch(frontend, ws, &working[idx].contents, &updated)
                    {
                        if let Some(existing) = candidate_rule_patches
                            .iter_mut()
                            .find(|p| p.sentence_index == rp.sentence_index)
                        {
                            existing.replacement_source = rp.replacement_source;
                        } else {
                            candidate_rule_patches.push(rp);
                        }
                    } else {
                        incremental_eligible = false;
                    }
                    working[idx].contents = updated;
                    idx
                }
                0 => {
                    return Err(CheckError::Serialization(format!(
                        "mutation `{}` edit #{edit_idx}: anchor not found in `{}` or any required spec module",
                        spec.id,
                        requested_file.display()
                    )));
                }
                n => {
                    return Err(CheckError::Serialization(format!(
                        "mutation `{}` edit #{edit_idx}: anchor matched {n} spec modules ambiguously",
                        spec.id
                    )));
                }
            }
        };
        modified.insert(applied_idx);
    }

    // Apply any module-level insertions.
    for (ins_idx, ins) in spec.insert.iter().enumerate() {
        let single_ins_spec = MutationSpec {
            id: spec.id.clone(),
            misunderstanding: spec.misunderstanding.clone(),
            expect: spec.expect,
            edit: Vec::new(),
            insert: vec![ins.clone()],
            waived: None,
            while_waived: None,
            killers: Vec::new(),
        };
        let requested_file = ins.resolved_file(default_entry);
        let direct_idx = find_source_index(&working, requested_file);
        if let Some(idx) = direct_idx
            && let Ok(updated) = single_ins_spec.apply_to_source_with_default(
                requested_file,
                default_entry,
                &working[idx].contents,
            )
        {
            working[idx].contents = updated;
            modified.insert(idx);
            continue;
        }
        let mut matches = Vec::new();
        for (idx, sf) in working.iter().enumerate() {
            if !is_disk_source(&sf.path) {
                continue;
            }
            if let Ok(updated) = single_ins_spec.apply_to_source_with_default(
                requested_file,
                default_entry,
                &sf.contents,
            ) {
                matches.push((idx, updated));
            }
        }
        if matches.len() == 1 {
            let (idx, updated) = matches.remove(0);
            working[idx].contents = updated;
            modified.insert(idx);
        } else {
            return Err(CheckError::Serialization(format!(
                "mutation `{}` insert #{ins_idx} into module `{}` matched {} files",
                spec.id,
                ins.module,
                matches.len()
            )));
        }
    }

    let rule_patches = (incremental_eligible && !candidate_rule_patches.is_empty())
        .then_some(candidate_rule_patches);

    Ok(PatchedSources {
        sources: working,
        modified_indices: modified.into_iter().collect(),
        rule_patches,
    })
}

/// Attempts to map a single-rule text edit onto a [`KRulePatch`] in `workspace` using the outer
/// bubble spans reported by [`KFrontend::rule_bubbles`], so the mutant can be patched
/// incrementally (~1.5 ms) instead of recompiling all `.k` sources.
///
/// The edit qualifies only when every byte outside the bubbles is unchanged (requires, module
/// headers, imports, syntax declarations, comments), the bubble structure is unchanged, and
/// exactly one labelled `rule` bubble differs.
fn try_extract_rule_patch(
    frontend: &dyn KFrontend,
    workspace: &dyn KWorkspace,
    original: &str,
    patched: &str,
) -> Option<KRulePatch> {
    if original == patched {
        return None;
    }
    let orig_bubbles = frontend
        .rule_bubbles(&KSource::new(PathBuf::new(), original))
        .ok()?;
    let patch_bubbles = frontend
        .rule_bubbles(&KSource::new(PathBuf::new(), patched))
        .ok()?;
    if orig_bubbles.len() != patch_bubbles.len() {
        return None;
    }

    let mut orig_cursor = 0_usize;
    let mut patch_cursor = 0_usize;
    let mut changed: Option<(&KRuleBubble, &KRuleBubble)> = None;
    for (orig_b, patch_b) in orig_bubbles.iter().zip(&patch_bubbles) {
        if orig_b.module != patch_b.module || orig_b.kind != patch_b.kind {
            return None;
        }
        if original.get(orig_cursor..orig_b.span.start)?
            != patched.get(patch_cursor..patch_b.span.start)?
        {
            return None;
        }
        if original.get(orig_b.span.clone())? != patched.get(patch_b.span.clone())? {
            if changed.is_some() || orig_b.kind != KBubbleKind::Rule {
                return None;
            }
            changed = Some((orig_b, patch_b));
        }
        orig_cursor = orig_b.span.end;
        patch_cursor = patch_b.span.end;
    }
    if original.get(orig_cursor..)? != patched.get(patch_cursor..)? {
        return None;
    }

    let (orig_b, patch_b) = changed?;
    let label = orig_b.label.as_deref()?;
    if patch_b.label.as_deref() != Some(label) {
        return None;
    }
    let sentence_index = workspace.sentence_index_for_label(label)?;
    let replacement_source = patched.get(patch_b.span.clone())?.trim().to_owned();
    Some(KRulePatch {
        sentence_index,
        replacement_source,
    })
}

/// Options controlling [`run_flow_mutations`].
#[derive(Clone, Debug)]
pub struct MutationGateOptions {
    /// RAM headroom kept free when sizing worker threads (default `20 GiB`).
    pub reserve_ram_gib: u64,
    /// Estimated memory per worker in MiB (default `512 MiB`).
    pub per_worker_mib: u64,
    /// Optional explicit worker count override.
    pub max_workers: Option<usize>,
    /// When `false` (default), stops each mutant at its first kill.
    pub full: bool,
    /// Optional subset of mutation IDs to run (empty = run all mutations in catalog).
    pub filter_mutations: BTreeSet<String>,
    /// Optional poll floor applied to `max(work_factor * baseline_polls, poll_floor)`.
    pub poll_floor: Option<u64>,
    /// Optional killer-first [`HintsFile`].
    pub hints: Option<HintsFile>,
    /// SMT mode for mutant execution; must match the baseline's [`FlowGateOptions::smt_mode`].
    pub smt_mode: SmtMode,
}

impl Default for MutationGateOptions {
    fn default() -> Self {
        Self {
            reserve_ram_gib: DEFAULT_RESERVE_RAM_GIB,
            per_worker_mib: DEFAULT_PER_WORKER_MIB,
            max_workers: None,
            full: false,
            filter_mutations: BTreeSet::new(),
            poll_floor: None,
            hints: None,
            smt_mode: SmtMode::Disabled,
        }
    }
}

/// Separate campaign summary of corpus cases whose baseline was [`Determination::Inconclusive`]
/// (never counted killed by diffing against an unfinished baseline; judged against argued ends only).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct InconclusiveBaselineSummary {
    /// Sorted list of corpus case IDs whose baseline determination was [`Determination::Inconclusive`].
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub cases: Vec<String>,
    /// Total `(mutant, case)` evaluations on inconclusive-baseline cases judged by argued end only.
    #[serde(default)]
    pub evaluated: usize,
    /// Count of inconclusive-baseline evaluations killed because the case's argued end refuted the mutant.
    #[serde(default)]
    pub killed_by_argued_end: usize,
    /// Count of inconclusive-baseline evaluations left inconclusive (not refuted by argued end, or mutant did not finish).
    #[serde(default)]
    pub inconclusive: usize,
}

impl InconclusiveBaselineSummary {
    /// Returns `true` when there are no inconclusive baseline cases and no evaluations recorded.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.cases.is_empty()
            && self.evaluated == 0
            && self.killed_by_argued_end == 0
            && self.inconclusive == 0
    }
}

const fn is_baseline_inconclusive(case: &CaseGateOutcome) -> bool {
    matches!(case.determination, Determination::Inconclusive)
        || !matches!(case.stop_reason, StopReason::Finished)
}

/// Single kill witness recorded for a mutant.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutantKillWitness {
    /// Case identifier (or `"left | right"` for determinacy pairs).
    pub case_id: String,
    /// Kill class (`stuck-leaf`, `value-diff`, `conditioned`, `residual`, `determinacy`).
    pub kill_class: KillClass,
    /// Mutant `<answer>` kind.
    pub mutant_kind: AnswerKind,
    /// Baseline `<answer>` kind.
    pub baseline_kind: AnswerKind,
    /// Polls consumed by the mutant run.
    pub polls: u64,
    /// `true` when the baseline was [`Determination::Inconclusive`] and this kill came from
    /// refuting the mutant against the case's argued end rather than diffing against a baseline.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub judged_by_argued_end_only: bool,
}

/// Complete gate outcome for one mutant.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutantGateOutcome {
    /// Mutation identifier.
    pub id: String,
    /// Declared expectation (`Kill` or `Survive`).
    pub expectation: MutationExpectation,
    /// Final determination (`Holds`, `DoesNotHold`, or `Inconclusive`).
    pub determination: Determination,
    /// Primary kill class (or `Survived` / `Inconclusive`).
    pub kill_class: KillClass,
    /// `true` when this mutant holds via an active mutation waiver.
    pub waived: bool,
    /// `true` when incremental rule patching succeeded without full recompilation.
    pub patched_incrementally: bool,
    /// Number of cases executed before stopping.
    pub cases_run: usize,
    /// Wall time spent patching, compiling, and evaluating this mutant (ms).
    #[serde(default)]
    pub elapsed_ms: u64,
    /// Recorded kill witnesses (first kill unless `full == true`).
    pub witnesses: Vec<MutantKillWitness>,
    /// Cases with an inconclusive baseline evaluated for this mutant (judged against argued end only).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inconclusive_baseline_cases: Vec<String>,
    /// Optional error message if patching or compilation failed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Aggregate report returned by [`run_flow_mutations`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationGateReport {
    /// Total mutants evaluated.
    pub total: usize,
    /// Mutants killed (expected kills).
    pub killed: usize,
    /// Equivalent mutants (`expect = "survive"`) confirmed surviving.
    pub equivalent_survived: usize,
    /// Mutants holding via an active mutation waiver.
    pub waived: usize,
    /// Unexpected survivors (or unexpected kills of equivalent mutants).
    pub does_not_hold: usize,
    /// Undecided mutants (no kill, at least one inconclusive case).
    pub inconclusive: usize,
    /// Counts grouped by [`KillClass`].
    pub by_kill_class: BTreeMap<KillClass, usize>,
    /// Separate summary of cases whose baseline was [`Determination::Inconclusive`].
    #[serde(default, skip_serializing_if = "InconclusiveBaselineSummary::is_empty")]
    pub inconclusive_baselines: InconclusiveBaselineSummary,
    /// Sorted ids of flow cases absent from the baseline report; no mutant ran on them, so an
    /// `expect = "survive"` certification over a partial baseline is `Inconclusive`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub cases_missing_baseline: Vec<String>,
    /// Per-mutant outcomes in catalog order.
    pub mutants: Vec<MutantGateOutcome>,
}

impl MutationGateReport {
    /// Returns `true` ONLY when at least one mutant was evaluated, zero unexpected survivors or
    /// failures occurred, and zero mutants were inconclusive.
    #[must_use]
    pub const fn passed(&self) -> bool {
        self.total > 0 && self.does_not_hold == 0 && self.inconclusive == 0
    }
}

type MutantWaveEntry<'a> = (&'a str, Option<(CachedCaseRun, KillClass, bool)>);

/// Keeps only wave entries at or before the earliest kill so the result (including which error
/// surfaces) is independent of thread scheduling: every index `<= cutoff` always ran.
fn settle_mutant_wave<T>(
    raw_results: Vec<Result<T, CheckError>>,
    cutoff: usize,
) -> Result<Vec<T>, CheckError> {
    raw_results
        .into_iter()
        .take(cutoff.saturating_add(1))
        .collect()
}

/// Sound fail-closed pruning check: returns `true` ONLY when `base` finished cleanly with tracked
/// `consulted_buckets` and `decide_prune` proves `edit_summary` cannot affect the baseline run.
fn can_reuse_baseline_for_mutant(base: &CaseGateOutcome, edit_summary: &TheoryEditSummary) -> bool {
    if base.stop_reason != StopReason::Finished
        || is_baseline_inconclusive(base)
        || base.consulted_buckets.is_empty()
    {
        return false;
    }
    let trace = DependencyTrace {
        consulted_buckets: base.consulted_buckets.clone(),
        accessed_total_symbols: Vec::new(),
        accessed_functional_symbols: Vec::new(),
        // Conservative non-zero SMT query count so any `[smt-lemma]` edit fails closed to MustRerun.
        smt_queries: 1,
        symbol_access: SymbolAccessRecording::NotRecorded,
    };
    decide_prune(&trace, edit_summary).can_reuse()
}

fn baseline_as_cached_run(base: &CaseGateOutcome) -> CachedCaseRun {
    CachedCaseRun {
        answer: base.answer.clone(),
        answer_kore: base.answer_kore.clone(),
        answer_kind: base.answer_kind,
        k_cell_empty: base.k_cell_empty,
        steps: base.steps,
        polls: base.polls,
        stop_reason: base.stop_reason,
        stop_detail: base.stop_detail.clone(),
        hit_rules: base.hit_rules.clone(),
        consulted_buckets: base.consulted_buckets.clone(),
        poll_profile: None,
    }
}

/// Executes the live mutation gate for `catalog` against `flow`, `compiled`, and `baseline`.
///
/// Patches each mutant incrementally via [`KFrontend::patch_rules`] whenever sound (falling back
/// cleanly to an in-memory [`KFrontend::compile`]), schedules
/// cases in killer-first order with calibrated poll bounds, and classifies every kill into
/// `stuck-leaf`, `value-diff`, `conditioned`, `residual`, or `determinacy`.
///
/// # Errors
/// Returns [`CheckError`] if loading `.k` spec sources fails.
#[expect(
    clippy::too_many_lines,
    reason = "cohesive mutation orchestration loop with incremental patching, killer-first scheduling, and determinacy pair checking"
)]
pub fn run_flow_mutations(
    flow: &FlowConfig,
    compiled: &CompiledFlowSpec,
    baseline: &FlowGateReport,
    catalog: &MutationCatalog,
    options: &MutationGateOptions,
) -> Result<MutationGateReport, CheckError> {
    let frontend = compiled.frontend();
    let request = flow.compile_request();
    let base_sources = frontend.load_sources(&request)?;
    let default_entry = flow
        .spec
        .entry_relative
        .file_name()
        .map_or_else(|| flow.spec.entry_relative.clone(), PathBuf::from);

    let baseline_by_id: FxHashMap<&str, &CaseGateOutcome> = baseline
        .cases
        .iter()
        .map(|c| (c.id.as_str(), c))
        .collect();
    let case_by_id: FxHashMap<&str, &FlowCase> = flow
        .cases
        .iter()
        .map(|c| (c.id.as_str(), c))
        .collect();
    let cases_missing_baseline = cases_missing_from_baseline(flow, &baseline_by_id);

    // Calibrated poll floor for small baseline cases (`max(work_factor * baseline_polls, floor)`).
    let poll_floor = options.poll_floor.unwrap_or(50_000);
    let work_factor = flow.budget.work_factor.max(1);
    let workers = resolve_worker_count(
        options.max_workers,
        options.reserve_ram_gib,
        options.per_worker_mib,
    )?;
    let pool = build_worker_pool(workers)?;
    let z3 = if matches!(options.smt_mode, SmtMode::Z3 { .. }) {
        resolved_z3()
    } else {
        None
    };
    let base_smt = FlowSmtBackend::for_mode(
        options.smt_mode,
        z3,
        &compiled.theory.symbol_table,
        workers,
    )?;

    // Pre-parse all corpus case KAST inputs ONCE across the RAM-sized worker pool.
    let preparsed_list: Result<Vec<(&str, PreParsedCaseInputs)>, CheckError> = pool.install(|| {
        flow.cases
            .par_iter()
            .map(|c| preparse_case_inputs(compiled, c).map(|pp| (c.id.as_str(), pp)))
            .collect()
    });
    let preparsed_by_id: FxHashMap<&str, PreParsedCaseInputs> =
        preparsed_list?.into_iter().collect();

    // Pre-index baseline rule coverage: sentence_index -> case_ids that hit that rule.
    let mut coverage_witnesses: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
    for c in &baseline.cases {
        for &rule_idx in &c.hit_rules {
            coverage_witnesses
                .entry(rule_idx)
                .or_default()
                .push(c.id.as_str());
        }
    }

    // Identify baseline-agreeing `[[same_theory]]` pairs eligible for determinacy kills.
    let empty_hooks = SortHookMap::empty();
    let eligible_pairs: Vec<&SameTheoryPair> = flow
        .same_theory
        .iter()
        .filter(|pair| {
            let (Some(l), Some(r)) = (
                baseline_by_id.get(pair.left.as_str()),
                baseline_by_id.get(pair.right.as_str()),
            ) else {
                return false;
            };
            let l_hooks = preparsed_by_id
                .get(pair.left.as_str())
                .map_or(&empty_hooks, |p| &p.sort_hooks);
            let r_hooks = preparsed_by_id
                .get(pair.right.as_str())
                .map_or(&empty_hooks, |p| &p.sort_hooks);
            same_theory_answers_agree_with_options(
                l.answer.as_ref(),
                l.stop_reason,
                l_hooks,
                r.answer.as_ref(),
                r.stop_reason,
                r_hooks,
                pair.same_kind,
                pair.same_spelling,
            )
            .is_holds()
        })
        .collect();

    // Collect inconclusive baseline cases separately so the campaign reports them explicitly
    // and schedules finished baselines ahead of them.
    let mut inconclusive_baseline_case_ids: Vec<String> = baseline
        .cases
        .iter()
        .filter(|c| is_baseline_inconclusive(c))
        .map(|c| c.id.clone())
        .collect();
    inconclusive_baseline_case_ids.sort();
    let mut inconclusive_baselines = InconclusiveBaselineSummary {
        cases: inconclusive_baseline_case_ids,
        evaluated: 0,
        killed_by_argued_end: 0,
        inconclusive: 0,
    };

    // Pre-sort default case order by finished baselines first, then cheapest baseline polls.
    let mut cheapest_cases: Vec<&str> = baseline.cases.iter().map(|c| c.id.as_str()).collect();
    cheapest_cases.sort_by_key(|id| {
        baseline_by_id
            .get(id)
            .map_or((true, u64::MAX), |c| (is_baseline_inconclusive(c), c.polls))
    });

    let selected_mutants: Vec<&MutationSpec> = catalog
        .mutation
        .iter()
        .filter(|m| {
            options.filter_mutations.is_empty() || options.filter_mutations.contains(&m.id)
        })
        .collect();

    let mut mutants_out = Vec::with_capacity(selected_mutants.len());
    let mut by_kill_class: BTreeMap<KillClass, usize> = BTreeMap::new();
    let mut killed = 0_usize;
    let mut equivalent_survived = 0_usize;
    let mut waived = 0_usize;
    let mut does_not_hold = 0_usize;
    let mut inconclusive = 0_usize;

    let early_exit_poll_floor = flow
        .budget
        .baseline_max_polls
        .unwrap_or(200_000)
        .max(poll_floor);

    for spec in selected_mutants {
        let mutant_started = Instant::now();
        let record_inconclusive_error = |err: CheckError,
                                         cases_run: usize,
                                         patched_incrementally: bool,
                                         inconclusive_baseline_cases: Vec<String>,
                                         inconclusive: &mut usize,
                                         by_kill_class: &mut BTreeMap<KillClass, usize>,
                                         mutants_out: &mut Vec<MutantGateOutcome>| {
            *inconclusive += 1;
            *by_kill_class.entry(KillClass::Inconclusive).or_insert(0) += 1;
            mutants_out.push(MutantGateOutcome {
                id: spec.id.clone(),
                expectation: spec.effective_expectation(),
                determination: Determination::Inconclusive,
                kill_class: KillClass::Inconclusive,
                waived: false,
                patched_incrementally,
                cases_run,
                elapsed_ms: u64::try_from(mutant_started.elapsed().as_millis())
                    .unwrap_or(u64::MAX),
                witnesses: Vec::new(),
                inconclusive_baseline_cases,
                error: Some(err.to_string()),
            });
        };

        let patched = match apply_mutation_to_closure(
            spec,
            &base_sources,
            &default_entry,
            Some((frontend, &*compiled.workspace)),
        ) {
            Ok(p) => p,
            Err(err) => {
                record_inconclusive_error(
                    err,
                    0,
                    false,
                    Vec::new(),
                    &mut inconclusive,
                    &mut by_kill_class,
                    &mut mutants_out,
                );
                continue;
            }
        };

        // Incremental rule patch first (~1.5 ms), falling back to full source compilation if needed.
        let mut patched_incrementally = false;
        let touched_rule_indices: Vec<u32> = patched
            .rule_patches
            .as_ref()
            .map(|rps| rps.iter().map(|rp| rp.sentence_index).collect())
            .unwrap_or_default();

        let incremental_ws = patched.rule_patches.as_ref().and_then(|rule_patches| {
            match frontend.patch_rules(&*compiled.workspace, rule_patches) {
                Ok(KPatchOutcome::Applied { workspace, .. }) => Some(workspace),
                Ok(KPatchOutcome::FallbackRequired { .. }) | Err(_) => None,
            }
        });
        let mutant_ws_res = if let Some(ws) = incremental_ws {
            patched_incrementally = true;
            Ok(ws)
        } else {
            frontend
                .compile(&request.with_sources(patched.sources.clone()), &NULL_TELEMETRY)
                .map_err(CheckError::from)
        };
        let mutant_ws = match mutant_ws_res {
            Ok(ws) => ws,
            Err(err) => {
                record_inconclusive_error(
                    err,
                    0,
                    false,
                    Vec::new(),
                    &mut inconclusive,
                    &mut by_kill_class,
                    &mut mutants_out,
                );
                continue;
            }
        };

        let mutant_def = mutant_ws.definition();
        let (mutant_theory, edit_summary, _overlaid) = match overlay_kore_definition_rules(
            &compiled.theory,
            compiled.workspace.definition(),
            mutant_def,
            &flow.spec.main_module,
        ) {
            Ok(res) => res,
            Err(err) => {
                record_inconclusive_error(
                    CheckError::from(err),
                    0,
                    patched_incrementally,
                    Vec::new(),
                    &mut inconclusive,
                    &mut by_kill_class,
                    &mut mutants_out,
                );
                continue;
            }
        };
        let shared_symbol_table =
            Arc::ptr_eq(&mutant_theory.symbol_table, &compiled.theory.symbol_table);
        let owned_kast_to_symbol = (!shared_symbol_table)
            .then(|| build_kast_label_map(mutant_def, &mutant_theory.symbol_table));
        let owned_kore_to_kast =
            (!shared_symbol_table).then(|| build_kore_to_kast_label_map(mutant_def));
        let mutant_kast_to_symbol = owned_kast_to_symbol
            .as_ref()
            .unwrap_or(&compiled.kast_to_symbol);
        let mutant_kore_to_kast = owned_kore_to_kast
            .as_ref()
            .unwrap_or(&compiled.kore_to_kast);
        let owned_smt = base_smt
            .as_ref()
            .filter(|_| !shared_symbol_table)
            .map(|backend| backend.rebind(&mutant_theory.symbol_table));
        let mutant_smt = owned_smt.as_ref().or(base_smt.as_ref());

        // Build killer-first schedule: declared killers -> hints -> coverage witnesses -> cheapest.
        let schedule = build_killer_first_schedule(
            spec,
            options.hints.as_ref(),
            &touched_rule_indices,
            &coverage_witnesses,
            &cheapest_cases,
            &baseline_by_id,
        );

        let mut witnesses: Vec<MutantKillWitness> = Vec::new();
        let mut mutant_inconclusive_baseline_cases: Vec<String> = Vec::new();
        let mut mutant_runs: FxHashMap<&str, CachedCaseRun> = FxHashMap::default();
        let mut had_inconclusive = false;
        let mut cases_run = 0_usize;
        let mut mutant_exec_error: Option<CheckError> = None;

        // Evaluate cases in deterministic parallel waves so killed mutants exit in the first wave
        // while surviving mutants utilize all RAM-sized workers cleanly.
        let wave_size = (workers * 2).max(16);

        for wave in schedule.chunks(wave_size) {
            let earliest_kill_idx = AtomicUsize::new(usize::MAX);
            let raw_results: Vec<Result<MutantWaveEntry<'_>, CheckError>> =
                pool.install(|| {
                    wave.par_iter()
                        .enumerate()
                        .map(|(idx, &case_id)| {
                            if !options.full && idx > earliest_kill_idx.load(Ordering::Acquire) {
                                return Ok((case_id, None));
                            }
                            let (Some(case), Some(base), Some(preparsed)) = (
                                case_by_id.get(case_id),
                                baseline_by_id.get(case_id),
                                preparsed_by_id.get(case_id),
                            ) else {
                                return Ok((case_id, None));
                            };
                            if can_reuse_baseline_for_mutant(base, &edit_summary) {
                                return Ok((
                                    case_id,
                                    Some((baseline_as_cached_run(base), KillClass::Survived, true)),
                                ));
                            }
                            let case_floor = if base.answer_kind == AnswerKind::Refused
                                || base.answer_kind.is_ticket()
                            {
                                early_exit_poll_floor
                            } else {
                                poll_floor
                            };
                            let poll_limit = base
                                .polls
                                .saturating_mul(work_factor)
                                .max(case_floor)
                                .max(1);
                            let mut budget = ExecutionBudget::unbounded().with_max_polls(poll_limit);
                            if let Some(d) = flow.budget.max_depth {
                                budget = budget.with_max_steps(d);
                            }
                            if let Some(mb) = flow.budget.memory_mb {
                                budget = budget.with_max_memory_bytes(mb.saturating_mul(1024 * 1024));
                            }
                            if let Some(ms) = flow.budget.time_ms {
                                budget = budget.with_wall_deadline(Duration::from_millis(ms));
                            }

                            let init_term = build_initial_config_from_preparsed(
                                preparsed,
                                &mutant_theory,
                                mutant_kast_to_symbol,
                            )?;
                            let mut effective_poll_limit = poll_limit;
                            let mut m_run = execute_native_case(
                                mutant_kore_to_kast,
                                &mutant_theory,
                                init_term.clone(),
                                budget,
                                CoverageConfig::default(),
                                mutant_smt,
                            )?;
                            // If a mutant hit an early `work_factor * baseline_polls` cutoff below
                            // the manifest's ruled `baseline_max_polls`, re-run up to
                            // `baseline_max_polls` so slower honest mutants get graded by their
                            // real answer and true runaways past the ruled bound are proven kills.
                            if m_run.stop_reason == StopReason::PollLimit
                                && let Some(ruled_bound) = flow.budget.baseline_max_polls
                                && effective_poll_limit < ruled_bound
                            {
                                effective_poll_limit = ruled_bound;
                                let ruled_budget = budget.with_max_polls(ruled_bound);
                                m_run = execute_native_case(
                                    mutant_kore_to_kast,
                                    &mutant_theory,
                                    init_term,
                                    ruled_budget,
                                    CoverageConfig::default(),
                                    mutant_smt,
                                )?;
                            }
                            let mutant_hit_ruled_bound = match m_run.stop_reason {
                                StopReason::PollLimit => flow
                                    .budget
                                    .baseline_max_polls
                                    .is_some_and(|ruled_bound| effective_poll_limit >= ruled_bound),
                                StopReason::StepLimit => true,
                                _ => false,
                            };
                            let mut kc = classify_mutant_kill_with_context(&MutantKillContext {
                                case_id,
                                baseline_answer: base.answer.as_ref(),
                                baseline_kind: base.answer_kind,
                                baseline_stop: base.stop_reason,
                                baseline_determination: base.determination,
                                baseline_holds_unwaived: base.determination == Determination::Holds
                                    && !base.waived,
                                mutant_answer: m_run.answer.as_ref(),
                                mutant_k_empty: m_run.k_cell_empty,
                                mutant_stop: m_run.stop_reason,
                                mutant_hit_ruled_bound,
                                ruling: case.ruling.as_ref(),
                                boundary: flow.boundary_status(case_id),
                                waiver: flow.expectation_waiver(case_id),
                                owed: &flow.owed,
                                ruled: &flow.ruled,
                                sort_hooks: &preparsed.sort_hooks,
                            });
                            if kc == KillClass::Survived
                                && base.determination == Determination::Holds
                                && answer_shape_difference(
                                    flow.answer_shape,
                                    m_run.stop_reason,
                                    m_run.answer.as_ref(),
                                )
                                .is_some()
                            {
                                kc = KillClass::ValueDiff;
                            }
                            if kc.is_kill() && !options.full {
                                earliest_kill_idx.fetch_min(idx, Ordering::AcqRel);
                            }
                            Ok((case_id, Some((m_run, kc, false))))
                        })
                        .collect()
                });
            let cutoff = if options.full {
                usize::MAX
            } else {
                earliest_kill_idx.into_inner()
            };
            let wave_results = settle_mutant_wave(raw_results, cutoff);

            let entries = match wave_results {
                Ok(entries) => entries,
                Err(err) => {
                    mutant_exec_error = Some(err);
                    break;
                }
            };

            let mut stop_after_wave = false;
            for (case_id, outcome_opt) in entries {
                let Some((m_run, kc, pruned)) = outcome_opt else {
                    continue;
                };
                if !pruned {
                    cases_run += 1;
                }
                let m_kind = m_run.answer_kind;
                let m_polls = m_run.polls;
                let base_opt = baseline_by_id.get(case_id).copied();
                let base_kind = base_opt.map_or(AnswerKind::Stuck, |b| b.answer_kind);
                let base_inconclusive = base_opt.is_some_and(is_baseline_inconclusive);
                mutant_runs.insert(case_id, m_run);

                if base_inconclusive {
                    mutant_inconclusive_baseline_cases.push(case_id.to_owned());
                    inconclusive_baselines.evaluated += 1;
                    if kc.is_kill() {
                        inconclusive_baselines.killed_by_argued_end += 1;
                    } else {
                        inconclusive_baselines.inconclusive += 1;
                    }
                }

                if kc.is_kill() {
                    witnesses.push(MutantKillWitness {
                        case_id: case_id.to_owned(),
                        kill_class: kc,
                        mutant_kind: m_kind,
                        baseline_kind: base_kind,
                        polls: m_polls,
                        judged_by_argued_end_only: base_inconclusive,
                    });
                    if !options.full {
                        stop_after_wave = true;
                        break;
                    }
                } else if kc == KillClass::Inconclusive {
                    had_inconclusive = true;
                }
            }
            if stop_after_wave {
                break;
            }
        }

        if let Some(err) = mutant_exec_error {
            record_inconclusive_error(
                err,
                cases_run,
                patched_incrementally,
                mutant_inconclusive_baseline_cases,
                &mut inconclusive,
                &mut by_kill_class,
                &mut mutants_out,
            );
            continue;
        }

        // Check `[[same_theory]]` determinacy pairs if still unkilled (or `--full`).
        if (witnesses.is_empty() || options.full) && !eligible_pairs.is_empty() {
            let missing_sides: Vec<&str> = eligible_pairs
                .iter()
                .flat_map(|pair| [pair.left.as_str(), pair.right.as_str()])
                .filter(|side| !mutant_runs.contains_key(side))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            if !missing_sides.is_empty() {
                let side_results: Result<Vec<(&str, CachedCaseRun, bool)>, CheckError> =
                    pool.install(|| {
                        missing_sides
                            .par_iter()
                            .filter_map(|&side| {
                                let (Some(base), Some(preparsed)) =
                                    (baseline_by_id.get(side), preparsed_by_id.get(side))
                                else {
                                    return None;
                                };
                                if can_reuse_baseline_for_mutant(base, &edit_summary) {
                                    return Some(Ok((side, baseline_as_cached_run(base), true)));
                                }
                                let case_floor = if base.answer_kind == AnswerKind::Refused
                                    || base.answer_kind.is_ticket()
                                {
                                    early_exit_poll_floor
                                } else {
                                    poll_floor
                                };
                                let poll_limit = base
                                    .polls
                                    .saturating_mul(work_factor)
                                    .max(case_floor)
                                    .max(1);
                                let mut budget =
                                    ExecutionBudget::unbounded().with_max_polls(poll_limit);
                                if let Some(d) = flow.budget.max_depth {
                                    budget = budget.with_max_steps(d);
                                }
                                if let Some(mb) = flow.budget.memory_mb {
                                    budget = budget
                                        .with_max_memory_bytes(mb.saturating_mul(1024 * 1024));
                                }
                                if let Some(ms) = flow.budget.time_ms {
                                    budget = budget.with_wall_deadline(Duration::from_millis(ms));
                                }
                                let run = build_initial_config_from_preparsed(
                                    preparsed,
                                    &mutant_theory,
                                    mutant_kast_to_symbol,
                                )
                                .and_then(|init_term| {
                                    execute_native_case(
                                        mutant_kore_to_kast,
                                        &mutant_theory,
                                        init_term,
                                        budget,
                                        CoverageConfig::default(),
                                        mutant_smt,
                                    )
                                });
                                Some(run.map(|r| (side, r, false)))
                            })
                            .collect()
                    });
                match side_results {
                    Ok(sides) => {
                        for (side, m_run, pruned) in sides {
                            if !pruned {
                                cases_run += 1;
                            }
                            mutant_runs.insert(side, m_run);
                        }
                    }
                    Err(err) => {
                        record_inconclusive_error(
                            err,
                            cases_run,
                            patched_incrementally,
                            mutant_inconclusive_baseline_cases,
                            &mut inconclusive,
                            &mut by_kill_class,
                            &mut mutants_out,
                        );
                        continue;
                    }
                }
            }
            for pair in &eligible_pairs {
                let (Some(l_run), Some(r_run)) = (
                    mutant_runs.get(pair.left.as_str()),
                    mutant_runs.get(pair.right.as_str()),
                ) else {
                    continue;
                };
                let l_hooks = preparsed_by_id
                    .get(pair.left.as_str())
                    .map_or(&empty_hooks, |p| &p.sort_hooks);
                let r_hooks = preparsed_by_id
                    .get(pair.right.as_str())
                    .map_or(&empty_hooks, |p| &p.sort_hooks);
                let determination = same_theory_answers_agree_with_options(
                    l_run.answer.as_ref(),
                    l_run.stop_reason,
                    l_hooks,
                    r_run.answer.as_ref(),
                    r_run.stop_reason,
                    r_hooks,
                    pair.same_kind,
                    pair.same_spelling,
                );
                had_inconclusive |= determination == Determination::Inconclusive;
                if determination == Determination::DoesNotHold {
                    witnesses.push(MutantKillWitness {
                        case_id: format!("{} | {}", pair.left, pair.right),
                        kill_class: KillClass::Determinacy,
                        mutant_kind: l_run.answer_kind,
                        baseline_kind: r_run.answer_kind,
                        polls: l_run.polls.saturating_add(r_run.polls),
                        judged_by_argued_end_only: false,
                    });
                    if !options.full {
                        break;
                    }
                }
            }
        }

        let primary_class = witnesses.first().map_or_else(
            || {
                if had_inconclusive {
                    KillClass::Inconclusive
                } else {
                    KillClass::Survived
                }
            },
            |w| w.kill_class,
        );

        let is_waived = flow.mutation_waiver(&spec.id).is_some() || spec.waived.is_some();
        let expectation = spec.effective_expectation();
        let survived_without_evidence = expectation == MutationExpectation::Survive
            && (mutant_runs.is_empty() || !cases_missing_baseline.is_empty());
        let (determination, used_waiver) = match (
            expectation,
            MutantKillClass::from(primary_class).is_kill(),
        ) {
            (MutationExpectation::Kill, true) => {
                killed += 1;
                (Determination::Holds, false)
            }
            (MutationExpectation::Survive, false)
                if !had_inconclusive && !survived_without_evidence =>
            {
                equivalent_survived += 1;
                (Determination::Holds, false)
            }
            (_, false) if had_inconclusive || survived_without_evidence => {
                inconclusive += 1;
                (Determination::Inconclusive, false)
            }
            (_, false) if is_waived => {
                waived += 1;
                (Determination::Holds, true)
            }
            (MutationExpectation::Survive, true) | (_, false) => {
                does_not_hold += 1;
                (Determination::DoesNotHold, false)
            }
        };

        *by_kill_class.entry(primary_class).or_insert(0) += 1;
        mutants_out.push(MutantGateOutcome {
            id: spec.id.clone(),
            expectation,
            determination,
            kill_class: primary_class,
            waived: used_waiver,
            patched_incrementally,
            cases_run,
            elapsed_ms: u64::try_from(mutant_started.elapsed().as_millis()).unwrap_or(u64::MAX),
            witnesses,
            inconclusive_baseline_cases: mutant_inconclusive_baseline_cases,
            error: None,
        });
    }

    Ok(MutationGateReport {
        total: mutants_out.len(),
        killed,
        equivalent_survived,
        waived,
        does_not_hold,
        inconclusive,
        by_kill_class,
        inconclusive_baselines,
        cases_missing_baseline,
        mutants: mutants_out,
    })
}

/// Flow case ids the baseline report does not cover, sorted.
fn cases_missing_from_baseline(
    flow: &FlowConfig,
    baseline_by_id: &FxHashMap<&str, &CaseGateOutcome>,
) -> Vec<String> {
    let mut missing: Vec<String> = flow
        .cases
        .iter()
        .filter(|c| !baseline_by_id.contains_key(c.id.as_str()))
        .map(|c| c.id.clone())
        .collect();
    missing.sort();
    missing
}

fn build_killer_first_schedule<'a>(
    spec: &'a MutationSpec,
    hints: Option<&'a HintsFile>,
    touched_rule_indices: &[u32],
    coverage_witnesses: &FxHashMap<u32, Vec<&'a str>>,
    cheapest_cases: &[&'a str],
    baseline_by_id: &FxHashMap<&'a str, &'a CaseGateOutcome>,
) -> Vec<&'a str> {
    let mut seen: FxHashSet<&str> = FxHashSet::default();
    let mut order: Vec<&str> = Vec::with_capacity(cheapest_cases.len());

    // 1. Declared killers on the mutation entry (finished baselines first).
    let mut declared: Vec<&str> = Vec::new();
    for CaseId(killer) in &spec.killers {
        if let Some((&k, _)) = baseline_by_id.get_key_value(killer.as_str()) {
            declared.push(k);
        }
    }
    declared.sort_by_key(|id| baseline_by_id.get(id).is_none_or(|c| is_baseline_inconclusive(c)));
    for k in declared {
        if seen.insert(k) {
            order.push(k);
        }
    }

    // 2. Recorded killer hints from `HintsFile` (skipping inconclusive baselines so they run last).
    if let Some(h) = hints
        && let Some(killers) = h.fastest_killers.get(&spec.id)
    {
        for CaseId(killer) in killers {
            if let Some((&k, base)) = baseline_by_id.get_key_value(killer.as_str())
                && !is_baseline_inconclusive(base)
                && seen.insert(k)
            {
                order.push(k);
            }
        }
    }

    // 3. Coverage witnesses that hit any mutated rule index (finished baselines first, cheapest first).
    let mut cov_candidates: Vec<&str> = Vec::new();
    for &rule_idx in touched_rule_indices {
        if let Some(cases) = coverage_witnesses.get(&rule_idx) {
            cov_candidates.extend(cases.iter().copied());
        }
    }
    cov_candidates.sort_by_key(|id| {
        baseline_by_id
            .get(id)
            .map_or((true, u64::MAX), |c| (is_baseline_inconclusive(c), c.polls))
    });
    for c in cov_candidates {
        if seen.insert(c) {
            order.push(c);
        }
    }

    // 4. All remaining baseline cases (finished baselines cheapest-first, inconclusive baselines last).
    for &c in cheapest_cases {
        if seen.insert(c) {
            order.push(c);
        }
    }

    order
}

/// Computes a deterministic digest over a [`FlowGateReport`]'s per-case answers for lock verification.
#[must_use]
pub fn digest_flow_gate_report(report: &FlowGateReport) -> ContentDigest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"kayo-check:v1:flow-gate-report\0");
    hasher.update(report.spec_digest.as_bytes());
    for case in &report.cases {
        hasher.update(case.id.as_bytes());
        hasher.update(&[0]);
        let det_byte = match case.determination {
            Determination::Holds => 1,
            Determination::DoesNotHold => 2,
            Determination::Inconclusive => 3,
        };
        hasher.update(&[det_byte, u8::from(case.waived)]);
        if let Some(kore) = &case.answer_kore {
            hasher.update(digest_bytes(kore.as_bytes()).as_bytes());
        }
    }
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

// -------------------------------------------------------------------------------------------------
// Unit Tests
// -------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_kore::{parse_pattern, pattern_to_kast};
    use tempfile::tempdir;

    #[test]
    fn property_edit_is_never_reused() {
        use kayo_symbolic::TheoryKind;
        use kayo_symbolic::native::symbol::SymbolId;

        let base = CaseGateOutcome {
            id: "case-clean".to_owned(),
            subject: Subject::Specification,
            determination: Determination::Holds,
            waived: false,
            waiver_lapsed: false,
            answer_kind: AnswerKind::Finals,
            answer: None,
            answer_kore: None,
            answer_expect: None,
            k_cell_empty: true,
            steps: 1,
            polls: 10,
            stop_reason: StopReason::Finished,
            stop_detail: None,
            hit_rules: Vec::new(),
            consulted_buckets: vec![ConsultedBucket::new(TheoryKind::Function, 3, 50)],
            poll_profile: None,
            difference: None,
            cached: false,
        };
        let disjoint = TheoryEditSummary {
            touched_buckets: vec![ConsultedBucket::new(TheoryKind::Function, 4, 50)],
            ..TheoryEditSummary::default()
        };
        assert!(can_reuse_baseline_for_mutant(&base, &disjoint));

        let property_edit = TheoryEditSummary {
            changed_symbol_properties: vec![SymbolId::new(4)],
            ..disjoint
        };
        assert!(!can_reuse_baseline_for_mutant(&base, &property_edit));
    }

    #[test]
    fn ram_aware_worker_sizing_reserves_20_gib_and_clamps() {
        let meminfo = "MemTotal:       65536000 kB\nMemFree:        10000000 kB\nMemAvailable:   32768000 kB\n";
        assert_eq!(parse_proc_meminfo_available_mib(meminfo), Some(32_000));

        // 32,000 MiB available - 20,480 MiB reserved = 11,520 MiB -> / 512 = 22 workers (capped at 16).
        assert_eq!(compute_worker_count(32_000, 20, 512, 16), 16);
        assert_eq!(compute_worker_count(32_000, 20, 512, 64), 22);

        // Tight RAM (<= 20 GiB free) always clamps safely to 1 worker.
        assert_eq!(compute_worker_count(18_000, 20, 512, 32), 1);
        assert_eq!(compute_worker_count(20_480, 20, 512, 32), 1);
        assert_eq!(compute_worker_count(21_504, 20, 512, 32), 2);
    }

    #[test]
    fn structural_ruling_judge_is_set_permutation_invariant_and_respects_requires() {
        let expect_str = r#"done(`_Set_`(`SetItem`(`kore'App`(#token("Lbla","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))),`SetItem`(`kore'App`(#token("Lblb","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)))))"#;
        let actual_permuted = r#"done(`_Set_`(`SetItem`(`kore'App`(#token("Lblb","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))),`SetItem`(`kore'App`(#token("Lbla","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)))))"#;

        let ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern(expect_str).expect("parse ruling"),
                )]),
                requires: None,
            }],
        };
        let actual = parse_ground_answer(actual_permuted).expect("parse actual");
        let judgment = judge_answer_against_ruling(
            Some(&actual),
            true,
            StopReason::Finished,
            Some(&ruling),
            Some(BoundaryStatus::Inside),
            None,
        );
        assert_eq!(judgment.determination, Determination::Holds);
        assert!(!judgment.waived);
        assert_eq!(judgment.answer_kind, AnswerKind::Finals);

        // Verify `Set:in` predicate on `unsupported(T)`.
        let pred_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern("unsupported(T)").expect("parse unsupported(T)"),
                )]),
                requires: Some(
                    parse_ruling_predicate(
                        r#"`Set:in`(T,`_Set_`(`SetItem`(#token("\"SPEC-A\"","String")),`SetItem`(#token("\"SPEC-B\"","String"))))"#,
                    )
                    .expect("parse Set:in"),
                ),
            }],
        };
        let allowed_ticket =
            parse_ground_answer(r#"unsupported(#token("\"SPEC-B\"","String"))"#).expect("parse");
        let unknown_ticket =
            parse_ground_answer(r#"unsupported(#token("\"SPEC-Z\"","String"))"#).expect("parse");
        assert!(answer_matches_ruling(&allowed_ticket, &pred_ruling));
        assert!(!answer_matches_ruling(&unknown_ticket, &pred_ruling));
    }

    #[test]
    fn boundary_and_waiver_ruling_semantics_hold() {
        let finals_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern(
                        r#"done(`SetItem`(`kore'App`(#token("Lblb","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#,
                    )
                    .expect("parse"),
                )]),
                requires: None,
            }],
        };
        let ticket =
            parse_ground_answer(r#"unsupported(#token("\"SPEC-HOST-SIZE\"","String"))"#).expect("parse");

        // Inside boundary: ticket fails without waiver.
        let inside = judge_answer_against_ruling(
            Some(&ticket),
            true,
            StopReason::Finished,
            Some(&finals_ruling),
            Some(BoundaryStatus::Inside),
            None,
        );
        assert_eq!(inside.determination, Determination::DoesNotHold);
        assert!(inside.difference.is_some());

        // Outside boundary: ticket admitted by BOUNDARY.toml.
        let outside = judge_answer_against_ruling(
            Some(&ticket),
            true,
            StopReason::Finished,
            Some(&finals_ruling),
            Some(BoundaryStatus::Outside),
            None,
        );
        assert_eq!(outside.determination, Determination::Holds);
        assert!(!outside.waived);
        assert_eq!(outside.relation, Relation::BoundaryAdmitted);

        // Inside boundary with matching waiver `reaches`: holds as waived.
        let waiver = Waiver {
            kind: WaiverKind::Expectation,
            program: Some("c1".to_owned()),
            mutation: None,
            reaches: Some(Ruling {
                ends: vec![RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern(r#"unsupported(#token("\"SPEC-HOST-SIZE\"","String"))"#)
                            .expect("parse"),
                    )]),
                    requires: None,
                }],
            }),
            cites: Some("example:ruling-1".to_owned()),
            ticket: Some("SPEC-HOST-SIZE".to_owned()),
            reason: "host size box".to_owned(),
            while_waived: None,
        };
        let waived_judgment = judge_answer_against_ruling(
            Some(&ticket),
            true,
            StopReason::Finished,
            Some(&finals_ruling),
            Some(BoundaryStatus::Inside),
            Some(&waiver),
        );
        assert_eq!(waived_judgment.determination, Determination::Holds);
        assert!(waived_judgment.waived);

        // A waiver that names no `reaches` never waives (fail closed).
        let unanchored = Waiver {
            reaches: None,
            ..waiver.clone()
        };
        let unanchored_judgment = judge_answer_against_ruling(
            Some(&ticket),
            true,
            StopReason::Finished,
            Some(&finals_ruling),
            Some(BoundaryStatus::Inside),
            Some(&unanchored),
        );
        assert_eq!(unanchored_judgment.determination, Determination::DoesNotHold);
        assert!(!unanchored_judgment.waived);

        // Budget exhaustion is always Inconclusive.
        let inc = judge_answer_against_ruling(
            Some(&ticket),
            false,
            StopReason::PollLimit,
            Some(&finals_ruling),
            Some(BoundaryStatus::Inside),
            None,
        );
        assert_eq!(inc.determination, Determination::Inconclusive);
    }

    /// Classifies a mutant against a finished baseline without boundary or waiver metadata.
    #[expect(clippy::too_many_arguments, reason = "mirrors the fields of the kill context")]
    fn classify_finished_mutant(
        case_id: &str,
        baseline_answer: Option<&AnswerTerm>,
        baseline_kind: AnswerKind,
        baseline_holds_unwaived: bool,
        mutant_answer: Option<&AnswerTerm>,
        mutant_k_empty: bool,
        mutant_stop: StopReason,
        ruling: Option<&Ruling>,
        owed: &BTreeSet<String>,
        ruled: &BTreeMap<String, RuledWhy>,
    ) -> KillClass {
        let ctx = MutantKillContext {
            case_id,
            baseline_answer,
            baseline_kind,
            baseline_stop: StopReason::Finished,
            baseline_determination: if baseline_holds_unwaived {
                Determination::Holds
            } else {
                Determination::DoesNotHold
            },
            baseline_holds_unwaived,
            mutant_answer,
            mutant_k_empty,
            mutant_stop,
            mutant_hit_ruled_bound: matches!(
                mutant_stop,
                StopReason::PollLimit | StopReason::StepLimit
            ),
            ruling,
            boundary: None,
            waiver: None,
            owed,
            ruled,
            sort_hooks: &SortHookMap::standard_defaults(),
        };
        let class = classify_mutant_kill_with_context(&ctx);
        assert_eq!(classify_mutant_kill(&ctx), MutantKillClass::from(class));
        class
    }

    #[test]
    fn same_theory_runs_that_both_stop_early_are_inconclusive() {
        let ticket =
            parse_ground_answer(r#"unsupported(#token("\"T\"","String"))"#).expect("ticket");
        for stop in [StopReason::PollLimit, StopReason::StepLimit, StopReason::DeadlineExceeded] {
            for (left, right) in [
                (stop, stop),
                (stop, StopReason::Finished),
                (StopReason::Finished, stop),
            ] {
                for answer in [None, Some(&ticket)] {
                    assert_eq!(
                        same_theory_answers_agree(answer, left, answer, right),
                        Determination::Inconclusive
                    );
                }
            }
        }
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "comprehensive kill-class matrix covering stuck-leaf, value-diff, conditioned, residual, determinacy, owed, and ruled"
    )]
    fn kill_classification_covers_all_kill_classes_owed_and_ruled() {
        assert_eq!(KillClass::StuckLeaf.code(), "stuck-leaf");
        assert_eq!(KillClass::ValueDiff.code(), "value-diff");
        assert_eq!(KillClass::Conditioned.code(), "conditioned");
        assert_eq!(KillClass::Residual.code(), "residual");
        assert_eq!(KillClass::Determinacy.code(), "determinacy");
        assert_eq!(KillClass::PollLimit.code(), "poll-limit");
        assert!(KillClass::PollLimit.is_kill());
        assert_eq!(KillClass::Survived.code(), "survived");
        assert_eq!(KillClass::Inconclusive.code(), "inconclusive");

        let final_a = parse_ground_answer(
            r#"done(`SetItem`(`kore'App`(#token("Lbla","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#,
        )
        .expect("a");
        let final_b = parse_ground_answer(
            r#"done(`SetItem`(`kore'App`(#token("Lblb","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#,
        )
        .expect("b");
        let cond_eq = parse_ground_answer(
            r#"done(`SetItem`(`kore'And`(`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Patterns`(`kore'App`(#token("Lbla","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`kore'Patterns`(`kore'Equals`(`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'App`(#token("Lbla","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`kore'App`(#token("Lblb","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))),`.List{"kore'Patterns"}`(.KList))))))"#,
        )
        .expect("cond");
        let cond_res = parse_ground_answer(
            r#"done(`SetItem`(`kore'And`(`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Patterns`(`kore'App`(#token("Lbla","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`kore'Patterns`(`kore'Ceil`(`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'App`(#token("Lblf","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))),`.List{"kore'Patterns"}`(.KList))))))"#,
        )
        .expect("res");
        let ticket =
            parse_ground_answer(r#"unsupported(#token("\"EX-TICKET\"","String"))"#).expect("ticket");
        let nomodel_1 = parse_ground_answer(
            r#"nomodel(`SetItem`(#token("\"example:ruling-1\"","String")))"#,
        )
        .expect("nm1");
        let nomodel_2 = parse_ground_answer(
            r#"nomodel(`SetItem`(#token("\"example:ruling-2\"","String")))"#,
        )
        .expect("nm2");

        let owed = BTreeSet::from(["c-owed".to_owned()]);
        let ruled = BTreeMap::from([("c-ruled".to_owned(), RuledWhy::P3)]);

        // Stuck leaf
        assert_eq!(
            classify_finished_mutant(
                "c1",
                Some(&final_a),
                AnswerKind::Finals,
                true,
                None,
                false,
                StopReason::Finished,
                None,
                &owed,
                &ruled
            ),
            KillClass::StuckLeaf
        );
        // Value diff
        assert_eq!(
            classify_finished_mutant(
                "c1",
                Some(&final_a),
                AnswerKind::Finals,
                true,
                Some(&final_b),
                true,
                StopReason::Finished,
                None,
                &owed,
                &ruled
            ),
            KillClass::ValueDiff
        );
        // Value diff: owed regression to ticket
        assert_eq!(
            classify_finished_mutant(
                "c-owed",
                Some(&final_a),
                AnswerKind::Finals,
                true,
                Some(&ticket),
                true,
                StopReason::Finished,
                None,
                &owed,
                &ruled
            ),
            KillClass::ValueDiff
        );
        // Unowed regression to ticket survives
        assert_eq!(
            classify_finished_mutant(
                "c-unowed",
                Some(&final_a),
                AnswerKind::Finals,
                true,
                Some(&ticket),
                true,
                StopReason::Finished,
                None,
                &owed,
                &ruled
            ),
            KillClass::Survived
        );
        // Conditioned final diff
        assert_eq!(
            classify_finished_mutant(
                "c1",
                Some(&cond_eq),
                AnswerKind::Finals,
                true,
                Some(&final_b),
                true,
                StopReason::Finished,
                None,
                &owed,
                &ruled
            ),
            KillClass::Conditioned
        );
        // Residual final diff
        assert_eq!(
            classify_finished_mutant(
                "c1",
                Some(&cond_res),
                AnswerKind::Finals,
                true,
                Some(&final_b),
                true,
                StopReason::Finished,
                None,
                &owed,
                &ruled
            ),
            KillClass::Residual
        );
        // RULED.toml P3 program: different answer still admitted by ruling survives
        let p3_ruling = Ruling {
            ends: vec![
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern(
                            r#"nomodel(`SetItem`(#token("\"example:ruling-1\"","String")))"#,
                        )
                        .expect("p"),
                    )]),
                    requires: None,
                },
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern("done(_)").expect("p"),
                    )]),
                    requires: None,
                },
            ],
        };
        assert_eq!(
            classify_finished_mutant(
                "c-ruled",
                Some(&nomodel_1),
                AnswerKind::Nomodel,
                true,
                Some(&final_b),
                true,
                StopReason::Finished,
                Some(&p3_ruling),
                &owed,
                &ruled
            ),
            KillClass::Survived
        );

        // Determinacy same_theory: non-finals compare by kind only; finals compare whole!
        assert_eq!(
            same_theory_answers_agree(
                Some(&nomodel_1),
                StopReason::Finished,
                Some(&nomodel_2),
                StopReason::Finished
            ),
            Determination::Holds
        );
        assert_eq!(
            same_theory_answers_agree(
                Some(&final_a),
                StopReason::Finished,
                Some(&final_b),
                StopReason::Finished
            ),
            Determination::DoesNotHold
        );
        assert_eq!(
            same_theory_answers_agree(
                Some(&final_a),
                StopReason::Finished,
                Some(&ticket),
                StopReason::Finished
            ),
            Determination::Holds
        );
    }

    #[test]
    fn flow_config_parses_synthetic_flow_with_ledgers_waivers_and_same_theory() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::create_dir_all(root.join("cases/c1")).expect("mkdir c1");
        fs::create_dir_all(root.join("cases/c2")).expect("mkdir c2");

        fs::write(
            root.join("cases/c1/kore-k.toml"),
            r#"
[inputs]
DEF = "[] module M endmodule []"
PGM = "a{}()"
MODULE = "M"
READINGS = "readings{}()"

[expect]
ends = [{ cells = { answer = "done(`SetItem`(`kore'App`(#token(\"Lbla\",\"KoreId\"),`.List{\"kore'Sorts\"}`(.KList),`.List{\"kore'Patterns\"}`(.KList))))" } }]
"#,
        )
        .expect("write c1");
        fs::write(
            root.join("cases/c2/kore-k.toml"),
            r#"
[inputs]
DEF = "[] module M endmodule []"
PGM = "a{}()"
MODULE = "M"
READINGS = "readings{}()"

[expect]
ends = [{ cells = { answer = "refused(#token(\"\\\"example:ill-sorted-application\\\"\",\"String\"))" } }]
"#,
        )
        .expect("write c2");
        fs::write(root.join("OWED.toml"), "programs = [\"cases/c1/kore-k.toml\"]\n")
            .expect("write owed");
        fs::write(
            root.join("RULED.toml"),
            "programs = [{ program = \"cases/c2/kore-k.toml\", why = \"p3\" }]\n",
        )
        .expect("write ruled");
        fs::write(
            root.join("BOUNDARY.toml"),
            "[[program]]\nid = \"cases/c1\"\nverdict = \"inside\"\n[[program]]\nid = \"cases/c2\"\nverdict = \"outside\"\n",
        )
        .expect("write boundary");

        let flow_path = root.join("FLOW.toml");
        fs::write(
            &flow_path,
            r#"
[spec]
entry = "kore.k"
main_module = "DEMO-SPEC"
syntax_module = "DEMO-SPEC-SYNTAX"

[corpus]
root = "."

[budget]
baseline_max_polls = 2700000
work_factor = 4
max_depth = 100000

[[end]]
class = "finished"
function = "answerFinished"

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

[run]
determinacy = true
executed_cells_only = true
prune = false

[owed]
programs = "OWED.toml"

[ruled]
programs = "RULED.toml"

[[program]]
cases = "cases/*/kore-k.toml"

[[same_theory]]
program = "cases/c1/kore-k.toml"
same_theory_as = "cases/c2/kore-k.toml"
relation = "reorder"

[[waiver]]
check = "expectation"
program = "cases/c1/kore-k.toml"
reaches = { ends = [{ cells = { answer = "unsupported(#token(\"\\\"SPEC-X\\\"\",\"String\"))" } }] }
cites = "example:ruling-1"
ticket = "SPEC-X"
reason = "test waiver"
"#,
        )
        .expect("write flow");

        let cfg = FlowConfig::load(&flow_path).expect("load flow");
        assert_eq!(cfg.cases.len(), 2);
        assert_eq!(cfg.cases[0].id, "cases/c1/kore-k.toml");
        assert_eq!(cfg.cases[1].id, "cases/c2/kore-k.toml");
        assert_eq!(cfg.budget.work_factor, 4);
        assert_eq!(cfg.owed.len(), 1);
        assert_eq!(cfg.ruled.get("cases/c2/kore-k.toml"), Some(&RuledWhy::P3));
        assert_eq!(cfg.boundary_status("cases/c1/kore-k.toml"), Some(BoundaryStatus::Inside));
        assert_eq!(cfg.boundary_status("cases/c2/kore-k.toml"), Some(BoundaryStatus::Outside));
        assert_eq!(cfg.same_theory.len(), 1);
        assert!(cfg.expectation_waiver("cases/c1/kore-k.toml").is_some());
    }

    #[test]
    fn malformed_expect_cells_are_rejected_and_only_underscore_is_wildcard() {
        // `.Set` without backticks and `(.KList)` MUST be rejected, never treated as a variable!
        let err = parse_ruling_pattern("done(.Set)").expect_err("done(.Set) must fail");
        assert!(err.to_string().contains(".Set"), "unexpected error: {err}");

        // Lowercase bare words must never be parsed as pattern variables.
        let err_lower = parse_ruling_pattern("done(empty)").expect_err("lowercase bare word");
        assert!(
            err_lower.to_string().contains("empty"),
            "unexpected error: {err_lower}"
        );

        // `_` is the only wildcard; uppercase identifiers parse as `Var`; `.Set` in backticks with
        // `(.KList)` parses as empty `Set`.
        assert_eq!(
            parse_ruling_pattern("done(_)").expect("wildcard"),
            RulingPattern::Apply {
                label: "done".to_owned(),
                args: vec![RulingPattern::Wildcard],
            }
        );
        assert_eq!(
            parse_ruling_pattern("unsupported(T)").expect("var"),
            RulingPattern::Apply {
                label: "unsupported".to_owned(),
                args: vec![RulingPattern::Var("T".to_owned())],
            }
        );
        assert_eq!(
            parse_ruling_pattern("done(`.Set`(.KList))").expect("empty set"),
            RulingPattern::Apply {
                label: "done".to_owned(),
                args: vec![RulingPattern::Set(Vec::new())],
            }
        );

        // Spec-level validation rejects unbound uppercase variables and unknown labels.
        let known: FxHashSet<String> = ["done", "unsupported", ".Set", "SetItem", "_Set_"]
            .into_iter()
            .map(str::to_owned)
            .collect();

        let unbound_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern("done(X)").expect("parse"),
                )]),
                requires: None,
            }],
        };
        let err_unbound = validate_ruling_against_spec("p/unbound/kore-k.toml", &unbound_ruling, &known)
            .expect_err("unbound variable must fail");
        let unbound_msg = err_unbound.to_string();
        assert!(unbound_msg.contains("p/unbound/kore-k.toml"), "{unbound_msg}");
        assert!(unbound_msg.contains('X'), "{unbound_msg}");

        let unknown_label_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern("unknownAnswer(_)").expect("parse"),
                )]),
                requires: None,
            }],
        };
        let err_label =
            validate_ruling_against_spec("p/badlabel/kore-k.toml", &unknown_label_ruling, &known)
                .expect_err("unknown label must fail");
        let label_msg = err_label.to_string();
        assert!(label_msg.contains("p/badlabel/kore-k.toml"), "{label_msg}");
        assert!(label_msg.contains("unknownAnswer"), "{label_msg}");

        let bound_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern("unsupported(T)").expect("parse"),
                )]),
                requires: Some(
                    parse_ruling_predicate(
                        r#"`Set:in`(T,`SetItem`(#token("\"EX-TICKET\"","String")))"#,
                    )
                    .expect("pred"),
                ),
            }],
        };
        validate_ruling_against_spec("p/bound/kore-k.toml", &bound_ruling, &known)
            .expect("bound variable passes validation");

        // Manifest load error names the exact offending case document (`p/empty/kore-k.toml`).
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::create_dir_all(root.join("p/empty")).expect("mkdir");
        fs::write(
            root.join("p/empty/kore-k.toml"),
            "[inputs]\nDEF = \"[] module M endmodule []\"\nPGM = \"a{}()\"\nMODULE = \"M\"\nREADINGS = \"readings{}()\"\n[expect]\nends = [{ cells = { answer = \"done(.Set)\" } }]\n",
        )
        .expect("write bad case");
        let manifest = root.join("m.toml");
        fs::write(
            &manifest,
            "[spec]\nentry = \"kore.k\"\nmain_module = \"DEMO-SPEC\"\n[[program]]\ncases = \"p/*/kore-k.toml\"\n",
        )
        .expect("write manifest");
        let load_err = FlowConfig::load(&manifest).expect_err("must reject done(.Set)");
        assert!(
            load_err.to_string().contains("p/empty/kore-k.toml"),
            "load error must name offending program: {load_err}"
        );
    }

    #[test]
    fn same_theory_same_kind_opt_in_catches_value_vs_ticket_and_preserves_default() {
        let finals = parse_ground_answer(r"done(`SetItem`(a()))").expect("finals");
        let ticket = parse_ground_answer(r#"unsupported(#token("\"EX-TICKET\"","String"))"#)
            .expect("ticket");
        let other_ticket =
            parse_ground_answer(r#"unsupported(#token("\"EX-OTHER\"","String"))"#).expect("ticket2");

        // Default (`same_kind = false`): ticket vs finals is exempted.
        assert_eq!(
            same_theory_answers_agree(
                Some(&finals),
                StopReason::Finished,
                Some(&ticket),
                StopReason::Finished,
            ),
            Determination::Holds
        );
        // Opt-in (`same_kind = true`): ticket vs finals is a disagreement!
        assert_eq!(
            same_theory_answers_agree_with_mode(
                Some(&finals),
                StopReason::Finished,
                Some(&ticket),
                StopReason::Finished,
                true,
            ),
            Determination::DoesNotHold
        );
        assert_eq!(
            same_theory_answers_agree_with_mode(
                Some(&ticket),
                StopReason::Finished,
                Some(&finals),
                StopReason::Finished,
                true,
            ),
            Determination::DoesNotHold
        );
        // Two tickets still agree by kind under `same_kind = true`.
        assert_eq!(
            same_theory_answers_agree_with_mode(
                Some(&ticket),
                StopReason::Finished,
                Some(&other_ticket),
                StopReason::Finished,
                true,
            ),
            Determination::Holds
        );

        // Verify TOML parsing of `same_kind = true` and default `false`.
        let dir = tempfile::tempdir().expect("tempdir");
        let manifest = r#"
[spec]
entry = "spec.k"
main_module = "MAIN"
syntax_module = "MAIN-SYNTAX"

[[same_theory]]
left = "a"
right = "b"
relation = "reorder"

[[same_theory]]
program = "c"
same_theory_as = "d"
relation = "reorder"
same_kind = true
"#;
        let flow = FlowConfig::from_toml_str(manifest, dir.path()).expect("parse flow");
        assert_eq!(flow.same_theory.len(), 2);
        assert!(!flow.same_theory[0].same_kind);
        assert!(flow.same_theory[1].same_kind);
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "covers all inconclusive-baseline mutant outcomes (argued end match, ticket, wrong value, wrong residual, stuck, poll limit, waived, no ruling)"
    )]
    fn inconclusive_baseline_never_kills_by_diff_and_judges_by_argued_end_only() {
        let argued_residual = parse_ground_answer(
            r#"done(`SetItem`(`kore'And`(`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Patterns`(`kore'App`(#token("Lblfound","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`kore'Patterns`(`kore'Ceil`(`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'App`(#token("Lblcheck","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))),`.List{"kore'Patterns"}`(.KList))))))"#,
        )
        .expect("argued residual");
        let wrong_final = parse_ground_answer(
            r#"done(`SetItem`(`kore'App`(#token("Lblother","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#,
        )
        .expect("wrong final");
        let wrong_residual = parse_ground_answer(
            r#"done(`SetItem`(`kore'And`(`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Patterns`(`kore'App`(#token("Lblother","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`kore'Patterns`(`kore'Ceil`(`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'App`(#token("Lblcheck","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))),`.List{"kore'Patterns"}`(.KList))))))"#,
        )
        .expect("wrong residual");
        let unfinished_dotk = parse_ground_answer("dotk()").expect("dotk");
        let ticket = parse_ground_answer(r#"unsupported(#token("\"SPEC-UNSTATED\"","String"))"#)
            .expect("ticket");

        let outside_ruling = Ruling {
            ends: vec![
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern(
                            r#"done(`SetItem`(`kore'And`(`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Patterns`(`kore'App`(#token("Lblfound","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`kore'Patterns`(`kore'Ceil`(`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Sort'App`(#token("SortP","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'App`(#token("Lblcheck","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))),`.List{"kore'Patterns"}`(.KList))))))"#,
                        )
                        .expect("argued pat"),
                    )]),
                    requires: None,
                },
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern("unsupported(_)").expect("unsupported pat"),
                    )]),
                    requires: None,
                },
            ],
        };
        let strict_inside_ruling = Ruling {
            ends: vec![outside_ruling.ends[0].clone()],
        };
        let owed = BTreeSet::new();
        let ruled = BTreeMap::new();
        let hooks = SortHookMap::empty();

        let make_ctx = |mutant_answer, mutant_k_empty, mutant_stop, ruling, boundary, waiver| {
            MutantKillContext {
                case_id: "controls/case-poll-limit/kore-k.toml",
                baseline_answer: Some(&unfinished_dotk),
                baseline_kind: AnswerKind::Stuck,
                baseline_stop: StopReason::PollLimit,
                baseline_determination: Determination::Inconclusive,
                baseline_holds_unwaived: false,
                mutant_answer,
                mutant_k_empty,
                mutant_stop,
                mutant_hit_ruled_bound: matches!(
                    mutant_stop,
                    StopReason::PollLimit | StopReason::StepLimit
                ),
                ruling,
                boundary,
                waiver,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }
        };

        // Mutant finishes within its 4x budget with the exact argued conditioned/residual end:
        // must be Inconclusive, NEVER killed as Residual!
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                Some(&argued_residual),
                true,
                StopReason::Finished,
                Some(&outside_ruling),
                Some(BoundaryStatus::Outside),
                None,
            )),
            KillClass::Inconclusive
        );

        // Outside-boundary inconclusive baseline: mutant answering a ticket is not refuted -> Inconclusive.
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                Some(&ticket),
                true,
                StopReason::Finished,
                Some(&outside_ruling),
                Some(BoundaryStatus::Outside),
                None,
            )),
            KillClass::Inconclusive
        );

        // Mutant finishes with a wrong value refuted by the argued end -> killed (ValueDiff).
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                Some(&wrong_final),
                true,
                StopReason::Finished,
                Some(&outside_ruling),
                Some(BoundaryStatus::Outside),
                None,
            )),
            KillClass::ValueDiff
        );

        // Mutant finishes with a wrong residual refuted by the argued end -> killed (Residual).
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                Some(&wrong_residual),
                true,
                StopReason::Finished,
                Some(&outside_ruling),
                Some(BoundaryStatus::Outside),
                None,
            )),
            KillClass::Residual
        );

        // Mutant finishes stuck (no <answer>) when case has an argued end -> killed (StuckLeaf).
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                None,
                false,
                StopReason::Finished,
                Some(&outside_ruling),
                Some(BoundaryStatus::Outside),
                None,
            )),
            KillClass::StuckLeaf
        );

        // Mutant also hits PollLimit -> Inconclusive.
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                Some(&wrong_final),
                false,
                StopReason::PollLimit,
                Some(&outside_ruling),
                Some(BoundaryStatus::Outside),
                None,
            )),
            KillClass::Inconclusive
        );

        // Inside-boundary inconclusive baseline with expectation waiver admitting the ticket -> Inconclusive.
        let waiver = Waiver {
            kind: WaiverKind::Expectation,
            program: Some("controls/case-poll-limit/kore-k.toml".to_owned()),
            mutation: None,
            reaches: Some(Ruling {
                ends: vec![RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern("unsupported(_)").expect("u"),
                    )]),
                    requires: None,
                }],
            }),
            cites: None,
            ticket: Some("SPEC-UNSTATED".to_owned()),
            reason: "waived".to_owned(),
            while_waived: None,
        };
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                Some(&ticket),
                true,
                StopReason::Finished,
                Some(&strict_inside_ruling),
                Some(BoundaryStatus::Inside),
                Some(&waiver),
            )),
            KillClass::Inconclusive
        );

        // No argued end at all -> never killed from inconclusive baseline diff.
        assert_eq!(
            classify_mutant_kill_with_context(&make_ctx(
                Some(&wrong_final),
                true,
                StopReason::Finished,
                None,
                None,
                None,
            )),
            KillClass::Inconclusive
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end live mutation campaign test for inconclusive-baseline summary, witness flags, scheduling, and JSON roundtrip"
    )]
    fn inconclusive_baseline_campaign_summary_and_schedule_ordering() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::write(
            root.join("spec.k"),
            r#"
module SPEC-SYNTAX
  syntax KoreDefinition ::= "def" [symbol(def)]
  syntax KorePattern ::= "start" [symbol(start)]
                       | "good" [symbol(good)]
                       | "bad" [symbol(bad)]
  syntax KoreId ::= "M" [symbol(M)]
  syntax Answer ::= done(KorePattern) [symbol(done)]
endmodule

module SPEC
  imports SPEC-SYNTAX
  configuration <T> <k> $PGM:KorePattern </k> <answer> .K </answer> </T>
  rule [step-good]: <k> start => .K </k> <answer> _ => done(good) </answer>
endmodule
"#,
        )
        .expect("write spec.k");

        let flow_toml = r#"
[spec]
entry = "spec.k"
main_module = "SPEC"
syntax_module = "SPEC-SYNTAX"

[budget]
baseline_max_polls = 10000
work_factor = 4

[[program]]
id = "case-finished"
text = "start"
expect = { ends = [{ cells = { answer = "done(good())" } }] }

[[program]]
id = "case-inconclusive-base"
text = "start"
expect = { ends = [{ cells = { answer = "done(good())" } }] }
"#;
        let flow = FlowConfig::from_toml_str(flow_toml, root).expect("parse flow");
        let compiled = CompiledFlowSpec::compile(&flow, &NULL_TELEMETRY).expect("compile");

        // Verify live baseline execution produces `done(good())` and holds.
        let live_check = run_flow_gate(
            &flow,
            &compiled,
            None,
            &FlowGateOptions {
                max_workers: Some(1),
                filter_cases: BTreeSet::from(["case-finished".to_owned()]),
                ..FlowGateOptions::default()
            },
        )
        .expect("run live baseline");
        assert_eq!(live_check.holds, 1, "case-finished must hold on live spec");

        // Build a baseline where `case-finished` held cleanly and `case-inconclusive-base`
        // stopped at PollLimit with an unfinished `<answer>`.
        let good_ans = parse_ground_answer("done(good())").expect("good");
        let dotk_ans = parse_ground_answer("dotk()").expect("dotk");
        let baseline = FlowGateReport {
            spec_digest: compiled.definition_digest,
            workers_used: 1,
            total: 2,
            holds: 1,
            waived: 0,
            does_not_hold: 0,
            inconclusive: 1,
            cache_hits: 0,
            cache_misses: 2,
            cache_bypass: None,
            cases: vec![
                CaseGateOutcome {
                    id: "case-finished".to_owned(),
                    subject: Subject::Specification,
                    determination: Determination::Holds,
                    waived: false,
                    waiver_lapsed: false,
                    answer_kind: AnswerKind::Finals,
                    answer: Some(good_ans),
                    answer_kore: None,
                    answer_expect: None,
                    k_cell_empty: true,
                    steps: 1,
                    polls: 100,
                    stop_reason: StopReason::Finished,
                    stop_detail: None,
                    hit_rules: Vec::new(),
                    consulted_buckets: Vec::new(),
                    poll_profile: None,
                    difference: None,
                    cached: false,
                },
                CaseGateOutcome {
                    id: "case-inconclusive-base".to_owned(),
                    subject: Subject::Specification,
                    determination: Determination::Inconclusive,
                    waived: false,
                    waiver_lapsed: false,
                    answer_kind: AnswerKind::Halted,
                    answer: Some(dotk_ans),
                    answer_kore: None,
                    answer_expect: None,
                    k_cell_empty: false,
                    steps: 5,
                    polls: 50,
                    stop_reason: StopReason::PollLimit,
                    stop_detail: None,
                    hit_rules: Vec::new(),
                    consulted_buckets: Vec::new(),
                    poll_profile: None,
                    difference: None,
                    cached: false,
                },
            ],
            same_theory_findings: Vec::new(),
        };

        // Schedule ordering puts finished baseline ahead of inconclusive baseline even when
        // the inconclusive baseline has fewer polls.
        let baseline_by_id: FxHashMap<&str, &CaseGateOutcome> =
            baseline.cases.iter().map(|c| (c.id.as_str(), c)).collect();
        let mut cheapest: Vec<&str> = baseline.cases.iter().map(|c| c.id.as_str()).collect();
        cheapest.sort_by_key(|id| {
            baseline_by_id
                .get(id)
                .map_or((true, u64::MAX), |c| (is_baseline_inconclusive(c), c.polls))
        });
        assert_eq!(cheapest, vec!["case-finished", "case-inconclusive-base"]);

        // Two mutants:
        // 1. `equiv-noop`: finishes with `done(good())` (matches argued end) -> NOT killed by
        //    `case-inconclusive-base`!
        // 2. `wrong-answer`: finishes with `done(bad())` (refuted by argued end) -> killed on both
        //    `case-finished` and `case-inconclusive-base` (with `judged_by_argued_end_only = true`).
        let catalog = MutationCatalog::from_toml_str(
            r#"
[[mutation]]
id = "equiv-noop"
misunderstanding = "no-op comment change"
  [[mutation.edit]]
  file = "spec.k"
  find = "rule [step-good]: <k> start => .K </k> <answer> _ => done(good) </answer>"
  replace = "rule [step-good]: <k> start => .K </k> <answer> _ => done(good) </answer> // noop"

[[mutation]]
id = "wrong-answer"
misunderstanding = "produces bad instead of good"
  [[mutation.edit]]
  file = "spec.k"
  find = "done(good)"
  replace = "done(bad)"
"#,
        )
        .expect("parse catalog");

        let report = run_flow_mutations(
            &flow,
            &compiled,
            &baseline,
            &catalog,
            &MutationGateOptions {
                max_workers: Some(1),
                full: true,
                poll_floor: Some(500),
                ..MutationGateOptions::default()
            },
        )
        .expect("run mutations");

        // Campaign summary reports inconclusive baselines separately.
        assert_eq!(
            report.inconclusive_baselines.cases,
            vec!["case-inconclusive-base".to_owned()]
        );
        assert_eq!(report.inconclusive_baselines.evaluated, 2);
        assert_eq!(report.inconclusive_baselines.killed_by_argued_end, 1);
        assert_eq!(report.inconclusive_baselines.inconclusive, 1);

        // `equiv-noop` must NOT be killed by `case-inconclusive-base`.
        let noop = report
            .mutants
            .iter()
            .find(|m| m.id == "equiv-noop")
            .expect("equiv-noop");
        assert_eq!(noop.kill_class, KillClass::Inconclusive);
        assert_eq!(noop.determination, Determination::Inconclusive);
        assert!(noop.witnesses.is_empty());
        assert_eq!(
            noop.inconclusive_baseline_cases,
            vec!["case-inconclusive-base".to_owned()]
        );

        // `wrong-answer` is killed by both cases, and the inconclusive-baseline witness is flagged.
        let wrong = report
            .mutants
            .iter()
            .find(|m| m.id == "wrong-answer")
            .expect("wrong-answer");
        assert_eq!(wrong.determination, Determination::Holds);
        let inc_witness = wrong
            .witnesses
            .iter()
            .find(|w| w.case_id == "case-inconclusive-base")
            .expect("inconclusive-baseline witness");
        assert!(inc_witness.judged_by_argued_end_only);
        assert_eq!(inc_witness.kill_class, KillClass::ValueDiff);
        let fin_witness = wrong
            .witnesses
            .iter()
            .find(|w| w.case_id == "case-finished")
            .expect("finished-baseline witness");
        assert!(!fin_witness.judged_by_argued_end_only);

        // JSON serialization includes `inconclusive_baselines` when non-empty and omits when empty.
        let json = serde_json::to_string(&report).expect("serialize report");
        assert!(json.contains("\"inconclusive_baselines\""));
        let roundtrip: MutationGateReport =
            serde_json::from_str(&json).expect("deserialize report");
        assert_eq!(roundtrip, report);

        let empty_report = MutationGateReport {
            total: 0,
            killed: 0,
            equivalent_survived: 0,
            waived: 0,
            does_not_hold: 0,
            inconclusive: 0,
            by_kill_class: BTreeMap::new(),
            inconclusive_baselines: InconclusiveBaselineSummary::default(),
            cases_missing_baseline: Vec::new(),
            mutants: Vec::new(),
        };
        let empty_json = serde_json::to_string(&empty_report).expect("serialize empty");
        assert!(!empty_json.contains("inconclusive_baselines"));
        assert!(!empty_json.contains("cases_missing_baseline"));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies hooked-sort value canonicalization across Float, Int, MInt, Bool, String, Bytes, unhooked sorts, baseline judging, and mutation grading"
    )]
    fn hooked_sort_domain_values_compared_by_canonical_value() {
        let kore_def = r#"
[]
module UNIMPORTED
  hooked-sort SortCustom{} [hook{}("FLOAT.Float")]
endmodule []

module C1005-STYLE
  sort SortS{} []
  sort SortCustom{} []
  sort SortFloat{} []
  hooked-sort SortF{} [hook{}("FLOAT.Float")]
  hooked-sort SortN{} [hook{}("INT.Int")]
  hooked-sort SortM{W} [hook{}("MINT.MInt")]
  hooked-sort SortB{} [hook{}("BOOL.Bool")]
  hooked-sort SortStr{} [hook{}("STRING.String")]
  hooked-sort SortBy{} [hook{}("BYTES.Bytes")]
endmodule []
"#;
        let hooks = SortHookMap::from_kore_source(kore_def, Some("C1005-STYLE"));
        assert_eq!(hooks.get("SortF"), Some("FLOAT.Float"));
        assert_eq!(hooks.get("SortN"), Some("INT.Int"));
        assert_eq!(hooks.get("SortM"), Some("MINT.MInt"));
        assert_eq!(hooks.get("SortB"), Some("BOOL.Bool"));
        assert_eq!(hooks.get("SortStr"), Some("STRING.String"));
        assert_eq!(hooks.get("SortBy"), Some("BYTES.Bytes"));
        // Unhooked sorts (including an unhooked sort literally named `SortFloat`, and a sort
        // hooked only in an unimported module) must NOT be treated as hooked.
        assert_eq!(hooks.get("SortCustom"), None);
        assert_eq!(hooks.get("SortFloat"), None);

        let dv_answer = |sort_name: &str, lit: &str| -> AnswerTerm {
            let pat = format!(r#"\dv{{{sort_name}{{}}}}("{lit}")"#);
            let parsed = parse_pattern(&pat).expect("parse dv kore pattern");
            let kast = pattern_to_kast(&parsed).expect("pattern_to_kast");
            let rp = kast_term_to_ruling_pattern(&kast);
            AnswerTerm::Apply {
                label: "done".to_owned(),
                args: vec![AnswerTerm::set(vec![rp.to_ground_answer().expect("ground")])],
            }
        };

        // 1. Float NaN normalization: "NaN" holds against "NaNp53x11" in baseline judging!
        let expected_nan = parse_ruling_pattern(
            r#"done(`SetItem`(`kore'App`(#token("Lblc","KoreId"),`.List{"kore'Sorts"}`(.KList),`kore'Patterns`(`kore'App`(#token("Lblf2i","KoreId"),`.List{"kore'Sorts"}`(.KList),`kore'Patterns`(`kore'Dv`(`kore'Sort'App`(#token("SortF","KoreId"),`.List{"kore'Sorts"}`(.KList)),#token("\"NaN\"","KoreString")),`.List{"kore'Patterns"}`(.KList))),`.List{"kore'Patterns"}`(.KList)))))"#,
        )
        .expect("parse float NaN expectation");
        let actual_canonical = parse_ground_answer(
            r#"done(`SetItem`(`kore'App`(#token("Lblc","KoreId"),`.List{"kore'Sorts"}`(.KList),`kore'Patterns`(`kore'App`(#token("Lblf2i","KoreId"),`.List{"kore'Sorts"}`(.KList),`kore'Patterns`(`kore'Dv`(`kore'Sort'App`(#token("SortF","KoreId"),`.List{"kore'Sorts"}`(.KList)),#token("\"NaNp53x11\"","KoreString")),`.List{"kore'Patterns"}`(.KList))),`.List{"kore'Patterns"}`(.KList)))))"#,
        )
        .expect("parse float NaNp53x11 actual");
        let nan_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([("answer".to_owned(), expected_nan)]),
                requires: None,
            }],
        };
        let nan_judgment = judge_answer_against_ruling_with_hooks(
            Some(&actual_canonical),
            true,
            StopReason::Finished,
            Some(&nan_ruling),
            Some(BoundaryStatus::Inside),
            None,
            &hooks,
        );
        assert_eq!(nan_judgment.determination, Determination::Holds);

        // 2. Float equalities and inequalities.
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "NaN"),
            &dv_answer("SortF", "NaNp53x11"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "NaNd"),
            &dv_answer("SortF", "NaNP53X11"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "+Infinity"),
            &dv_answer("SortF", "Infinityp53x11"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "1e400p53x11"),
            &dv_answer("SortF", "Infinityp53x11"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "1.5e3"),
            &dv_answer("SortF", "1500.0p53x11"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "0.5f"),
            &dv_answer("SortF", "0.5p24x8"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "-0.0"),
            &dv_answer("SortF", "-0.00p53x11"),
            &hooks
        )
        .is_none());

        // Genuinely different float values and formats still differ.
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "+0.0"),
            &dv_answer("SortF", "-0.0"),
            &hooks
        )
        .is_some());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "1.0p53x11"),
            &dv_answer("SortF", "2.0p53x11"),
            &hooks
        )
        .is_some());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "NaNp53x11"),
            &dv_answer("SortF", "NaNp24x8"),
            &hooks
        )
        .is_some());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortF", "0.5f"),
            &dv_answer("SortF", "0.5d"),
            &hooks
        )
        .is_some());

        // 3. Int spellings (including multi-element set re-sorting after canonicalization).
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortN", "+007"),
            &dv_answer("SortN", "7"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortN", "-0"),
            &dv_answer("SortN", "+000"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortN", "7"),
            &dv_answer("SortN", "8"),
            &hooks
        )
        .is_some());
        let set_unnorm = parse_ground_answer(
            r#"done(`_Set_`(`SetItem`(`kore'Dv`(`kore'Sort'App`(#token("SortN","KoreId"),`.List{"kore'Sorts"}`(.KList)),#token("\"+2\"","KoreString"))),`SetItem`(`kore'Dv`(`kore'Sort'App`(#token("SortN","KoreId"),`.List{"kore'Sorts"}`(.KList)),#token("\"1\"","KoreString")))))"#,
        )
        .expect("set unnorm");
        let set_canon = parse_ground_answer(
            r#"done(`_Set_`(`SetItem`(`kore'Dv`(`kore'Sort'App`(#token("SortN","KoreId"),`.List{"kore'Sorts"}`(.KList)),#token("\"1\"","KoreString"))),`SetItem`(`kore'Dv`(`kore'Sort'App`(#token("SortN","KoreId"),`.List{"kore'Sorts"}`(.KList)),#token("\"2\"","KoreString")))))"#,
        )
        .expect("set canon");
        assert!(compare_answer_terms_with_hooks(&set_unnorm, &set_canon, &hooks).is_none());

        // 4. Parametric MInt spellings and width separation.
        let mint_dv = |lit: &str| -> AnswerTerm {
            let pat = format!(r#"\dv{{SortM{{Sort8{{}}}}}}("{lit}")"#);
            let parsed = parse_pattern(&pat).expect("parse mint");
            let kast = pattern_to_kast(&parsed).expect("kast");
            let rp = kast_term_to_ruling_pattern(&kast);
            AnswerTerm::Apply {
                label: "done".to_owned(),
                args: vec![AnswerTerm::set(vec![rp.to_ground_answer().expect("ground")])],
            }
        };
        assert!(compare_answer_terms_with_hooks(&mint_dv("-1p8"), &mint_dv("255p8"), &hooks)
            .is_none());
        assert!(compare_answer_terms_with_hooks(&mint_dv("+007P8"), &mint_dv("7p8"), &hooks)
            .is_none());
        assert!(compare_answer_terms_with_hooks(&mint_dv("0p8"), &mint_dv("0p16"), &hooks)
            .is_some());

        // 5. Bool, String, and Bytes escape normalization.
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortB", r"\x74rue"),
            &dv_answer("SortB", "true"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortStr", r"\x41\x0a"),
            &dv_answer("SortStr", r"A\n"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortBy", r"\x41\u00ff"),
            &dv_answer("SortBy", r"A\xff"),
            &hooks
        )
        .is_none());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortBy", r"\u0100"),
            &dv_answer("SortBy", r"\xc4\x80"),
            &hooks
        )
        .is_some());

        // 6. Unhooked custom sorts (and unhooked SortFloat) are NOT normalized!
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortCustom", "NaN"),
            &dv_answer("SortCustom", "NaNp53x11"),
            &hooks
        )
        .is_some());
        assert!(compare_answer_terms_with_hooks(
            &dv_answer("SortFloat", "NaN"),
            &dv_answer("SortFloat", "NaNp53x11"),
            &hooks
        )
        .is_some());

        // 7. Mutation grading and same_theory agreement use hooked-sort canonicalization.
        let owed = BTreeSet::new();
        let ruled = BTreeMap::new();
        let base_nan = dv_answer("SortF", "NaNp53x11");
        let mut_nan = dv_answer("SortF", "NaN");
        let mut_one = dv_answer("SortF", "1.0p53x11");
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "case-float-nan",
                baseline_answer: Some(&base_nan),
                baseline_kind: AnswerKind::Finals,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&mut_nan),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: None,
                boundary: Some(BoundaryStatus::Inside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Survived
        );
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "case-float-nan",
                baseline_answer: Some(&base_nan),
                baseline_kind: AnswerKind::Finals,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&mut_one),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: None,
                boundary: Some(BoundaryStatus::Inside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::ValueDiff
        );
        assert_eq!(
            same_theory_answers_agree_with_hooks(
                Some(&base_nan),
                StopReason::Finished,
                &hooks,
                Some(&mut_nan),
                StopReason::Finished,
                &hooks,
                false,
            ),
            Determination::Holds
        );
        assert_eq!(
            same_theory_answers_agree_with_hooks(
                Some(&dv_answer("SortF", "+0.0")),
                StopReason::Finished,
                &hooks,
                Some(&dv_answer("SortF", "-0.0")),
                StopReason::Finished,
                &hooks,
                false,
            ),
            Determination::DoesNotHold
        );
    }

    #[test]
    fn owed_non_finals_ticket_regression_kills_and_derived_owes_all_argued_end_kinds() {
        let unwritable = parse_ground_answer(
            r#"unwritable(#token("\"SortList\"","String"),#token("\"spec:r356\"","String"))"#,
        )
        .expect("unwritable");
        let ticket = parse_ground_answer(r#"unsupported(#token("\"SPEC-LIST\"","String"))"#)
            .expect("ticket");
        let owed = BTreeSet::from(["controls/case-owed-unwritable/kore-k.toml".to_owned()]);
        let ruled = BTreeMap::new();

        // Any unwaived non-ticket baseline on an owed program kills a regression to a ticket.
        assert_eq!(
            classify_finished_mutant(
                "controls/case-owed-unwritable/kore-k.toml",
                Some(&unwritable),
                AnswerKind::Unwritable,
                true,
                Some(&ticket),
                true,
                StopReason::Finished,
                None,
                &owed,
                &ruled,
            ),
            KillClass::ValueDiff
        );
    }

    #[test]
    fn empty_replace_deleting_indented_rule_does_not_noop_incremental_patch_and_kills() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();

        let spec_src = r#"module TEST-SYNTAX
  syntax KoreDefinition ::= "def" [symbol(def)]
  syntax KorePattern ::= "zero" [symbol(zero)] | "one" [symbol(one)] | "bad" [symbol(bad)]
  syntax KoreId ::= "M" [symbol(modM)]
  syntax Answer ::= done(KorePattern) [symbol(done)]
endmodule

module TEST
  imports TEST-SYNTAX
  imports BOOL

  configuration
    <k> $PGM:KorePattern </k>
    <answer> .K </answer>

  rule [r1-zero]:
    <k> zero => .K </k>
    <answer> _ => done(zero) </answer>

  rule [r2-one]:
    <k> one => .K </k>
    <answer> _ => done(one) </answer>
    requires true

  rule [r3-bad]:
    <k> bad => .K </k>
    <answer> _ => done(bad) </answer>
endmodule
"#;
        fs::write(root.join("spec.k"), spec_src).expect("write spec");
        fs::create_dir_all(root.join("cases/c-one")).expect("mkdir case");
        fs::write(
            root.join("cases/c-one/kore-k.toml"),
            r#"
[inputs]
PGM = "one"

[expect]
ends = [{ cells = { answer = "done(one())" } }]
"#,
        )
        .expect("write case");
        fs::write(
            root.join("FLOW.toml"),
            r#"
[spec]
entry = "spec.k"
main_module = "TEST"
syntax_module = "TEST-SYNTAX"

[[program]]
cases = "cases/*/kore-k.toml"
"#,
        )
        .expect("write FLOW.toml");

        let flow = FlowConfig::load(&root.join("FLOW.toml")).expect("load flow");
        let compiled = CompiledFlowSpec::compile(&flow, &NULL_TELEMETRY).expect("compile flow");
        let baseline = run_flow_gate(
            &flow,
            &compiled,
            None,
            &FlowGateOptions {
                max_workers: Some(1),
                ..FlowGateOptions::default()
            },
        )
        .expect("baseline");
        assert_eq!(baseline.holds, 1);

        // 1. Deleting an entire indented rule with empty `replace = ''''''` (no trailing newline)
        //    must NEVER produce a silent no-op incremental RulePatch on the preceding rule [r1-zero].
        let delete_rule_find = "  rule [r2-one]:\n    <k> one => .K </k>\n    <answer> _ => done(one) </answer>\n    requires true";
        let patched_whole_rule = spec_src.replacen(delete_rule_find, "", 1);
        assert!(
            try_extract_rule_patch(
                compiled.frontend(),
                &*compiled.workspace,
                spec_src,
                &patched_whole_rule,
            )
            .is_none(),
            "deleting an entire indented rule must fall back to full compilation, not emit a no-op patch on [r1-zero]"
        );

        // 2. Deleting a clause inside a single rule with empty `replace = ''''''` still extracts
        //    a real incremental RulePatch on [r2-one].
        let patched_clause = spec_src.replacen("\n    requires true", "", 1);
        let clause_rp = try_extract_rule_patch(
            compiled.frontend(),
            &*compiled.workspace,
            spec_src,
            &patched_clause,
        )
        .expect("deleting an inner clause should produce an incremental RulePatch");
        assert!(
            !clause_rp.replacement_source.contains("requires true"),
            "incremental RulePatch must reflect deleted clause"
        );

        // 3. End-to-end mutation run: deleting [r2-one] via `replace = ''''''` MUST be killed!
        let catalog = MutationCatalog::from_toml_str(&format!(
            r#"
[[mutation]]
id = "delete-indented-rule-empty-replace"
misunderstanding = "dropping indented rule r2-one via empty replace"
  [[mutation.edit]]
  file = "spec.k"
  find = '''{delete_rule_find}'''
  replace = ''''''
"#
        ))
        .expect("parse mutation catalog");

        let report = run_flow_mutations(
            &flow,
            &compiled,
            &baseline,
            &catalog,
            &MutationGateOptions {
                max_workers: Some(1),
                ..MutationGateOptions::default()
            },
        )
        .expect("run mutations");
        assert_eq!(report.mutants.len(), 1);
        let outcome = &report.mutants[0];
        assert!(
            !outcome.patched_incrementally,
            "deleting an entire rule must fall back to full compile"
        );
        assert!(
            outcome.kill_class.is_kill(),
            "empty replace deleting an active indented rule must be killed, got {:?}",
            outcome.kill_class
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "covers ruled ticket-value same-ticket, other-ticket, refuted, argued, and equivalent-mutant matrix"
    )]
    fn ruled_ticket_value_never_kills_same_ticket_and_kills_refuted_values() {
        let argued_final = parse_ground_answer(
            r#"done(`SetItem`(`kore'App`(#token("Lblgo","KoreId"),`.List{"kore'Sorts"}`(.KList),`kore'Patterns`(`kore'App`(#token("Lblm","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`.List{"kore'Patterns"}`(.KList)))))"#,
        )
        .expect("argued final");
        let wrong_final = parse_ground_answer("done(`.Set`(.KList))").expect("wrong final");
        let ticket_a = parse_ground_answer(r#"unsupported(#token("\"SPEC-UNSTATED\"","String"))"#)
            .expect("ticket_a");
        let ticket_b = parse_ground_answer(r#"unsupported(#token("\"SPEC-OTHER\"","String"))"#)
            .expect("ticket_b");
        let nomodel_a = parse_ground_answer(
            r#"nomodel(`SetItem`(#token("\"example:ruling-1\"","String")))"#,
        )
        .expect("nomodel_a");
        let refused_a =
            parse_ground_answer(r#"refused(#token("\"spec:r481\"","String"))"#).expect("refused_a");

        // Ruling lists only the argued value end (no explicit `unsupported(_)`), as on Outside
        // controls where BOUNDARY admits `unsupported(_)`.
        let value_only_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern(
                        r#"done(`SetItem`(`kore'App`(#token("Lblgo","KoreId"),`.List{"kore'Sorts"}`(.KList),`kore'Patterns`(`kore'App`(#token("Lblm","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`.List{"kore'Patterns"}`(.KList)))))"#,
                    )
                    .expect("pat"),
                )]),
                requires: None,
            }],
        };

        let owed = BTreeSet::from(["controls/c-owed/kore-k.toml".to_owned()]);
        let ruled = BTreeMap::from([
            (
                "controls/case-ruled-ticket/kore-k.toml".to_owned(),
                RuledWhy::TicketValue,
            ),
            ("controls/c-p3/kore-k.toml".to_owned(), RuledWhy::P3),
        ]);
        let hooks = SortHookMap::standard_defaults();

        // 1. Ruled (ticket-value) control: baseline = ticket_a, mutant = ticket_a (same ticket) -> Survived!
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-ruled-ticket/kore-k.toml",
                baseline_answer: Some(&ticket_a),
                baseline_kind: AnswerKind::Ticket,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&ticket_a),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&value_only_ruling),
                boundary: Some(BoundaryStatus::Outside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Survived
        );

        // Also via `classify_finished_mutant`, where boundary = None.
        assert_eq!(
            classify_finished_mutant(
                "controls/case-ruled-ticket/kore-k.toml",
                Some(&ticket_a),
                AnswerKind::Ticket,
                true,
                Some(&ticket_a),
                true,
                StopReason::Finished,
                Some(&value_only_ruling),
                &owed,
                &ruled,
            ),
            KillClass::Survived
        );

        // 2. Ruled (ticket-value) control: baseline = ticket_a, mutant = ticket_b -> Survived!
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-ruled-ticket/kore-k.toml",
                baseline_answer: Some(&ticket_a),
                baseline_kind: AnswerKind::Ticket,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&ticket_b),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&value_only_ruling),
                boundary: Some(BoundaryStatus::Outside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Survived
        );

        // 3. Ruled (ticket-value) control: baseline = ticket_a, mutant = wrong Finals refuted by argued end -> Killed!
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-ruled-ticket/kore-k.toml",
                baseline_answer: Some(&ticket_a),
                baseline_kind: AnswerKind::Ticket,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&wrong_final),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&value_only_ruling),
                boundary: Some(BoundaryStatus::Outside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::ValueDiff
        );

        // 4. Ruled (ticket-value) control: baseline = ticket_a, mutant = Finals matching argued end -> Survived!
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-ruled-ticket/kore-k.toml",
                baseline_answer: Some(&ticket_a),
                baseline_kind: AnswerKind::Ticket,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&argued_final),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&value_only_ruling),
                boundary: Some(BoundaryStatus::Outside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Survived
        );

        // 5. Equivalent mutant (baseline == mutant) is NEVER a kill for any answer kind across
        //    ruled (TicketValue, P3), owed, and normal controls.
        for case_id in [
            "controls/case-ruled-ticket/kore-k.toml",
            "controls/c-p3/kore-k.toml",
            "controls/c-owed/kore-k.toml",
            "controls/c-normal/kore-k.toml",
        ] {
            for ans in [&argued_final, &ticket_a, &nomodel_a, &refused_a] {
                assert_eq!(
                    classify_mutant_kill_with_context(&MutantKillContext {
                        case_id,
                        baseline_answer: Some(ans),
                        baseline_kind: ans.answer_kind(),
                        baseline_stop: StopReason::Finished,
                        baseline_determination: Determination::Holds,
                        baseline_holds_unwaived: true,
                        mutant_answer: Some(ans),
                        mutant_k_empty: true,
                        mutant_stop: StopReason::Finished,
                        mutant_hit_ruled_bound: false,
                        ruling: Some(&value_only_ruling),
                        boundary: Some(BoundaryStatus::Inside),
                        waiver: None,
                        owed: &owed,
                        ruled: &ruled,
                        sort_hooks: &hooks,
                    }),
                    KillClass::Survived,
                    "equivalent mutant on {case_id} ({:?}) must never be killed",
                    ans.answer_kind()
                );
            }
        }
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end same_spelling test covering direct agreement, baseline findings, TOML parsing, and live mutation determinacy"
    )]
    fn same_theory_same_spelling_opt_in_detects_float_spelling_split_in_baseline_and_mutations() {
        let kore_def = r#"
[]
module HOSTSIZE2
  hooked-sort SortF{} [hook{}("FLOAT.Float")]
endmodule []
"#;
        let hooks = SortHookMap::from_kore_source(kore_def, Some("HOSTSIZE2"));

        let dv_float = |lit: &str| {
            let escaped = lit.replace('\\', "\\\\").replace('"', "\\\"");
            parse_ground_answer(&format!(
                r#"done(`SetItem`(`kore'Dv`(`kore'Sort'App`(#token("SortF","KoreId"),`.List{{"kore'Sorts"}}`(.KList)),#token("\"{escaped}\"","KoreString"))))"#
            ))
            .expect("parse float dv answer")
        };
        let spelling_a = dv_float("1.0e1000000001p53x11");
        let spelling_b = dv_float("10.0e1000000000p53x11");
        let canonical = dv_float("1.0e+1000000001p53x11");
        let ticket = parse_ground_answer(r#"unsupported(#token("\"T\"","String"))"#).expect("t");

        // 1. Default (`same_spelling = false`): both overflow to +Infinityp53x11 and agree by value.
        assert_eq!(
            same_theory_answers_agree_with_options(
                Some(&spelling_a),
                StopReason::Finished,
                &hooks,
                Some(&spelling_b),
                StopReason::Finished,
                &hooks,
                false,
                false,
            ),
            Determination::Holds
        );
        // 2. Opt-in (`same_spelling = true`): distinct spellings of one element DISAGREE.
        assert_eq!(
            same_theory_answers_agree_with_options(
                Some(&spelling_a),
                StopReason::Finished,
                &hooks,
                Some(&spelling_b),
                StopReason::Finished,
                &hooks,
                false,
                true,
            ),
            Determination::DoesNotHold
        );
        // 3. Identical spellings still agree under `same_spelling = true`.
        assert_eq!(
            same_theory_answers_agree_with_options(
                Some(&canonical),
                StopReason::Finished,
                &hooks,
                Some(&canonical),
                StopReason::Finished,
                &hooks,
                false,
                true,
            ),
            Determination::Holds
        );
        // 4. Interaction with `same_kind`: ticket vs finals still exempted when `same_kind = false`,
        //    disagrees when `same_kind = true`.
        assert_eq!(
            same_theory_answers_agree_with_options(
                Some(&canonical),
                StopReason::Finished,
                &hooks,
                Some(&ticket),
                StopReason::Finished,
                &hooks,
                false,
                true,
            ),
            Determination::Holds
        );
        assert_eq!(
            same_theory_answers_agree_with_options(
                Some(&canonical),
                StopReason::Finished,
                &hooks,
                Some(&ticket),
                StopReason::Finished,
                &hooks,
                true,
                true,
            ),
            Determination::DoesNotHold
        );

        // 5. Baseline `evaluate_same_theory_pairs` honours `same_spelling`.
        let make_outcome = |id: &str, ans: &AnswerTerm| CaseGateOutcome {
            id: id.to_owned(),
            subject: Subject::Specification,
            determination: Determination::Holds,
            waived: false,
            waiver_lapsed: false,
            answer_kind: AnswerKind::Finals,
            answer: Some(ans.clone()),
            answer_kore: None,
            answer_expect: Some(ans.to_expect_cell()),
            k_cell_empty: true,
            steps: 1,
            polls: 1,
            stop_reason: StopReason::Finished,
            stop_detail: None,
            hit_rules: Vec::new(),
            consulted_buckets: Vec::new(),
            poll_profile: None,
            difference: None,
            cached: false,
        };
        let outcomes = vec![
            make_outcome("case-spelling-a", &spelling_a),
            make_outcome("case-spelling-b", &spelling_b),
        ];
        let mut hooks_map: FxHashMap<&str, SortHookMap> = FxHashMap::default();
        hooks_map.insert("case-spelling-a", hooks.clone());
        hooks_map.insert("case-spelling-b", hooks);

        let default_findings = evaluate_same_theory_pairs(
            &[SameTheoryPair {
                left: "case-spelling-a".to_owned(),
                right: "case-spelling-b".to_owned(),
                relation: "respell".to_owned(),
                same_kind: false,
                same_spelling: false,
            }],
            &outcomes,
            &hooks_map,
        );
        assert!(default_findings.is_empty());

        let strict_findings = evaluate_same_theory_pairs(
            &[SameTheoryPair {
                left: "case-spelling-a".to_owned(),
                right: "case-spelling-b".to_owned(),
                relation: "respell".to_owned(),
                same_kind: false,
                same_spelling: true,
            }],
            &outcomes,
            &hooks_map,
        );
        assert_eq!(strict_findings.len(), 1);

        // 6. TOML parsing of `same_spelling` (default false, explicit true, both table forms).
        let dir = tempdir().expect("tempdir");
        let flow = FlowConfig::from_toml_str(
            r#"
[spec]
entry = "kore.k"
main_module = "M"

[[same_theory]]
program = "case-spelling-a"
same_theory_as = "case-spelling-b"
relation = "respell"

[[same_theory]]
program = "case-spelling-a"
same_theory_as = "case-spelling-b"
relation = "respell"
same_spelling = true

[[same_theory]]
programs = ["case-spelling-a", "case-spelling-b"]
same_spelling = true
same_kind = true
"#,
            dir.path(),
        )
        .expect("parse FLOW.toml");
        assert_eq!(flow.same_theory.len(), 3);
        assert!(!flow.same_theory[0].same_spelling);
        assert!(flow.same_theory[1].same_spelling);
        assert!(!flow.same_theory[1].same_kind);
        assert!(flow.same_theory[2].same_spelling);
        assert!(flow.same_theory[2].same_kind);

        // 7. Live mutation determinacy honours `same_spelling = true` vs `false`.
        let kore_dv_dir = tempdir().expect("kore_dv_dir");
        let kore_dv_root = kore_dv_dir.path();
        fs::write(
            kore_dv_root.join("spec.k"),
            r#"module KDV-SYNTAX
  syntax Float ::= r"[0-9]+\\.[0-9]+e[+-]?[0-9]+p[0-9]+x[0-9]+" [token]
  syntax KoreDefinition ::= "def" [symbol(def)]
  syntax KorePattern ::= "p1" [symbol(p1)] | "p2" [symbol(p2)]
  syntax KoreId ::= "M" [symbol(modM)]
  syntax Answer ::= done(Set) [symbol(done)]
endmodule

module KDV
  imports KDV-SYNTAX
  imports SET

  configuration
    <k> $PGM:KorePattern </k>
    <answer> .K </answer>

  rule [eval-p1]:
    <k> p1 => .K </k>
    <answer> _ => done(SetItem(1.0e+1000000001p53x11)) </answer>

  rule [eval-p2]:
    <k> p2 => .K </k>
    <answer> _ => done(SetItem(1.0e+1000000001p53x11)) </answer>
endmodule
"#,
        )
        .expect("write kdv spec");
        fs::create_dir_all(kore_dv_root.join("cases/case-spelling-a")).expect("mkdir spelling-a");
        fs::create_dir_all(kore_dv_root.join("cases/case-spelling-b")).expect("mkdir spelling-b");
        // No [expect] ruling on either case (and baseline answers canonical on both), so the ONLY
        // way to kill a value-preserving respelling mutant is via `[[same_theory]]` determinacy!
        fs::write(
            kore_dv_root.join("cases/case-spelling-a/kore-k.toml"),
            r#"
[inputs]
PGM = "p1"
"#,
        )
        .expect("write spelling-a");
        fs::write(
            kore_dv_root.join("cases/case-spelling-b/kore-k.toml"),
            r#"
[inputs]
PGM = "p2"
"#,
        )
        .expect("write spelling-b");

        let make_flow = |same_spelling: bool| {
            let flow_toml = format!(
                r#"
[spec]
entry = "spec.k"
main_module = "KDV"
syntax_module = "KDV-SYNTAX"

[[program]]
cases = "cases/*/kore-k.toml"
unruled = true

[[same_theory]]
program = "cases/case-spelling-a/kore-k.toml"
same_theory_as = "cases/case-spelling-b/kore-k.toml"
relation = "respell"
same_spelling = {same_spelling}
"#
            );
            fs::write(kore_dv_root.join("FLOW.toml"), flow_toml).expect("write FLOW.toml");
            FlowConfig::load(&kore_dv_root.join("FLOW.toml")).expect("load flow")
        };

        // Mutant changes `eval-p1` to `1.0e1000000001p53x11` and `eval-p2` to `10.0e1000000000p53x11`
        // — both have the exact same canonical Float value as baseline (`+Infinityp53x11`), so
        // individual case diffs survive under hooked-sort normalization; only `same_spelling = true`
        // kills the mutant via `KillClass::Determinacy`!
        let catalog = MutationCatalog::from_toml_str(
            r#"
[[mutation]]
id = "float-spelling-split"
misunderstanding = "spells overflow float as written instead of canonically"
  [[mutation.edit]]
  file = "spec.k"
  rule = "eval-p1"
  find = "1.0e+1000000001p53x11"
  replace = "1.0e1000000001p53x11"
  [[mutation.edit]]
  file = "spec.k"
  rule = "eval-p2"
  find = "1.0e+1000000001p53x11"
  replace = "10.0e1000000000p53x11"
"#,
        )
        .expect("parse catalog");

        // With `same_spelling = false`: value-equivalent respelling survives both case & determinacy checks.
        let flow_value = make_flow(false);
        let compiled_value =
            CompiledFlowSpec::compile(&flow_value, &NULL_TELEMETRY).expect("compile");
        let base_value = run_flow_gate(
            &flow_value,
            &compiled_value,
            None,
            &FlowGateOptions {
                max_workers: Some(1),
                ..FlowGateOptions::default()
            },
        )
        .expect("baseline");
        assert!(base_value.same_theory_findings.is_empty());
        let rep_value = run_flow_mutations(
            &flow_value,
            &compiled_value,
            &base_value,
            &catalog,
            &MutationGateOptions {
                max_workers: Some(1),
                ..MutationGateOptions::default()
            },
        )
        .expect("mutations value");
        assert_eq!(rep_value.mutants[0].kill_class, KillClass::Survived);

        // With `same_spelling = true`: determinacy kills the spelling split!
        let flow_spell = make_flow(true);
        let compiled_spell =
            CompiledFlowSpec::compile(&flow_spell, &NULL_TELEMETRY).expect("compile");
        let base_spell = run_flow_gate(
            &flow_spell,
            &compiled_spell,
            None,
            &FlowGateOptions {
                max_workers: Some(1),
                ..FlowGateOptions::default()
            },
        )
        .expect("baseline");
        assert!(base_spell.same_theory_findings.is_empty());
        let rep_spell = run_flow_mutations(
            &flow_spell,
            &compiled_spell,
            &base_spell,
            &catalog,
            &MutationGateOptions {
                max_workers: Some(1),
                ..MutationGateOptions::default()
            },
        )
        .expect("mutations spell");
        assert_eq!(rep_spell.mutants[0].kill_class, KillClass::Determinacy);
    }

    #[test]
    fn resolve_worker_count_caps_by_cpu_and_honours_env_and_explicit_precedence() {
        // Default: capped at CPU count even when RAM could support many more workers.
        assert_eq!(
            resolve_worker_count_from_inputs(None, None, Some(512_000), 20, 512, 8)
                .expect("cpu cap"),
            8
        );
        // Default: capped by RAM when RAM headroom allows fewer workers than CPUs.
        assert_eq!(
            resolve_worker_count_from_inputs(None, None, Some(22_528), 20, 512, 32)
                .expect("ram cap"),
            4
        );
        // Default: minimum of 1 when available RAM is below reserve.
        assert_eq!(
            resolve_worker_count_from_inputs(None, None, Some(10_000), 20, 512, 32)
                .expect("min 1"),
            1
        );
        // Default without /proc/meminfo falls back to half CPUs (minimum 1).
        assert_eq!(
            resolve_worker_count_from_inputs(None, None, None, 20, 512, 16)
                .expect("no meminfo"),
            8
        );
        assert_eq!(
            resolve_worker_count_from_inputs(None, None, None, 20, 512, 1)
                .expect("no meminfo 1 cpu"),
            1
        );

        // KAYO_WORKERS overrides the RAM/CPU default; blank string is ignored.
        assert_eq!(
            resolve_worker_count_from_inputs(None, Some("5"), Some(512_000), 20, 512, 32)
                .expect("env override"),
            5
        );
        assert_eq!(
            resolve_worker_count_from_inputs(None, Some("  6  "), Some(512_000), 20, 512, 32)
                .expect("env trimmed"),
            6
        );
        assert_eq!(
            resolve_worker_count_from_inputs(None, Some("   "), Some(512_000), 20, 512, 12)
                .expect("blank env falls back"),
            12
        );

        // Explicit --workers overrides KAYO_WORKERS (and wins even if env is invalid).
        assert_eq!(
            resolve_worker_count_from_inputs(Some(3), Some("9"), Some(512_000), 20, 512, 32)
                .expect("explicit beats env"),
            3
        );
        assert_eq!(
            resolve_worker_count_from_inputs(Some(2), Some("invalid"), Some(512_000), 20, 512, 32)
                .expect("explicit ignores invalid env"),
            2
        );

        // Validation errors on zero or malformed worker counts.
        assert!(resolve_worker_count_from_inputs(Some(0), None, Some(64_000), 20, 512, 8).is_err());
        assert!(
            resolve_worker_count_from_inputs(None, Some("0"), Some(64_000), 20, 512, 8).is_err()
        );
        assert!(
            resolve_worker_count_from_inputs(None, Some("abc"), Some(64_000), 20, 512, 8).is_err()
        );
        assert!(
            resolve_worker_count_from_inputs(None, Some("-2"), Some(64_000), 20, 512, 8).is_err()
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "covers Item 25(a), 25(b), and 25(c) unified kill-grading cases together"
    )]
    fn unified_control_end_kill_grading_covers_non_finals_poll_bound_and_accepted_variants() {
        let undetermined = parse_ground_answer(
            r#"undetermined(#token("\"spec:r423-conditional-end\"","String"))"#,
        )
        .expect("undetermined");
        let ticket =
            parse_ground_answer(r#"unsupported(#token("\"SPEC-LIMIT-HOOK\"","String"))"#)
                .expect("ticket");
        let finals_a = parse_ground_answer(r"done(`SetItem`(a()))").expect("finals_a");
        let finals_b = parse_ground_answer(r"done(`SetItem`(b()))").expect("finals_b");
        let nm_ab = parse_ground_answer(
            r#"nomodel(`_Set_`(`SetItem`(#token("\"spec:r465-total-with-function\"","String")),`SetItem`(#token("\"spec:r836-no-denotation\"","String"))))"#,
        )
        .expect("nm_ab");
        let nm_a = parse_ground_answer(
            r#"nomodel(`SetItem`(#token("\"spec:r465-total-with-function\"","String")))"#,
        )
        .expect("nm_a");
        let nm_c = parse_ground_answer(
            r#"nomodel(`SetItem`(#token("\"spec:r999-unrelated\"","String")))"#,
        )
        .expect("nm_c");

        let owed = BTreeSet::from([
            "controls/case-owed-undet/kore-k.toml".to_owned(),
            "controls/case-owed-bound/kore-k.toml".to_owned(),
            "controls/c-multi/kore-k.toml".to_owned(),
        ]);
        let ruled = BTreeMap::from([("controls/c-p3/kore-k.toml".to_owned(), RuledWhy::P3)]);
        let hooks = SortHookMap::standard_defaults();

        let undet_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern(
                        r#"undetermined(#token("\"spec:r423-conditional-end\"","String"))"#,
                    )
                    .expect("pat"),
                )]),
                requires: None,
            }],
        };
        let finals_a_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern(r"done(`SetItem`(a()))").expect("pat"),
                )]),
                requires: None,
            }],
        };
        // Multi-end P3 ruling accepting both `{t465, t836}` and subset `{t465}` (not `{t999}`).
        let multi_p3_ruling = Ruling {
            ends: vec![
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern(
                            r#"nomodel(`_Set_`(`SetItem`(#token("\"spec:r465-total-with-function\"","String")),`SetItem`(#token("\"spec:r836-no-denotation\"","String"))))"#,
                        )
                        .expect("pat"),
                    )]),
                    requires: None,
                },
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern(
                            r#"nomodel(`SetItem`(#token("\"spec:r465-total-with-function\"","String")))"#,
                        )
                        .expect("pat"),
                    )]),
                    requires: None,
                },
            ],
        };
        let multi_finals_ruling = Ruling {
            ends: vec![
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern(r"done(`SetItem`(a()))").expect("pat"),
                    )]),
                    requires: None,
                },
                RulingEnd {
                    cells: BTreeMap::from([(
                        "answer".to_owned(),
                        parse_ruling_pattern(r"done(`SetItem`(b()))").expect("pat"),
                    )]),
                    requires: None,
                },
            ],
        };

        // 25(a): Inside, owed non-finals (`undetermined`) control rejects a mutant ticket.
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-owed-undet/kore-k.toml",
                baseline_answer: Some(&undetermined),
                baseline_kind: AnswerKind::Undetermined,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&ticket),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&undet_ruling),
                boundary: Some(BoundaryStatus::Inside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::ValueDiff
        );

        // 25(b): Inside, owed control kills a mutant hitting the ruled poll bound; outside/unowed
        // or wall-clock timeout or sub-ruled-bound cap stays Inconclusive.
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-owed-bound/kore-k.toml",
                baseline_answer: Some(&finals_a),
                baseline_kind: AnswerKind::Finals,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: None,
                mutant_k_empty: false,
                mutant_stop: StopReason::PollLimit,
                mutant_hit_ruled_bound: true,
                ruling: Some(&finals_a_ruling),
                boundary: Some(BoundaryStatus::Inside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::PollLimit
        );
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-owed-bound/kore-k.toml",
                baseline_answer: Some(&finals_a),
                baseline_kind: AnswerKind::Finals,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: None,
                mutant_k_empty: false,
                mutant_stop: StopReason::DeadlineExceeded,
                mutant_hit_ruled_bound: false,
                ruling: Some(&finals_a_ruling),
                boundary: Some(BoundaryStatus::Inside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Inconclusive
        );
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/c-outside/kore-k.toml",
                baseline_answer: Some(&finals_a),
                baseline_kind: AnswerKind::Finals,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: None,
                mutant_k_empty: false,
                mutant_stop: StopReason::PollLimit,
                mutant_hit_ruled_bound: true,
                ruling: Some(&finals_a_ruling),
                boundary: Some(BoundaryStatus::Outside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Inconclusive
        );
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/case-owed-bound/kore-k.toml",
                baseline_answer: Some(&finals_a),
                baseline_kind: AnswerKind::Finals,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: None,
                mutant_k_empty: false,
                mutant_stop: StopReason::PollLimit,
                mutant_hit_ruled_bound: true,
                ruling: Some(&finals_a_ruling),
                boundary: None,
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Inconclusive,
            "an unknown boundary must fail closed rather than count a totality kill"
        );

        // 25(c): Mutant whose answer differs from baseline's but is STILL accepted by the control's
        // end survives (both on P3 nomodel subsets AND on non-ruled multi-end controls), while an
        // answer rejected by the end kills.
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/c-p3/kore-k.toml",
                baseline_answer: Some(&nm_ab),
                baseline_kind: AnswerKind::Nomodel,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&nm_a),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&multi_p3_ruling),
                boundary: Some(BoundaryStatus::Unjudged),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Survived
        );
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/c-p3/kore-k.toml",
                baseline_answer: Some(&nm_ab),
                baseline_kind: AnswerKind::Nomodel,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&nm_c),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&multi_p3_ruling),
                boundary: Some(BoundaryStatus::Unjudged),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::ValueDiff
        );
        assert_eq!(
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "controls/c-multi/kore-k.toml",
                baseline_answer: Some(&finals_a),
                baseline_kind: AnswerKind::Finals,
                baseline_stop: StopReason::Finished,
                baseline_determination: Determination::Holds,
                baseline_holds_unwaived: true,
                mutant_answer: Some(&finals_b),
                mutant_k_empty: true,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&multi_finals_ruling),
                boundary: Some(BoundaryStatus::Inside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            }),
            KillClass::Survived
        );
    }

    #[test]
    fn answer_to_expect_cell_round_trips_and_matches_only_that_answer_in_waiver() {
        let samples = [
            // Ticket
            parse_ground_answer(r#"unsupported(#token("\"SPEC-LIMIT-HOST-SIZE\"","String"))"#)
                .expect("ticket"),
            // Empty set finals
            parse_ground_answer(r"done(`.Set`(.KList))").expect("empty finals"),
            // Multi-element conditioned finals (precision waiver shape)
            parse_ground_answer(
                r#"done(`_Set_`(`SetItem`(`kore'And`(`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'App`(#token("Lblfin","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)),`kore'Not`(`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Ceil`(`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'Sort'App`(#token("SortS","KoreId"),`.List{"kore'Sorts"}`(.KList)),`kore'App`(#token("Lblg","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList)))))),`SetItem`(`kore'Dv`(`kore'Sort'App`(#token("SortStr","KoreId"),`.List{"kore'Sorts"}`(.KList)),#token("\"a\\nb\\\"c\\\\d\"","KoreString")))))"#,
            )
            .expect("conditioned finals"),
            // Nomodel with multiple IDs
            parse_ground_answer(
                r#"nomodel(`_Set_`(`SetItem`(#token("\"spec:r465-total-with-function\"","String")),`SetItem`(#token("\"spec:r836-no-denotation\"","String"))))"#,
            )
            .expect("nomodel"),
            // String containing quotes, backslashes, control chars, and non-ASCII
            AnswerTerm::Apply {
                label: "refused".to_owned(),
                args: vec![AnswerTerm::String("a\"b\\c\nd\t\u{0000}\u{0100}\u{1F600}".to_owned())],
            },
            // Unwritable with special label characters
            AnswerTerm::Apply {
                label: "unwritable".to_owned(),
                args: vec![
                    AnswerTerm::String("SortL{}".to_owned()),
                    AnswerTerm::String("spec:r356-list-off-range".to_owned()),
                ],
            },
        ];

        let hooks = SortHookMap::empty();
        let wrong_ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern(r#"done(`SetItem`(`kore'App`(#token("Lblother","KoreId"),`.List{"kore'Sorts"}`(.KList),`.List{"kore'Patterns"}`(.KList))))"#)
                        .expect("other"),
                )]),
                requires: None,
            }],
        };

        for (i, sample) in samples.iter().enumerate() {
            let cell = sample.to_expect_cell();
            // Must be strictly printable ASCII for safe TOML/JSON copy-paste.
            assert!(
                cell.chars().all(|c| c.is_ascii() && !c.is_ascii_control()),
                "answer_expect must be printable ASCII, got: {cell}"
            );
            // Must round-trip identically through `parse_ground_answer`.
            let reparsed = parse_ground_answer(&cell)
                .unwrap_or_else(|e| panic!("sample {i} failed to reparse `{cell}`: {e}"));
            assert_eq!(&reparsed, sample, "round-trip mismatch for sample {i}: {cell}");

            // Copying `cell` into a waiver's `reaches` matches `sample` and NO other sample.
            let waiver = Waiver {
                kind: WaiverKind::Expectation,
                program: Some(format!("case-{i}")),
                mutation: None,
                reaches: Some(Ruling {
                    ends: vec![RulingEnd {
                        cells: BTreeMap::from([(
                            "answer".to_owned(),
                            parse_ruling_pattern(&cell).expect("parse waiver pattern"),
                        )]),
                        requires: None,
                    }],
                }),
                cites: None,
                ticket: Some("EX-WAIVER".to_owned()),
                reason: "copied from answer_expect".to_owned(),
                while_waived: None,
            };
            let j_self = judge_answer_against_ruling_with_hooks(
                Some(sample),
                true,
                StopReason::Finished,
                Some(&wrong_ruling),
                Some(BoundaryStatus::Inside),
                Some(&waiver),
                &hooks,
            );
            assert_eq!(j_self.determination, Determination::Holds);
            assert!(j_self.waived, "waiver must match sample {i}");

            for (j, other) in samples.iter().enumerate() {
                if i == j {
                    continue;
                }
                let j_other = judge_answer_against_ruling_with_hooks(
                    Some(other),
                    true,
                    StopReason::Finished,
                    Some(&wrong_ruling),
                    Some(BoundaryStatus::Inside),
                    Some(&waiver),
                    &hooks,
                );
                assert_eq!(
                    j_other.determination,
                    Determination::DoesNotHold,
                    "waiver for sample {i} must NOT match distinct sample {j}"
                );
            }
        }
    }

    #[test]
    fn resolve_profile_case_handles_exact_basename_substring_missing_and_ambiguous() {
        let make_case = |id: &str| FlowCase {
            id: id.to_owned(),
            case_path: Some(PathBuf::from(id)),
            inputs: BTreeMap::new(),
            ruling: None,
            start_sort: None,
        };
        let flow = FlowConfig {
            manifest_dir: PathBuf::from("."),
            spec: FlowSpecConfig {
                entry: PathBuf::from("kore.k"),
                entry_relative: PathBuf::from("kore.k"),
                main_module: "DEMO-SPEC".to_owned(),
                syntax_module: None,
                include_dirs: Vec::new(),
                md_selector: None,
                assume_joined: Vec::new(),
            },
            corpus_root: PathBuf::from("."),
            budget: FlowBudgetConfig::default(),
            run: FlowRunConfig::default(),
            ends: Vec::new(),
            projections: Vec::new(),
            cases: vec![
                make_case("cases/sample-cell-map/kore-k.toml"),
                make_case("controls/c36-cell-key-twice/kore-k.toml"),
                make_case("controls/case-100-alpha/kore-k.toml"),
                make_case("controls/case-101-alpha/kore-k.toml"),
            ],
            waivers: Vec::new(),
            same_theory: Vec::new(),
            boundary: BTreeMap::new(),
            owed: BTreeSet::new(),
            ruled: BTreeMap::new(),
            answer_shape: None,
        };

        assert_eq!(
            resolve_profile_case(&flow, "cases/sample-cell-map/kore-k.toml")
                .expect("exact match")
                .id,
            "cases/sample-cell-map/kore-k.toml"
        );
        assert_eq!(
            resolve_profile_case(&flow, "sample-cell-map")
                .expect("basename match")
                .id,
            "cases/sample-cell-map/kore-k.toml"
        );
        assert_eq!(
            resolve_profile_case(&flow, "cell-key-twice")
                .expect("unique substring match")
                .id,
            "controls/c36-cell-key-twice/kore-k.toml"
        );
        assert!(resolve_profile_case(&flow, "nonexistent-case").is_err());
        assert!(resolve_profile_case(&flow, "alpha").is_err());
        assert!(resolve_profile_case(&flow, "   ").is_err());
    }

    #[test]
    fn judge_treats_halted_stops_as_halted_and_finished_non_answers_as_stuck() {
        let hooks = SortHookMap::standard_defaults();
        let ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern("`done`(`.Set`(.KList))").expect("parse"),
                )]),
                requires: None,
            }],
        };
        let dotk = AnswerTerm::Apply {
            label: "dotk".to_owned(),
            args: Vec::new(),
        };

        for reason in [
            StopReason::HostRefused,
            StopReason::MemoryLimit,
            StopReason::PollLimit,
            StopReason::StepLimit,
            StopReason::DeadlineExceeded,
            StopReason::OpenReading,
            StopReason::Incomplete,
        ] {
            for actual in [None, Some(&dotk)] {
                let judgment = judge_answer_against_ruling_with_hooks(
                    actual,
                    false,
                    reason,
                    Some(&ruling),
                    Some(BoundaryStatus::Inside),
                    None,
                    &hooks,
                );
                assert_eq!(judgment.determination, Determination::Inconclusive);
                assert_eq!(judgment.answer_kind, AnswerKind::Halted);
                assert!(!judgment.waived);
                assert!(judgment.difference.is_none());
            }
        }

        for actual in [None, Some(&dotk)] {
            let stuck = judge_answer_against_ruling_with_hooks(
                actual,
                false,
                StopReason::Finished,
                Some(&ruling),
                Some(BoundaryStatus::Inside),
                None,
                &hooks,
            );
            assert_eq!(stuck.determination, Determination::DoesNotHold);
            assert_eq!(stuck.answer_kind, AnswerKind::Stuck);
        }

        let halted_json = serde_json::to_value(AnswerKind::Halted).expect("serialize halted");
        let stuck_json = serde_json::to_value(AnswerKind::Stuck).expect("serialize stuck");
        assert_eq!(halted_json, serde_json::json!("halted"));
        assert_eq!(stuck_json, serde_json::json!("stuck"));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "exercises HostRefused, MemoryLimit, PollLimit, and Finished stuck outcomes end-to-end"
    )]
    fn native_halt_reports_halted_kind_stop_reason_and_symbol_in_json() {
        use kayo_hooks::lookup_hook;
        use kayo_symbolic::native::index::{CompiledRule, RuleId};
        use kayo_symbolic::native::symbol::{CollectionRole, DefinitionEpoch, SymbolFlags};
        use kayo_symbolic::TheoryKind;

        let mut table = SymbolTable::new(DefinitionEpoch::new(34));
        let sort_top = table.intern_sort("SortGeneratedTopCell").id();
        let sort_kcell = table.intern_sort("SortKCell").id();
        let sort_anscell = table.intern_sort("SortAnswerCell").id();
        let sort_k = table.intern_sort("SortK").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_int = table.intern_sort("SortInt").id();
        let sort_list = table.intern_sort("SortList").id();

        let top_sym = table.intern_symbol(
            "Lbl'-LT-'generatedTop'-GT-'",
            &[sort_kcell, sort_anscell],
            sort_top,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let kcell_sym = table.intern_symbol(
            "Lbl'-LT-'k'-GT-'",
            &[sort_k],
            sort_kcell,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let anscell_sym = table.intern_symbol(
            "Lbl'-LT-'answer'-GT-'",
            &[sort_k],
            sort_anscell,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let dotk_sym = table.intern_symbol("dotk", &[], sort_k, SymbolFlags::CONSTRUCTOR, None);
        let kseq_sym = table.intern_symbol(
            "kseq",
            &[sort_kitem, sort_k],
            sort_k,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let list_unit = table.intern_symbol(
            "Lbl'Stop'List",
            &[],
            sort_list,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("LIST.unit").expect("LIST.unit").id),
        );
        let list_elem = table.intern_symbol(
            "LblListItem",
            &[sort_kitem],
            sort_list,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("LIST.element").expect("LIST.element").id),
        );
        let list_concat = table.intern_symbol(
            "Lbl'Unds'List'Unds'",
            &[sort_list, sort_list],
            sort_list,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("LIST.concat").expect("LIST.concat").id),
        );
        table.register_collection_role(list_unit.id(), CollectionRole::ListUnit(sort_list));
        table.register_collection_role(list_elem.id(), CollectionRole::ListElement(sort_list));
        table.register_collection_role(list_concat.id(), CollectionRole::ListConcat(sort_list));

        let list_make = table.intern_symbol(
            "LblmakeList",
            &[sort_int, sort_kitem],
            sort_list,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("LIST.make").expect("LIST.make").id),
        );
        let spin_sym = table.intern_symbol(
            "Lblspin",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let x_int = Term::element_variable(0, sort_int);
        let spin_rule = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Function,
            Term::application(spin_sym.clone(), [x_int.clone()]),
            Term::application(spin_sym.clone(), [x_int]),
        );

        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            vec![spin_rule],
            digest_bytes(b"item34-halt-test"),
        ));
        let kore_to_kast = FxHashMap::default();
        let dotk_term = Term::application(dotk_sym, []);
        let wrap_cfg = |k_item: Term| {
            let k_val = Term::application(kseq_sym.clone(), [k_item, dotk_term.clone()]);
            Term::application(
                top_sym.clone(),
                [
                    Term::application(kcell_sym.clone(), [k_val]),
                    Term::application(anscell_sym.clone(), [dotk_term.clone()]),
                ],
            )
        };
        let elem = Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, 7_i64));

        // 1. HostRefused on LblmakeList -> answer_kind == "halted", stop_reason == "HostRefused",
        //    stop_detail names `LblmakeList` and `LIST.make`.
        let refused_cfg = wrap_cfg(Term::injection(
            sort_list,
            sort_kitem,
            Term::application(
                list_make.clone(),
                [Term::int_literal(sort_int, 2_147_483_648_i64), elem.clone()],
            ),
        ));
        let refused_run = execute_native_case(
            &kore_to_kast,
            &theory,
            refused_cfg,
            ExecutionBudget::unbounded(),
            CoverageConfig::default(),
            None,
        )
        .expect("execute host refused");
        assert_eq!(refused_run.stop_reason, StopReason::HostRefused);
        assert_eq!(refused_run.answer_kind, AnswerKind::Halted);
        assert!(
            refused_run
                .stop_detail
                .as_deref()
                .is_some_and(|d| d.contains("LblmakeList") && d.contains("LIST.make")),
            "expected KORE symbol and hook in stop_detail, got {:?}",
            refused_run.stop_detail
        );

        let hooks = SortHookMap::standard_defaults();
        let judgment = judge_answer_against_ruling_with_hooks(
            refused_run.answer.as_ref(),
            refused_run.k_cell_empty,
            refused_run.stop_reason,
            None,
            Some(BoundaryStatus::Inside),
            None,
            &hooks,
        );
        let outcome = CaseGateOutcome {
            id: "probe/host-refused".to_owned(),
            subject: Subject::Specification,
            determination: judgment.determination,
            waived: judgment.waived,
            waiver_lapsed: judgment.waiver_lapsed,
            answer_kind: judgment.answer_kind,
            answer: refused_run.answer,
            answer_kore: refused_run.answer_kore,
            answer_expect: None,
            k_cell_empty: refused_run.k_cell_empty,
            steps: refused_run.steps,
            polls: refused_run.polls,
            stop_reason: refused_run.stop_reason,
            stop_detail: refused_run.stop_detail,
            hit_rules: Vec::new(),
            consulted_buckets: Vec::new(),
            poll_profile: None,
            difference: judgment.difference,
            cached: false,
        };
        let json = serde_json::to_value(&outcome).expect("serialize CaseGateOutcome");
        assert_eq!(json["answer_kind"], "halted");
        assert_eq!(json["stop_reason"], "HostRefused");
        assert!(
            json["stop_detail"]
                .as_str()
                .is_some_and(|d| d.contains("LblmakeList") && d.contains("LIST.make"))
        );

        // 2. MemoryLimit on LblmakeList -> answer_kind == "halted", stop_reason == "MemoryLimit".
        let mem_cfg = wrap_cfg(Term::injection(
            sort_list,
            sort_kitem,
            Term::application(
                list_make,
                [Term::int_literal(sort_int, 50_000_i64), elem],
            ),
        ));
        let mem_run = execute_native_case(
            &kore_to_kast,
            &theory,
            mem_cfg,
            ExecutionBudget::unbounded().with_max_memory_bytes(64 * 1024),
            CoverageConfig::default(),
            None,
        )
        .expect("execute memory limit");
        assert_eq!(mem_run.stop_reason, StopReason::MemoryLimit);
        assert_eq!(mem_run.answer_kind, AnswerKind::Halted);
        assert!(
            mem_run
                .stop_detail
                .as_deref()
                .is_some_and(|d| d.contains("LblmakeList") && d.contains("LIST.make"))
        );

        // 3. PollLimit on Lblspin -> answer_kind == "halted", stop_reason == "PollLimit".
        let poll_cfg = wrap_cfg(Term::injection(
            sort_int,
            sort_kitem,
            Term::application(spin_sym, [Term::int_literal(sort_int, 1_i64)]),
        ));
        let poll_run = execute_native_case(
            &kore_to_kast,
            &theory,
            poll_cfg,
            ExecutionBudget::unbounded().with_max_polls(32),
            CoverageConfig::default(),
            None,
        )
        .expect("execute poll limit");
        assert_eq!(poll_run.stop_reason, StopReason::PollLimit);
        assert_eq!(poll_run.answer_kind, AnswerKind::Halted);

        // 4. Finished with `.K` in `<answer>` -> answer_kind == "stuck".
        let stuck_cfg = wrap_cfg(Term::injection(
            sort_int,
            sort_kitem,
            Term::int_literal(sort_int, 42_i64),
        ));
        let stuck_run = execute_native_case(
            &kore_to_kast,
            &theory,
            stuck_cfg,
            ExecutionBudget::unbounded(),
            CoverageConfig::default(),
            None,
        )
        .expect("execute finished stuck");
        assert_eq!(stuck_run.stop_reason, StopReason::Finished);
        assert_eq!(stuck_run.answer_kind, AnswerKind::Stuck);
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "constructs an end-to-end minimal native theory with a stuck-guard rewrite rule"
    )]
    fn stuck_guard_in_native_case_halts_as_open_reading_never_branching() {
        use kayo_symbolic::native::index::{CompiledRule, RuleId};
        use kayo_symbolic::native::symbol::{DefinitionEpoch, SymbolFlags};
        use kayo_symbolic::TheoryKind;

        let mut table = SymbolTable::new(DefinitionEpoch::new(50));
        let sort_top = table.intern_sort("SortGeneratedTopCell").id();
        let sort_kcell = table.intern_sort("SortKCell").id();
        let sort_anscell = table.intern_sort("SortAnswerCell").id();
        let sort_k = table.intern_sort("SortK").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_bool = table.intern_sort("SortBool").id();

        let top_sym = table.intern_symbol(
            "Lbl'-LT-'generatedTop'-GT-'",
            &[sort_kcell, sort_anscell],
            sort_top,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let kcell_sym = table.intern_symbol(
            "Lbl'-LT-'k'-GT-'",
            &[sort_k],
            sort_kcell,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let anscell_sym = table.intern_symbol(
            "Lbl'-LT-'answer'-GT-'",
            &[sort_k],
            sort_anscell,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let dotk_sym = table.intern_symbol("dotk", &[], sort_k, SymbolFlags::CONSTRUCTOR, None);
        let kseq_sym = table.intern_symbol(
            "kseq",
            &[sort_kitem, sort_k],
            sort_k,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let start_sym =
            table.intern_symbol("Lblstart", &[], sort_kitem, SymbolFlags::CONSTRUCTOR, None);
        let bad_ans_sym =
            table.intern_symbol("LblbadAnswer", &[], sort_kitem, SymbolFlags::CONSTRUCTOR, None);
        let stuck_pred = table.intern_symbol(
            "LblstuckPred",
            &[sort_kitem],
            sort_bool,
            SymbolFlags::FUNCTION,
            None,
        );

        let wrap_cfg = |k_item: Option<Term>, ans: Term| -> Term {
            let k_val = k_item.map_or_else(
                || Term::application(dotk_sym.clone(), []),
                |item| Term::application(kseq_sym.clone(), [item, Term::application(dotk_sym.clone(), [])]),
            );
            Term::application(
                top_sym.clone(),
                [
                    Term::application(kcell_sym.clone(), [k_val]),
                    Term::application(anscell_sym.clone(), [ans]),
                ],
            )
        };

        // Rewrite rule guarded by an unreduced function call `stuckPred(start()) == true`:
        // under strict_abort_open(), this must halt with StopReason::OpenReading (AnswerKind::Halted),
        // never branching onto `badAnswer()`.
        let var_a = Term::element_variable(0, sort_k);
        let lhs = wrap_cfg(Some(Term::application(start_sym.clone(), [])), var_a);
        let rhs = wrap_cfg(
            None,
            Term::application(
                kseq_sym.clone(),
                [
                    Term::application(bad_ans_sym, []),
                    Term::application(dotk_sym.clone(), []),
                ],
            ),
        );
        let guard = kayo_symbolic::native::predicate::Predicate::equals(
            Term::application(stuck_pred, [Term::application(start_sym.clone(), [])]),
            Term::bool_literal(sort_bool, true),
        );
        let rule = CompiledRule::new(RuleId::new(0), TheoryKind::Rewrite, lhs, rhs)
            .with_requires(guard);

        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            vec![rule],
            digest_bytes(b"item50-stuck-guard"),
        ));
        let initial = wrap_cfg(
            Some(Term::application(start_sym, [])),
            Term::application(dotk_sym.clone(), []),
        );
        let run = execute_native_case(
            &FxHashMap::default(),
            &theory,
            initial,
            ExecutionBudget::default(),
            CoverageConfig::default(),
            None,
        )
        .expect("execute_native_case runs");

        assert_eq!(run.stop_reason, StopReason::OpenReading);
        assert_eq!(run.answer_kind, AnswerKind::Halted);
        assert_ne!(run.answer_kind, AnswerKind::Stuck);
    }

    #[test]
    fn flow_run_cache_key_isolates_coverage_memory_fallback_and_engine_version() {
        let spec = digest_bytes(b"spec-v1");
        let fb_a = Some(digest_bytes(b"fallback-grammar-a"));
        let fb_b = Some(digest_bytes(b"fallback-grammar-b"));
        let base_inputs = FlowRunKeyInputs {
            spec_digest: spec,
            fallback_grammar_digest: fb_a,
            inputs_digest: digest_bytes(b"inputs-v1"),
            max_polls: Some(1000),
            max_depth: Some(64),
            memory_mb: Some(512),
            track_coverage: false,
            smt_mode: SmtMode::Disabled,
            z3: None,
            external_hooks: None,
            engine_version: "engine-a",
        };
        let base = flow_run_cache_key(&base_inputs);
        let with_cov = flow_run_cache_key(&FlowRunKeyInputs {
            track_coverage: true,
            ..base_inputs
        });
        let diff_mem = flow_run_cache_key(&FlowRunKeyInputs {
            memory_mb: Some(1024),
            ..base_inputs
        });
        let diff_engine = flow_run_cache_key(&FlowRunKeyInputs {
            engine_version: "engine-b",
            ..base_inputs
        });
        let diff_fallback = flow_run_cache_key(&FlowRunKeyInputs {
            fallback_grammar_digest: fb_b,
            ..base_inputs
        });
        let no_fallback = flow_run_cache_key(&FlowRunKeyInputs {
            fallback_grammar_digest: None,
            ..base_inputs
        });
        let diff_polls_presence = flow_run_cache_key(&FlowRunKeyInputs {
            max_polls: None,
            ..base_inputs
        });
        let with_hooks = flow_run_cache_key(&FlowRunKeyInputs {
            external_hooks: Some(digest_bytes(b"hooks")),
            ..base_inputs
        });
        assert_eq!(base, flow_run_cache_key(&base_inputs), "keys are deterministic");
        assert_ne!(base, with_cov, "track_coverage must isolate cache keys");
        assert_ne!(base, diff_mem, "memory_mb must isolate cache keys");
        assert_ne!(base, diff_engine, "engine_version must isolate cache keys");
        assert_ne!(
            base, diff_fallback,
            "fallback_grammar_digest must isolate cache keys"
        );
        assert_ne!(
            base, no_fallback,
            "presence of fallback_grammar_digest must isolate cache keys"
        );
        assert_ne!(base, diff_polls_presence, "bound presence must isolate cache keys");
        assert_ne!(base, with_hooks, "external hook identity must isolate cache keys");
    }

    #[test]
    fn ledgers_reject_unknown_fields() {
        let dir = tempdir().expect("tempdir");
        let write = |name: &str, body: &str| {
            let path = dir.path().join(name);
            fs::write(&path, body).expect("write ledger");
            path
        };
        let owed_ok = write("OWED.toml", "programs = [\"a\"]\n");
        assert_eq!(
            load_owed_ledger(&owed_ok).expect("owed"),
            BTreeSet::from(["a".to_owned()])
        );
        let owed_typo = write("OWED-typo.toml", "program = [\"a\"]\n");
        assert!(load_owed_ledger(&owed_typo).is_err(), "typo'd key must not yield an empty ledger");

        let ruled_ok = write("RULED.toml", "programs = [\"a\", { program = \"b\", why = \"p3\" }]\n");
        assert_eq!(load_ruled_ledger(&ruled_ok).expect("ruled").len(), 2);
        let ruled_typo = write("RULED-typo.toml", "programs = []\nprogams = [\"a\"]\n");
        assert!(load_ruled_ledger(&ruled_typo).is_err());

        let boundary_ok = write("BOUNDARY.toml", "[[program]]\nid = \"a\"\nverdict = \"inside\"\n");
        assert_eq!(
            load_boundary_ledger(&boundary_ok).expect("boundary").get("a"),
            Some(&BoundaryStatus::Inside)
        );
        let boundary_typo = write("BOUNDARY-typo.toml", "[[programs]]\nid = \"a\"\nverdict = \"inside\"\n");
        assert!(load_boundary_ledger(&boundary_typo).is_err());
    }

    #[test]
    fn settle_mutant_wave_is_schedule_independent() {
        let err = || CheckError::StoreIntegrity("late failure".to_owned());
        let raw = || vec![Ok(0_u8), Ok(1), Ok(2), Err(err()), Ok(4)];
        assert_eq!(settle_mutant_wave(raw(), 1).expect("kill at 1"), vec![0, 1]);
        assert_eq!(settle_mutant_wave(raw(), 2).expect("kill at 2"), vec![0, 1, 2]);
        assert!(settle_mutant_wave(raw(), 3).is_err(), "errors at or before the kill surface");
        assert!(settle_mutant_wave(raw(), usize::MAX).is_err(), "full mode sees every error");
        assert_eq!(settle_mutant_wave::<u8>(Vec::new(), usize::MAX).expect("empty"), Vec::<u8>::new());

        let earliest = AtomicUsize::new(usize::MAX);
        let kills = [9_usize, 3, 7, 5];
        rayon::scope(|s| {
            for &idx in &kills {
                let earliest = &earliest;
                s.spawn(move |_| {
                    earliest.fetch_min(idx, Ordering::AcqRel);
                });
            }
        });
        assert_eq!(earliest.into_inner(), 3, "fetch_min converges on the earliest kill");
    }

    #[test]
    fn flow_run_cache_key_folds_z3_identity_only_in_z3_mode() {
        let z3_a = ResolvedZ3 {
            path: PathBuf::from("/nix/store/aaaa-z3/bin/z3"),
            version: "Z3 version 4.13.0 - 64 bit".to_owned(),
        };
        let z3_b = ResolvedZ3 {
            path: PathBuf::from("/nix/store/bbbb-z3/bin/z3"),
            version: "Z3 version 4.13.0 - 64 bit".to_owned(),
        };
        let z3_c = ResolvedZ3 {
            path: z3_a.path.clone(),
            version: "Z3 version 4.14.1 - 64 bit".to_owned(),
        };
        let z3_a_copy = z3_a.clone();
        let base = FlowRunKeyInputs {
            spec_digest: digest_bytes(b"spec"),
            fallback_grammar_digest: None,
            inputs_digest: digest_bytes(b"inputs"),
            max_polls: Some(10),
            max_depth: None,
            memory_mb: None,
            track_coverage: true,
            smt_mode: SmtMode::Disabled,
            z3: None,
            external_hooks: None,
            engine_version: "engine",
        };
        let disabled = |z3| flow_run_cache_key(&FlowRunKeyInputs { z3, ..base });
        assert_eq!(disabled(Some(&z3_a)), disabled(Some(&z3_b)));
        assert_eq!(disabled(None), disabled(Some(&z3_a)));

        let z3_mode = SmtMode::Z3 {
            rlimit: 1_000,
            timeout_ms: Some(50),
        };
        let solving = |z3| {
            flow_run_cache_key(&FlowRunKeyInputs {
                smt_mode: z3_mode,
                z3,
                ..base
            })
        };
        assert_ne!(solving(Some(&z3_a)), solving(Some(&z3_b)), "z3 path is keyed");
        assert_ne!(solving(Some(&z3_a)), solving(Some(&z3_c)), "z3 version is keyed");
        assert_ne!(solving(None), solving(Some(&z3_a)), "missing z3 is keyed");
        assert_eq!(solving(Some(&z3_a)), solving(Some(&z3_a_copy)));
        assert_ne!(solving(None), disabled(None));
    }

    #[test]
    fn flow_smt_backend_pools_z3_workers_and_fails_closed_without_z3() {
        use kayo_symbolic::native::symbol::DefinitionEpoch;

        let table = Arc::new(SymbolTable::new(DefinitionEpoch::new(7)));
        let z3 = ResolvedZ3 {
            path: PathBuf::from("/nix/store/aaaa-z3/bin/z3"),
            version: "Z3 version 4.13.0 - 64 bit".to_owned(),
        };
        let z3_mode = SmtMode::Z3 {
            rlimit: 1_000,
            timeout_ms: Some(50),
        };

        let disabled = FlowSmtBackend::for_mode(SmtMode::Disabled, Some(&z3), &table, 4)
            .expect("disabled mode never errors");
        assert!(disabled.is_none());

        let missing = FlowSmtBackend::for_mode(z3_mode, None, &table, 4);
        assert!(matches!(missing, Err(CheckError::Symbolic(_))));

        let backend = FlowSmtBackend::for_mode(z3_mode, Some(&z3), &table, 4)
            .expect("z3 backend builds")
            .expect("z3 mode yields a backend");
        assert!(backend.factory.is_pooled());
        assert!(backend.factory.config().solver.is_z3());
        assert_eq!(backend.factory.config().rlimit, 1_000);
        assert_eq!(backend.factory.config().timeout_ms, Some(50));
        assert_eq!(backend.factory.sessions_spawned(), 0);

        let other = Arc::new(SymbolTable::new(DefinitionEpoch::new(8)));
        let rebound = backend.rebind(&other);
        assert!(rebound.factory.is_pooled());
        assert_eq!(rebound.rlimit, backend.rlimit);
    }

    #[test]
    fn flow_engine_identity_requires_persistable_fingerprint() {
        assert_eq!(flow_engine_identity_for(None), None);
        let hex = "0123456789abcdef".repeat(4);
        let identity = flow_engine_identity_for(Some(&hex)).expect("identity");
        assert!(identity.starts_with(&format!("v{FLOW_CACHE_SCHEMA_VERSION}:")));
        assert!(identity.ends_with(&hex));
        assert_eq!(
            flow_engine_identity().is_some(),
            current_exe_digest().is_some()
        );
    }

    #[test]
    fn hash_case_inputs_matches_legacy_layout() {
        let mut inputs = BTreeMap::new();
        inputs.insert("PGM".to_owned(), CaseInput::Inline("one".to_owned()));
        inputs.insert("MODULE".to_owned(), CaseInput::Inline("  M \n".to_owned()));
        inputs.insert("$EXTRA".to_owned(), CaseInput::Inline(String::new()));
        let case = FlowCase {
            id: "c".to_owned(),
            case_path: None,
            inputs,
            ruling: None,
            start_sort: None,
        };

        let mut legacy = blake3::Hasher::new();
        legacy.update(FLOW_INPUTS_DIGEST_DOMAIN);
        for (name, text) in [("$EXTRA", ""), ("MODULE", "  M \n"), ("PGM", "one")] {
            legacy.update(name.as_bytes());
            legacy.update(&[0]);
            legacy.update(&(text.len() as u64).to_le_bytes());
            legacy.update(text.as_bytes());
        }
        let legacy = ContentDigest::from_bytes(*legacy.finalize().as_bytes());

        let loaded = load_case_inputs(&case).expect("load inline inputs");
        assert_eq!(loaded.digest, legacy);
        let names: Vec<&str> = loaded.texts.iter().map(|(k, _)| k.as_str()).collect();
        assert_eq!(names, ["$EXTRA", "MODULE", "PGM"]);
        assert_eq!(loaded.text("MODULE"), Some("  M \n"));
        assert_eq!(loaded.text("DEF"), None);
        assert_ne!(
            hash_case_inputs([("PGM", "one"), ("MODULE", "  M \n"), ("$EXTRA", "")]),
            legacy,
            "layout is order-sensitive; only BTreeMap order reproduces the legacy digest"
        );
        assert_ne!(hash_case_inputs([("PGMo", "ne")]), hash_case_inputs([("PGM", "one")]));
    }

    #[test]
    fn sort_hook_memo_dedups_and_matches_from_case() {
        let def = "[]\nmodule M\n  hooked-sort SortInt{} [hook{}(\"INT.Int\")]\nendmodule []\n";
        let mk = |id: &str, with_def: bool| {
            let mut inputs = BTreeMap::new();
            if with_def {
                inputs.insert("DEF".to_owned(), CaseInput::Inline(def.to_owned()));
                inputs.insert("MODULE".to_owned(), CaseInput::Inline(" M ".to_owned()));
            }
            inputs.insert("PGM".to_owned(), CaseInput::Inline(id.to_owned()));
            FlowCase {
                id: id.to_owned(),
                case_path: None,
                inputs,
                ruling: None,
                start_sort: None,
            }
        };
        let memo = SortHookMemo::default();
        let a = mk("a", true);
        let b = mk("b", true);
        let plain = mk("p", false);
        let hooks_a = memo.get(&load_case_inputs(&a).expect("load a"));
        let hooks_b = memo.get(&load_case_inputs(&b).expect("load b"));
        let hooks_plain = memo.get(&load_case_inputs(&plain).expect("load plain"));
        assert!(Arc::ptr_eq(&hooks_a, &hooks_b), "same DEF/MODULE parses once");
        assert_eq!(*hooks_a, SortHookMap::from_case(&a));
        assert_eq!(*hooks_plain, SortHookMap::from_case(&plain));
        assert_eq!(*hooks_plain, SortHookMap::standard_defaults());
        assert_eq!(
            SortHookMap::from_loaded(&load_case_inputs(&a).expect("load a")),
            SortHookMap::from_case(&a)
        );
    }

    fn write_cache_fixture(root: &Path, cases: usize) -> FlowConfig {
        fs::write(
            root.join("spec.k"),
            r#"module TEST-SYNTAX
  syntax KoreDefinition ::= "def" [symbol(def)]
  syntax KorePattern ::= "zero" [symbol(zero)] | "one" [symbol(one)]
  syntax KoreId ::= "M" [symbol(modM)]
  syntax Answer ::= done(KorePattern) [symbol(done)]
endmodule

module TEST
  imports TEST-SYNTAX
  imports BOOL

  configuration
    <k> $PGM:KorePattern </k>
    <answer> .K </answer>

  rule [r1-zero]:
    <k> zero => .K </k>
    <answer> _ => done(zero) </answer>

  rule [r2-one]:
    <k> one => .K </k>
    <answer> _ => done(one) </answer>
endmodule
"#,
        )
        .expect("write spec");
        for idx in 0..cases {
            let (pgm, answer) = if idx % 2 == 0 { ("zero", "done(zero())") } else { ("one", "done(one())") };
            let dir = root.join(format!("cases/c-{idx:03}"));
            fs::create_dir_all(&dir).expect("mkdir case");
            fs::write(
                dir.join("kore-k.toml"),
                format!("[inputs]\nPGM = \"{pgm}\"\n\n[expect]\nends = [{{ cells = {{ answer = \"{answer}\" }} }}]\n"),
            )
            .expect("write case");
        }
        fs::write(
            root.join("FLOW.toml"),
            "[spec]\nentry = \"spec.k\"\nmain_module = \"TEST\"\nsyntax_module = \"TEST-SYNTAX\"\n\n[[program]]\ncases = \"cases/*/kore-k.toml\"\n",
        )
        .expect("write FLOW.toml");
        FlowConfig::load(&root.join("FLOW.toml")).expect("load flow")
    }

    #[test]
    fn run_flow_gate_disables_cas_without_fingerprint_and_warm_hits_preserve_order() {
        let dir = tempdir().expect("tempdir");
        let flow = write_cache_fixture(dir.path(), 8);
        let compiled = CompiledFlowSpec::compile(&flow, &NULL_TELEMETRY).expect("compile");
        let store = CasStore::open(dir.path().join("cas")).expect("open cas");
        let namespace_dir = store
            .ref_path(FLOW_CACHE_NAMESPACE, &digest_bytes(b"probe"))
            .expect("ref path")
            .parent()
            .and_then(Path::parent)
            .expect("namespace dir")
            .to_path_buf();
        let options = FlowGateOptions {
            max_workers: Some(2),
            ..FlowGateOptions::default()
        };

        let bypassed = run_flow_gate_with_identity(&flow, &compiled, Some(&store), &options, None)
            .expect("bypassed run");
        assert_eq!(bypassed.cache_bypass.as_deref(), Some("ephemeral-toolchain"));
        assert_eq!((bypassed.cache_hits, bypassed.cache_misses), (0, 8));
        assert!(!namespace_dir.exists(), "no refs may be written without a fingerprint");

        let no_store = run_flow_gate_with_identity(&flow, &compiled, None, &options, None)
            .expect("storeless run");
        assert_eq!(no_store.cache_bypass, None);

        let identity = Some(format!("v{FLOW_CACHE_SCHEMA_VERSION}:test:{}", "ab".repeat(32)));
        let cold = run_flow_gate_with_identity(&flow, &compiled, Some(&store), &options, identity.clone())
            .expect("cold run");
        assert_eq!(cold.cache_bypass, None);
        assert_eq!((cold.cache_hits, cold.cache_misses), (0, 8));
        assert!(namespace_dir.exists());
        assert_eq!(cold.holds, 8);

        let warm = run_flow_gate_with_identity(&flow, &compiled, Some(&store), &options, identity)
            .expect("warm run");
        assert_eq!((warm.cache_hits, warm.cache_misses), (8, 0));
        let ids = |r: &FlowGateReport| r.cases.iter().map(|c| c.id.clone()).collect::<Vec<_>>();
        assert_eq!(ids(&warm), ids(&cold));
        assert_eq!(ids(&bypassed), ids(&cold));
        assert!(warm.cases.iter().all(|c| c.cached));
        assert_eq!(warm.holds, cold.holds);
        for (w, c) in warm.cases.iter().zip(&cold.cases) {
            assert_eq!(w.answer, c.answer);
            assert_eq!(w.determination, c.determination);
        }
    }

    fn plain_outcome(id: &str, waiver_lapsed: bool) -> CaseGateOutcome {
        CaseGateOutcome {
            id: id.to_owned(),
            subject: Subject::Specification,
            determination: Determination::Holds,
            waived: false,
            waiver_lapsed,
            answer_kind: AnswerKind::Finals,
            answer: None,
            answer_kore: None,
            answer_expect: None,
            k_cell_empty: true,
            steps: 1,
            polls: 1,
            stop_reason: StopReason::Finished,
            stop_detail: None,
            hit_rules: Vec::new(),
            consulted_buckets: Vec::new(),
            poll_profile: None,
            difference: None,
            cached: false,
        }
    }

    const UNRULED_CASE_FLOW: &str = r#"
[spec]
entry = "spec.k"
main_module = "M"

[[program]]
cases = "cases/*/kore-k.toml"
"#;

    #[test]
    fn case_document_without_ruling_fails_to_load_unless_opted_out() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::create_dir_all(root.join("cases/c1")).expect("mkdir c1");
        fs::write(root.join("cases/c1/kore-k.toml"), "[inputs]\nPGM = \"p1\"\n")
            .expect("write c1");

        let flow_path = root.join("FLOW.toml");
        fs::write(&flow_path, UNRULED_CASE_FLOW).expect("write flow");
        let err = FlowConfig::load(&flow_path).expect_err("an unruled case document must not load");
        let text = err.to_string();
        assert!(text.contains("cases/c1/kore-k.toml"), "unexpected error: {text}");
        assert!(text.contains("hold vacuously"), "unexpected error: {text}");

        fs::write(&flow_path, format!("{UNRULED_CASE_FLOW}unruled = true\n"))
            .expect("write opted-out flow");
        let flow = FlowConfig::load(&flow_path).expect("explicit `unruled = true` loads");
        assert_eq!(flow.cases.len(), 1);
        assert!(flow.cases[0].ruling.is_none());
    }

    #[derive(Clone, Copy)]
    struct ScriptedSmt {
        fail_assert: bool,
        answer: SmtSatResult,
    }

    impl SmtSolverSession for ScriptedSmt {
        fn push(&mut self) -> Result<(), kayo_symbolic::SymbolicError> {
            Ok(())
        }

        fn pop(&mut self) -> Result<(), kayo_symbolic::SymbolicError> {
            Ok(())
        }

        fn assert_formula(
            &mut self,
            _formula: &kayo_symbolic::native::Predicate,
        ) -> Result<(), kayo_symbolic::SymbolicError> {
            if self.fail_assert {
                Err(kayo_symbolic::SymbolicError::Engine("broken pipe".to_owned()))
            } else {
                Ok(())
            }
        }

        fn check_sat(&mut self) -> Result<SmtSatResult, kayo_symbolic::SymbolicError> {
            Ok(self.answer)
        }
    }

    impl SmtSolverFactory for ScriptedSmt {
        fn new_scoped_session(
            &self,
            _rlimit: u32,
        ) -> Result<Box<dyn SmtSolverSession>, kayo_symbolic::SymbolicError> {
            Ok(Box::new(*self))
        }
    }

    fn probe_trips(script: ScriptedSmt) -> bool {
        let tripped = Arc::new(AtomicBool::new(false));
        let probe = NondeterminismProbe {
            inner: script,
            tripped: Arc::clone(&tripped),
        };
        let mut session = probe.new_scoped_session(1).expect("session");
        session.push().expect("push");
        let _ = session.assert_formula(&kayo_symbolic::native::Predicate::truth());
        let _ = session.check_sat();
        session.pop().expect("pop");
        tripped.load(Ordering::Relaxed)
    }

    #[test]
    fn nondeterminism_probe_trips_on_any_session_error_and_load_dependent_answers() {
        use kayo_symbolic::native::smt::UnknownReason;
        let ok = |answer| ScriptedSmt {
            fail_assert: false,
            answer,
        };
        assert!(!probe_trips(ok(SmtSatResult::Sat)));
        assert!(!probe_trips(ok(SmtSatResult::Unsat)));
        assert!(!probe_trips(ok(SmtSatResult::Unknown(UnknownReason::ResourceLimit))));
        assert!(probe_trips(ok(SmtSatResult::Unknown(UnknownReason::Timeout))));
        assert!(probe_trips(ok(SmtSatResult::Unknown(UnknownReason::Unspecified))));
        assert!(probe_trips(ScriptedSmt {
            fail_assert: true,
            answer: SmtSatResult::Sat,
        }));
    }

    #[test]
    fn only_host_independent_stops_are_persisted() {
        let table = [
            (StopReason::Finished, true),
            (StopReason::StepLimit, true),
            (StopReason::PollLimit, false),
            (StopReason::DeadlineExceeded, false),
            (StopReason::OpenReading, false),
            (StopReason::HostRefused, false),
            (StopReason::MemoryLimit, false),
            (StopReason::Incomplete, false),
        ];
        for (stop, persist) in table {
            assert_eq!(is_persistable_stop(stop), persist, "{stop:?}");
        }
    }

    #[test]
    fn rejected_baseline_never_licenses_a_kill() {
        let owed = BTreeSet::new();
        let ruled = BTreeMap::new();
        let hooks = SortHookMap::empty();
        let ruling = Ruling {
            ends: vec![RulingEnd {
                cells: BTreeMap::from([(
                    "answer".to_owned(),
                    parse_ruling_pattern("done(good())").expect("ruling"),
                )]),
                requires: None,
            }],
        };
        let good = parse_ground_answer("done(good())").expect("good");
        let bad = parse_ground_answer("done(bad())").expect("bad");
        let other = parse_ground_answer("done(other())").expect("other");
        let classify = |baseline: &AnswerTerm,
                        determination: Determination,
                        mutant: &AnswerTerm,
                        mutant_k_empty: bool| {
            classify_mutant_kill_with_context(&MutantKillContext {
                case_id: "case",
                baseline_answer: Some(baseline),
                baseline_kind: baseline.answer_kind(),
                baseline_stop: StopReason::Finished,
                baseline_determination: determination,
                baseline_holds_unwaived: determination == Determination::Holds,
                mutant_answer: Some(mutant),
                mutant_k_empty,
                mutant_stop: StopReason::Finished,
                mutant_hit_ruled_bound: false,
                ruling: Some(&ruling),
                boundary: Some(BoundaryStatus::Inside),
                waiver: None,
                owed: &owed,
                ruled: &ruled,
                sort_hooks: &hooks,
            })
        };

        assert_eq!(
            classify(&bad, Determination::DoesNotHold, &other, true),
            KillClass::Survived
        );
        assert_eq!(
            classify(&bad, Determination::DoesNotHold, &other, false),
            KillClass::Survived,
            "a stuck mutant against a rejected baseline proves nothing"
        );
        assert_eq!(
            classify(&bad, Determination::DoesNotHold, &good, true),
            KillClass::Survived
        );
        assert!(classify(&good, Determination::Holds, &other, true).is_kill());
    }

    #[test]
    fn cases_missing_from_baseline_lists_unjudged_cases_sorted() {
        let dir = tempdir().expect("tempdir");
        let program = |id: &str| {
            format!(
                "[[program]]\nid = \"{id}\"\ntext = \"start\"\nexpect = {{ ends = [{{ cells = {{ answer = \"done(good())\" }} }}] }}\n"
            )
        };
        let manifest = format!(
            "[spec]\nentry = \"spec.k\"\nmain_module = \"M\"\n\n{}\n{}\n{}",
            program("case-b"),
            program("case-c"),
            program("case-a")
        );
        let flow = FlowConfig::from_toml_str(&manifest, dir.path()).expect("parse flow");
        let judged = plain_outcome("case-b", false);
        let partial: FxHashMap<&str, &CaseGateOutcome> =
            std::iter::once(("case-b", &judged)).collect();
        assert_eq!(
            cases_missing_from_baseline(&flow, &partial),
            vec!["case-a".to_owned(), "case-c".to_owned()]
        );

        let all = [
            plain_outcome("case-a", false),
            plain_outcome("case-b", false),
            plain_outcome("case-c", false),
        ];
        let complete: FxHashMap<&str, &CaseGateOutcome> =
            all.iter().map(|case| (case.id.as_str(), case)).collect();
        assert!(cases_missing_from_baseline(&flow, &complete).is_empty());
    }

    #[test]
    fn expectation_waiver_without_reaches_is_rejected() {
        let dir = tempdir().expect("tempdir");
        let manifest = r#"
[spec]
entry = "spec.k"
main_module = "M"

[[waiver]]
check = "expectation"
program = "cases/c1/kore-k.toml"
cites = "example:ruling-1"
ticket = "SPEC-X"
reason = "no reaches"
"#;
        let err = FlowConfig::from_toml_str(manifest, dir.path())
            .expect_err("expectation waiver without reaches");
        assert!(err.to_string().contains("no `reaches`"), "unexpected error: {err}");
    }

    #[test]
    fn malformed_same_theory_rows_are_rejected() {
        let dir = tempdir().expect("tempdir");
        let rows = [
            ("program = \"a\"\n", "only one side"),
            ("same_theory_as = \"b\"\n", "only one side"),
            ("programs = [\"a\"]\n", "not exactly 2"),
            ("programs = [\"a\", \"b\", \"c\"]\n", "not exactly 2"),
            ("relation = \"reorder\"\n", "no cases named"),
            (
                "program = \"a\"\nsame_theory_as = \"b\"\nprograms = [\"a\", \"b\"]\n",
                "mixes",
            ),
            ("program = \"a\"\nleft = \"a\"\nright = \"b\"\n", "both `program` and `left`"),
            ("left = \"a\"\nright = \"a\"\n", "with itself"),
        ];
        for (row, needle) in rows {
            let manifest =
                format!("[spec]\nentry = \"spec.k\"\nmain_module = \"M\"\n\n[[same_theory]]\n{row}");
            let err = FlowConfig::from_toml_str(&manifest, dir.path())
                .expect_err("malformed same_theory row");
            let text = err.to_string();
            assert!(text.contains("row 1"), "{row:?}: {text}");
            assert!(text.contains(needle), "{row:?}: {text}");
        }
    }

    fn reject_every_answer(answer: &AnswerTerm) -> Option<String> {
        (answer.answer_kind() == AnswerKind::Finals).then(|| "malformed".to_owned())
    }

    #[test]
    fn answer_shape_difference_applies_only_to_finished_finals() {
        let check = AnswerShapeCheck::new("test-shape", reject_every_answer);
        let done = parse_ground_answer("done(good())").expect("done");
        let ticket =
            parse_ground_answer(r#"unsupported(#token("\"T\"","String"))"#).expect("ticket");
        assert_eq!(answer_shape_difference(None, StopReason::Finished, Some(&done)), None);
        assert_eq!(
            answer_shape_difference(Some(check), StopReason::PollLimit, Some(&done)),
            None
        );
        assert_eq!(
            answer_shape_difference(Some(check), StopReason::Finished, Some(&ticket)),
            None
        );
        assert_eq!(answer_shape_difference(Some(check), StopReason::Finished, None), None);
        let diff = answer_shape_difference(Some(check), StopReason::Finished, Some(&done))
            .expect("shape difference");
        assert_eq!(diff.reason, "test-shape: malformed");
        assert_eq!(diff.actual, done.to_expect_cell());
        assert_eq!(check, AnswerShapeCheck::new("test-shape", |_| None));
        assert_ne!(check, AnswerShapeCheck::new("other-shape", reject_every_answer));
    }

    #[test]
    fn gate_fails_a_wildcard_end_whose_answer_violates_the_shape_check() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::write(
            root.join("spec.k"),
            r#"
module SPEC-SYNTAX
  syntax KoreDefinition ::= "def" [symbol(def)]
  syntax KorePattern ::= "start" [symbol(start)]
                       | "good" [symbol(good)]
  syntax KoreId ::= "M" [symbol(M)]
  syntax Answer ::= done(KorePattern) [symbol(done)]
endmodule

module SPEC
  imports SPEC-SYNTAX
  configuration <T> <k> $PGM:KorePattern </k> <answer> .K </answer> </T>
  rule [step-good]: <k> start => .K </k> <answer> _ => done(good) </answer>
endmodule
"#,
        )
        .expect("write spec.k");
        let flow_toml = r#"
[spec]
entry = "spec.k"
main_module = "SPEC"
syntax_module = "SPEC-SYNTAX"

[budget]
baseline_max_polls = 10000

[[program]]
id = "case-wildcard"
text = "start"
expect = { ends = [{ cells = { answer = "done(_)" } }] }
"#;
        let flow = FlowConfig::from_toml_str(flow_toml, root).expect("parse flow");
        let compiled = CompiledFlowSpec::compile(&flow, &NULL_TELEMETRY).expect("compile");
        let options = FlowGateOptions {
            max_workers: Some(1),
            ..FlowGateOptions::default()
        };

        let unchecked = run_flow_gate(&flow, &compiled, None, &options).expect("unchecked run");
        assert_eq!((unchecked.holds, unchecked.does_not_hold), (1, 0));

        let checked_flow =
            flow.with_answer_shape(AnswerShapeCheck::new("test-shape", reject_every_answer));
        let checked =
            run_flow_gate(&checked_flow, &compiled, None, &options).expect("checked run");
        assert_eq!((checked.holds, checked.does_not_hold), (0, 1));
        assert_eq!(
            checked.cases[0].difference.as_ref().map(|d| d.reason.as_str()),
            Some("test-shape: malformed")
        );
        assert!(!checked.passed());
    }

    #[derive(Default)]
    struct CasRecorder(Mutex<Vec<Option<PathBuf>>>);

    impl FlowDerivationProvider for CasRecorder {
        fn derive_boundary_ledger(
            &self,
            _corpus_root: &Path,
            request: &FlowBoundaryRequest,
        ) -> Result<DerivedBoundaryLedger, CheckError> {
            self.0.lock().expect("recorder").push(request.cas_dir.clone());
            Ok(DerivedBoundaryLedger {
                entries: BTreeMap::new(),
                owed: BTreeSet::new(),
                ruled: BTreeMap::new(),
            })
        }

        fn prepare_end_deriver(
            &self,
            _corpus_root: &Path,
            _boundary: &BTreeMap<String, BoundaryStatus>,
            _inadmissible_ticket: Option<&str>,
        ) -> Result<Box<dyn EndSourceDeriver>, CheckError> {
            Err(CheckError::Serialization("no end sources in this fixture".to_owned()))
        }
    }

    #[test]
    fn disabled_cache_never_falls_back_to_a_repository_cas() {
        let dir = tempdir().expect("tempdir");
        let root = dir.path();
        fs::create_dir_all(root.join(".kayo")).expect("mkdir .kayo");
        let declared = "[spec]\nentry = \"spec.k\"\nmain_module = \"M\"\n\n[boundary]\nderived = true\ncas_dir = \"declared\"\n";
        let undeclared = "[spec]\nentry = \"spec.k\"\nmain_module = \"M\"\n\n[boundary]\nderived = true\n";
        let explicit = root.join("explicit");

        let recorded = |manifest: &str, cache: Option<&CacheMode>| {
            let recorder = CasRecorder::default();
            let loaded = match cache {
                Some(mode) => {
                    FlowConfig::from_toml_str_with_cache(manifest, root, mode, Some(&recorder))
                }
                None => {
                    FlowConfig::from_toml_str_with_provider(manifest, root, None, Some(&recorder))
                }
            };
            loaded.expect("load flow");
            let mut seen = recorder.0.into_inner().expect("recorder");
            assert_eq!(seen.len(), 1);
            seen.pop().expect("one request")
        };

        assert_eq!(recorded(declared, Some(&CacheMode::Disabled)), None);
        assert_eq!(recorded(undeclared, Some(&CacheMode::Disabled)), None);
        assert_eq!(
            recorded(declared, Some(&CacheMode::Dir(explicit.clone()))),
            Some(explicit.clone())
        );
        assert_eq!(recorded(declared, None), Some(root.join("declared")));
        assert_eq!(recorded(undeclared, None), Some(root.join(".kayo")));
    }

    #[test]
    fn lapsed_expectation_waiver_fails_the_ledger() {
        let report = |cases: Vec<CaseGateOutcome>| FlowGateReport {
            spec_digest: digest_bytes(b"spec"),
            workers_used: 1,
            total: cases.len(),
            holds: cases.len(),
            waived: 0,
            does_not_hold: 0,
            inconclusive: 0,
            cache_hits: 0,
            cache_misses: cases.len(),
            cache_bypass: None,
            cases,
            same_theory_findings: Vec::new(),
        };
        let clean = report(vec![plain_outcome("c1", false), plain_outcome("c2", false)]);
        assert!(clean.lapsed_waivers().is_empty());
        assert!(clean.passed());

        let lapsed = report(vec![plain_outcome("c1", false), plain_outcome("c2", true)]);
        assert_eq!(lapsed.lapsed_waivers(), vec!["c2"]);
        assert!(!lapsed.passed());
        let ledger = lapsed.verify_ledger();
        let obligation = ledger
            .obligations
            .iter()
            .find(|o| o.name == "waiver-lapsed")
            .expect("waiver-lapsed obligation");
        assert_eq!(obligation.determination, Determination::DoesNotHold);
        assert!(obligation.detail.as_deref().is_some_and(|d| d.contains("c2")));
    }
}

//! Typed evidence for declared obligations and the ledger that makes silent drops impossible.
//!
//! Every obligation the inputs declare is registered with [`ObligationLedger::declare`] before
//! any executor runs, and each resolves to exactly one [`Evidence`]. [`ObligationLedger::seal`]
//! turns an obligation that was never recorded into
//! [`Evidence::ToolError`]`(`[`ToolErrorKind::Unrecorded`]`)`, so a skipped `continue` fails the
//! gate instead of vanishing.

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

use crate::{Determination, ObligationOutcome, VerdictKind, VerifyLedger, gate_passed};

/// Stable identifier of a declared obligation.
pub type ObligationId = String;

/// A value that grades into a [`VerdictKind`].
pub trait Judged {
    /// Returns the verdict of this value.
    fn verdict_kind(&self) -> VerdictKind;
}

impl Judged for VerdictKind {
    fn verdict_kind(&self) -> VerdictKind {
        *self
    }
}

impl Judged for Determination {
    fn verdict_kind(&self) -> VerdictKind {
        match self {
            Self::Holds => VerdictKind::Pass,
            Self::DoesNotHold => VerdictKind::Fail,
            Self::Inconclusive => VerdictKind::Inconclusive,
        }
    }
}

/// What is known about one declared obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Evidence<T> {
    /// The executor ran to a result.
    Ran(T),
    /// No execution was attempted.
    NotRun(NotRunCause),
    /// Execution was attempted and the harness, tool, or host failed, or nothing was recorded.
    ToolError(ToolErrorKind),
}

impl<T> Evidence<T> {
    /// Returns the result when the executor ran.
    #[must_use]
    pub const fn ran(&self) -> Option<&T> {
        match self {
            Self::Ran(value) => Some(value),
            Self::NotRun(_) | Self::ToolError(_) => None,
        }
    }

    /// Maps the result of a run, keeping every other variant.
    #[must_use]
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> Evidence<U> {
        match self {
            Self::Ran(value) => Evidence::Ran(f(value)),
            Self::NotRun(cause) => Evidence::NotRun(cause),
            Self::ToolError(kind) => Evidence::ToolError(kind),
        }
    }
}

impl<T: Judged> Evidence<T> {
    /// Grades this evidence fail-closed:
    /// - `Ran(v)` grades as `v`;
    /// - `NotRun(UnsupportedByLeg)` is [`VerdictKind::Waived`] (outside the leg's domain);
    /// - every other `NotRun` is [`VerdictKind::NotEvaluated`], which never satisfies a gate;
    /// - `ToolError(_)` is [`VerdictKind::ToolError`].
    #[must_use]
    pub fn verdict(&self) -> VerdictKind {
        match self {
            Self::Ran(value) => value.verdict_kind(),
            Self::NotRun(NotRunCause::UnsupportedByLeg) => VerdictKind::Waived,
            Self::NotRun(
                NotRunCause::DisabledByFlag | NotRunCause::MissingTool(_) | NotRunCause::FilteredOut,
            ) => VerdictKind::NotEvaluated,
            Self::ToolError(_) => VerdictKind::ToolError,
        }
    }
}

/// Why an obligation was not run.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NotRunCause {
    /// A command-line flag disabled the axis (for example `--no-mutations`).
    DisabledByFlag,
    /// The subject is outside the leg's domain.
    UnsupportedByLeg,
    /// A required executable is absent.
    MissingTool(String),
    /// A user filter deselected the obligation.
    FilteredOut,
}

impl fmt::Display for NotRunCause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DisabledByFlag => f.write_str("disabled by flag"),
            Self::UnsupportedByLeg => f.write_str("unsupported by leg"),
            Self::MissingTool(tool) => write!(f, "missing tool `{tool}`"),
            Self::FilteredOut => f.write_str("filtered out"),
        }
    }
}

/// How an attempted execution failed.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ToolErrorKind {
    /// Reading inputs or writing outputs failed.
    Io(String),
    /// A tool's output, or an input file, could not be parsed.
    Parse(String),
    /// A tool or the host crashed, timed out, or violated its protocol.
    Crash(String),
    /// The obligation was declared but no evidence was ever recorded.
    Unrecorded,
    /// A manifest or catalog entry is malformed.
    MalformedManifest(String),
}

impl fmt::Display for ToolErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(detail) => write!(f, "I/O error: {detail}"),
            Self::Parse(detail) => write!(f, "parse error: {detail}"),
            Self::Crash(detail) => write!(f, "crash: {detail}"),
            Self::Unrecorded => f.write_str("declared obligation was never recorded"),
            Self::MalformedManifest(detail) => write!(f, "malformed manifest: {detail}"),
        }
    }
}

/// Unified mutant classification shared by the K-side and lang-side mutation gates.
///
/// Only [`Self::Killed`] and a pinned [`Self::StaticRefused`] count as kills.
/// [`Self::NonViable`] is a catalog error and is excluded from the score denominator.
/// The legacy semantic classes of [`crate::KillClass`] convert with [`From`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KillClass {
    /// A valid witness distinguished the mutant from the baseline.
    Killed,
    /// No judged case or determinacy pair distinguished the mutant.
    Survived,
    /// The checker refused the mutant with `code`; a kill only when the code is `pinned` by the
    /// mutation catalog or a compiler case.
    StaticRefused {
        /// Refusal code.
        code: String,
        /// Whether the catalog pins this refusal code for the mutant.
        pinned: bool,
    },
    /// The mutant exhausted a host budget while the baseline finished; never a kill.
    BudgetExceeded(String),
    /// The patched source does not lex or parse, or the patch is a no-op: a catalog error.
    NonViable(String),
    /// Undecided: tool error, not run, or baseline incomplete.
    Inconclusive(String),
}

impl KillClass {
    /// Returns the stable kebab-case code used in reports.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::Killed => "killed",
            Self::Survived => "survived",
            Self::StaticRefused { .. } => "static-refused",
            Self::BudgetExceeded(_) => "budget-exceeded",
            Self::NonViable(_) => "non-viable",
            Self::Inconclusive(_) => "inconclusive",
        }
    }

    /// Returns `true` only for [`Self::Killed`] and a pinned [`Self::StaticRefused`].
    #[must_use]
    pub const fn is_kill(&self) -> bool {
        matches!(
            self,
            Self::Killed | Self::StaticRefused { pinned: true, .. }
        )
    }

    /// Returns `true` for [`Self::NonViable`], which must be reported as a catalog error.
    #[must_use]
    pub const fn is_catalog_error(&self) -> bool {
        matches!(self, Self::NonViable(_))
    }

    /// Returns `true` when the mutant counts toward the mutation score denominator.
    #[must_use]
    pub const fn counts_in_score(&self) -> bool {
        !self.is_catalog_error()
    }
}

impl Judged for KillClass {
    /// Grades the obligation "this mutant is killed": kills pass, survivors fail, a catalog
    /// error is a tool error, and everything else is inconclusive.
    fn verdict_kind(&self) -> VerdictKind {
        match self {
            Self::Killed | Self::StaticRefused { pinned: true, .. } => VerdictKind::Pass,
            Self::Survived => VerdictKind::Fail,
            Self::NonViable(_) => VerdictKind::ToolError,
            Self::StaticRefused { pinned: false, .. }
            | Self::BudgetExceeded(_)
            | Self::Inconclusive(_) => VerdictKind::Inconclusive,
        }
    }
}

impl fmt::Display for KillClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Killed | Self::Survived => f.write_str(self.code()),
            Self::StaticRefused { code, pinned } => {
                let pin = if *pinned { "pinned" } else { "unpinned" };
                write!(f, "static-refused:{code} ({pin})")
            }
            Self::BudgetExceeded(detail)
            | Self::NonViable(detail)
            | Self::Inconclusive(detail) => write!(f, "{}: {detail}", self.code()),
        }
    }
}

impl From<crate::KillClass> for KillClass {
    fn from(legacy: crate::KillClass) -> Self {
        match legacy {
            crate::KillClass::Survived => Self::Survived,
            crate::KillClass::Inconclusive => Self::Inconclusive(legacy.code().to_owned()),
            crate::KillClass::StuckLeaf
            | crate::KillClass::ValueDiff
            | crate::KillClass::Conditioned
            | crate::KillClass::Residual
            | crate::KillClass::Determinacy
            | crate::KillClass::PollLimit => Self::Killed,
        }
    }
}

/// Whether an obligation gates.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Requirement {
    /// The gate passes only if this obligation's verdict satisfies it.
    #[default]
    Hard,
    /// Reported, never gating.
    Advisory,
}

/// Misuse of an [`ObligationLedger`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LedgerError {
    /// Evidence was recorded for an id that was never declared.
    Undeclared(ObligationId),
    /// Evidence was recorded twice for the same id; the first record is kept.
    AlreadyRecorded(ObligationId),
}

impl fmt::Display for LedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undeclared(id) => write!(f, "evidence recorded for undeclared obligation `{id}`"),
            Self::AlreadyRecorded(id) => write!(f, "evidence recorded twice for obligation `{id}`"),
        }
    }
}

impl std::error::Error for LedgerError {}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Pending<T> {
    requirement: Requirement,
    evidence: Option<Evidence<T>>,
}

/// Open ledger: obligations are declared up front, then recorded once each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationLedger<T> {
    entries: BTreeMap<ObligationId, Pending<T>>,
}

impl<T> Default for ObligationLedger<T> {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }
}

impl<T> ObligationLedger<T> {
    /// Creates an empty ledger.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Declares a [`Requirement::Hard`] obligation; returns `false` if `id` was already declared.
    pub fn declare(&mut self, id: impl Into<ObligationId>) -> bool {
        self.declare_with(id, Requirement::Hard)
    }

    /// Declares an obligation with an explicit requirement; returns `false` (and keeps the
    /// stronger of the two requirements) if `id` was already declared.
    pub fn declare_with(&mut self, id: impl Into<ObligationId>, requirement: Requirement) -> bool {
        match self.entries.entry(id.into()) {
            std::collections::btree_map::Entry::Occupied(mut slot) => {
                let pending = slot.get_mut();
                pending.requirement = pending.requirement.min(requirement);
                false
            }
            std::collections::btree_map::Entry::Vacant(slot) => {
                slot.insert(Pending {
                    requirement,
                    evidence: None,
                });
                true
            }
        }
    }

    /// Records the evidence of a declared obligation.
    ///
    /// # Errors
    /// Returns [`LedgerError::Undeclared`] when `id` was never declared, or
    /// [`LedgerError::AlreadyRecorded`] when it already has evidence (the first record is kept).
    pub fn record(&mut self, id: &str, evidence: Evidence<T>) -> Result<(), LedgerError> {
        let pending = self
            .entries
            .get_mut(id)
            .ok_or_else(|| LedgerError::Undeclared(id.to_owned()))?;
        if pending.evidence.is_some() {
            return Err(LedgerError::AlreadyRecorded(id.to_owned()));
        }
        pending.evidence = Some(evidence);
        Ok(())
    }

    /// Returns `true` when `id` was declared.
    #[must_use]
    pub fn is_declared(&self, id: &str) -> bool {
        self.entries.contains_key(id)
    }

    /// Returns the declared obligations that have no evidence yet, in id order.
    pub fn unrecorded(&self) -> impl Iterator<Item = &str> {
        self.entries
            .iter()
            .filter(|(_, pending)| pending.evidence.is_none())
            .map(|(id, _)| id.as_str())
    }

    /// Returns the number of declared obligations.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when nothing was declared.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Closes the ledger; every unrecorded obligation becomes
    /// [`Evidence::ToolError`]`(`[`ToolErrorKind::Unrecorded`]`)`.
    #[must_use]
    pub fn seal(self) -> SealedLedger<T> {
        let entries = self
            .entries
            .into_iter()
            .map(|(id, pending)| {
                let evidence = pending
                    .evidence
                    .unwrap_or(Evidence::ToolError(ToolErrorKind::Unrecorded));
                (id, SealedEntry {
                    requirement: pending.requirement,
                    evidence,
                })
            })
            .collect();
        SealedLedger { entries }
    }
}

/// One obligation of a [`SealedLedger`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SealedEntry<T> {
    /// Whether the obligation gates.
    pub requirement: Requirement,
    /// The recorded (or synthesized `Unrecorded`) evidence.
    pub evidence: Evidence<T>,
}

/// Closed ledger in which every declared obligation has exactly one [`Evidence`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SealedLedger<T> {
    entries: BTreeMap<ObligationId, SealedEntry<T>>,
}

impl<T> SealedLedger<T> {
    /// Returns the entry for `id`.
    #[must_use]
    pub fn get(&self, id: &str) -> Option<&SealedEntry<T>> {
        self.entries.get(id)
    }

    /// Iterates entries in id order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &SealedEntry<T>)> {
        self.entries.iter().map(|(id, entry)| (id.as_str(), entry))
    }

    /// Returns the number of obligations.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no obligation was declared.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the number of obligations whose evidence is [`ToolErrorKind::Unrecorded`].
    #[must_use]
    pub fn unrecorded_count(&self) -> usize {
        self.entries
            .values()
            .filter(|entry| {
                matches!(
                    entry.evidence,
                    Evidence::ToolError(ToolErrorKind::Unrecorded)
                )
            })
            .count()
    }
}

impl<T: Judged> SealedLedger<T> {
    /// Fail-closed gate: at least one [`Requirement::Hard`] obligation (unless `allow_empty`),
    /// and every hard obligation's verdict satisfies the gate.
    #[must_use]
    pub fn gate_ok(&self, allow_empty: bool) -> bool {
        let hard = || {
            self.entries
                .values()
                .filter(|entry| entry.requirement == Requirement::Hard)
        };
        gate_passed(
            hard().count(),
            allow_empty,
            hard().map(|entry| entry.evidence.verdict()),
        )
    }

    /// Meet of the hard obligations' determinations; [`Determination::Inconclusive`] when there
    /// is no hard obligation, so an empty ledger never holds.
    #[must_use]
    pub fn determination(&self) -> Determination {
        Determination::meet_evaluated(
            self.entries
                .values()
                .filter(|entry| entry.requirement == Requirement::Hard)
                .map(|entry| match entry.evidence.verdict() {
                    VerdictKind::NotEvaluated => VerdictKind::Inconclusive,
                    other => other,
                }),
        )
    }

    /// Projects every obligation into an [`ObligationOutcome`] (advisory ones included, with
    /// their detail prefixed `advisory:`).
    #[must_use]
    pub fn obligation_outcomes(&self) -> Vec<ObligationOutcome>
    where
        T: fmt::Debug,
    {
        self.entries
            .iter()
            .map(|(id, entry)| {
                let detail = match &entry.evidence {
                    Evidence::Ran(value) => format!("ran: {value:?}"),
                    Evidence::NotRun(cause) => format!("not run: {cause}"),
                    Evidence::ToolError(kind) => format!("tool error: {kind}"),
                };
                let detail = match entry.requirement {
                    Requirement::Hard => detail,
                    Requirement::Advisory => format!("advisory: {detail}"),
                };
                ObligationOutcome {
                    name: id.clone(),
                    determination: entry.evidence.verdict().to_determination(),
                    detail: Some(detail),
                }
            })
            .collect()
    }

    /// Builds a [`VerifyLedger`] over the hard obligations; advisory obligations are omitted
    /// so they can never change the ledger's determination.
    #[must_use]
    pub fn to_verify_ledger(&self, engine: impl Into<String>) -> VerifyLedger
    where
        T: fmt::Debug,
    {
        let hard = self
            .obligation_outcomes()
            .into_iter()
            .zip(self.entries.values())
            .filter(|(_, entry)| entry.requirement == Requirement::Hard)
            .map(|(outcome, _)| outcome)
            .collect::<Vec<_>>();
        let waived = self
            .entries
            .values()
            .filter(|entry| {
                entry.requirement == Requirement::Hard
                    && entry.evidence.verdict() == VerdictKind::Waived
            })
            .count();
        let mut ledger = VerifyLedger::from_obligations(engine, hard, waived);
        if ledger.total == 0 {
            ledger.determination = Determination::Inconclusive;
        }
        ledger
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evidence_grades_fail_closed() {
        let ran: Evidence<VerdictKind> = Evidence::Ran(VerdictKind::Pass);
        assert_eq!(ran.verdict(), VerdictKind::Pass);
        assert_eq!(
            Evidence::<VerdictKind>::NotRun(NotRunCause::UnsupportedByLeg).verdict(),
            VerdictKind::Waived
        );
        for cause in [
            NotRunCause::DisabledByFlag,
            NotRunCause::MissingTool("z3".into()),
            NotRunCause::FilteredOut,
        ] {
            let verdict = Evidence::<VerdictKind>::NotRun(cause).verdict();
            assert_eq!(verdict, VerdictKind::NotEvaluated);
            assert!(!verdict.satisfies_gate());
        }
        let err = Evidence::<VerdictKind>::ToolError(ToolErrorKind::Crash("sigsegv".into()));
        assert_eq!(err.verdict(), VerdictKind::ToolError);
        assert_eq!(
            Evidence::Ran(Determination::DoesNotHold).verdict(),
            VerdictKind::Fail
        );
        assert_eq!(ran.clone().map(|v| v == VerdictKind::Pass).ran(), Some(&true));
    }

    #[test]
    fn kill_class_counts_only_real_kills() {
        let pinned = KillClass::StaticRefused {
            code: "type-mismatch".into(),
            pinned: true,
        };
        let unpinned = KillClass::StaticRefused {
            code: "type-mismatch".into(),
            pinned: false,
        };
        assert!(KillClass::Killed.is_kill());
        assert!(pinned.is_kill());
        for not_kill in [
            unpinned.clone(),
            KillClass::Survived,
            KillClass::BudgetExceeded("budget:work-steps".into()),
            KillClass::NonViable("parse error".into()),
            KillClass::Inconclusive("timeout".into()),
        ] {
            assert!(!not_kill.is_kill(), "{not_kill}");
            assert!(!not_kill.verdict_kind().satisfies_gate(), "{not_kill}");
        }
        assert!(KillClass::NonViable("no-op".into()).is_catalog_error());
        assert!(!KillClass::NonViable("no-op".into()).counts_in_score());
        assert!(KillClass::Survived.counts_in_score());
        assert_eq!(
            KillClass::NonViable("x".into()).verdict_kind(),
            VerdictKind::ToolError
        );
        assert_eq!(pinned.verdict_kind(), VerdictKind::Pass);
        assert_eq!(unpinned.verdict_kind(), VerdictKind::Inconclusive);
        assert_eq!(KillClass::Survived.verdict_kind(), VerdictKind::Fail);
        assert_eq!(pinned.to_string(), "static-refused:type-mismatch (pinned)");
        assert_eq!(unpinned.code(), "static-refused");
    }

    #[test]
    fn legacy_kill_classes_convert() {
        use crate::KillClass as Legacy;
        for legacy in [
            Legacy::StuckLeaf,
            Legacy::ValueDiff,
            Legacy::Conditioned,
            Legacy::Residual,
            Legacy::Determinacy,
            Legacy::PollLimit,
        ] {
            assert!(legacy.is_kill());
            assert_eq!(KillClass::from(legacy), KillClass::Killed);
        }
        assert_eq!(KillClass::from(Legacy::Survived), KillClass::Survived);
        assert!(matches!(
            KillClass::from(Legacy::Inconclusive),
            KillClass::Inconclusive(_)
        ));
    }

    #[test]
    fn sealing_turns_silent_drops_into_tool_errors() {
        let mut ledger: ObligationLedger<VerdictKind> = ObligationLedger::new();
        assert!(ledger.declare("case:a"));
        assert!(ledger.declare("case:b"));
        assert!(!ledger.declare("case:a"));
        ledger.declare_with("lint:style", Requirement::Advisory);
        assert_eq!(ledger.len(), 3);
        ledger
            .record("case:a", Evidence::Ran(VerdictKind::Pass))
            .expect("declared");
        assert_eq!(
            ledger.record("case:a", Evidence::Ran(VerdictKind::Fail)),
            Err(LedgerError::AlreadyRecorded("case:a".into()))
        );
        assert_eq!(
            ledger.record("case:zzz", Evidence::Ran(VerdictKind::Pass)),
            Err(LedgerError::Undeclared("case:zzz".into()))
        );
        assert_eq!(
            ledger.unrecorded().collect::<Vec<_>>(),
            vec!["case:b", "lint:style"]
        );

        let sealed = ledger.seal();
        assert_eq!(sealed.unrecorded_count(), 2);
        assert_eq!(
            sealed.get("case:b").map(|e| &e.evidence),
            Some(&Evidence::ToolError(ToolErrorKind::Unrecorded))
        );
        assert_eq!(
            sealed.get("case:a").map(|e| &e.evidence),
            Some(&Evidence::Ran(VerdictKind::Pass)),
            "the first record is kept"
        );
        assert!(!sealed.gate_ok(false), "an unrecorded hard obligation fails the gate");
        assert_eq!(sealed.determination(), Determination::Inconclusive);
        let verify = sealed.to_verify_ledger("test");
        assert_eq!(verify.total, 2, "advisory obligations are omitted");
        assert!(!verify.is_clean());
    }

    #[test]
    fn advisory_obligations_never_gate_and_empty_ledgers_fail_closed() {
        let mut ledger: ObligationLedger<VerdictKind> = ObligationLedger::new();
        ledger.declare("case:a");
        ledger.declare_with("lint:style", Requirement::Advisory);
        ledger
            .record("case:a", Evidence::Ran(VerdictKind::Pass))
            .expect("declared");
        let sealed = ledger.seal();
        assert!(sealed.gate_ok(false));
        assert_eq!(sealed.determination(), Determination::Holds);
        assert!(sealed.to_verify_ledger("test").is_clean());
        let outcomes = sealed.obligation_outcomes();
        assert_eq!(outcomes.len(), 2);
        assert!(
            outcomes[1]
                .detail
                .as_deref()
                .is_some_and(|d| d.starts_with("advisory: tool error"))
        );

        let empty: SealedLedger<VerdictKind> = ObligationLedger::new().seal();
        assert!(!empty.gate_ok(false));
        assert!(empty.gate_ok(true));
        assert_eq!(empty.determination(), Determination::Inconclusive);
        assert!(!empty.to_verify_ledger("test").is_clean());
    }

    #[test]
    fn disabled_hard_obligations_fail_and_redeclaring_keeps_the_stronger_requirement() {
        let mut ledger: ObligationLedger<KillClass> = ObligationLedger::new();
        ledger.declare_with("mutant:m1", Requirement::Advisory);
        assert!(!ledger.declare("mutant:m1"));
        ledger.declare("mutant:m2");
        ledger
            .record("mutant:m1", Evidence::NotRun(NotRunCause::DisabledByFlag))
            .expect("declared");
        ledger
            .record("mutant:m2", Evidence::Ran(KillClass::Killed))
            .expect("declared");
        let sealed = ledger.seal();
        assert_eq!(
            sealed.get("mutant:m1").map(|e| e.requirement),
            Some(Requirement::Hard)
        );
        assert!(!sealed.gate_ok(false));
        assert_eq!(sealed.determination(), Determination::Inconclusive);
    }

    #[test]
    fn evidence_roundtrips_through_json() {
        let ev: Evidence<KillClass> = Evidence::Ran(KillClass::StaticRefused {
            code: "x".into(),
            pinned: true,
        });
        let json = serde_json::to_string(&ev).expect("ser");
        assert_eq!(serde_json::from_str::<Evidence<KillClass>>(&json).expect("de"), ev);
        let nr: Evidence<KillClass> = Evidence::NotRun(NotRunCause::MissingTool("z3".into()));
        let json = serde_json::to_string(&nr).expect("ser");
        assert_eq!(json, r#"{"not_run":{"missing_tool":"z3"}}"#);
    }
}

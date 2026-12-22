#![forbid(unsafe_code)]
//! Unified 7-concept verification core (`Determination`, `Subject`, `FlowProjection`, `Relation`,
//! `WaiverKind`, `KillClass`, `Obligation`), fail-closed verdict lattice, and typed `kayo.toml`
//! `[readings]` / `[tickets]` manifest tables shared by `kayo-check` and `kayo-lang-flow`.
//!
//! The [`evidence`] module adds typed per-obligation [`Evidence`], the unified
//! [`evidence::KillClass`], and the [`ObligationLedger`] whose [`ObligationLedger::seal`] turns
//! every unrecorded declared obligation into a tool error.

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

pub mod evidence;

pub use evidence::{
    Evidence, Judged, KillClass as MutantKillClass, LedgerError, NotRunCause, ObligationId,
    ObligationLedger, Requirement, SealedEntry, SealedLedger, ToolErrorKind,
};

/// Determination produced by checking a subject against an expectation (`terminology.toml`).
///
/// Forms a fail-closed meet semilattice:
/// `DoesNotHold` absorbs everything; `Inconclusive` absorbs `Holds`; `Holds` is the identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Determination {
    /// The check holds (the subject satisfies the expectation or an audited waiver).
    Holds,
    /// The check does not hold (real refutation, kill, or mismatch).
    DoesNotHold,
    /// The check could not be decided (budget exhaustion, timeout, or unresolved prerequisite).
    Inconclusive,
}

impl Determination {
    /// Fail-closed lattice meet:
    /// - Any `DoesNotHold` produces `DoesNotHold`.
    /// - Otherwise any `Inconclusive` produces `Inconclusive`.
    /// - Only `Holds` ∧ `Holds` produces `Holds`.
    #[must_use]
    pub const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::DoesNotHold, _) | (_, Self::DoesNotHold) => Self::DoesNotHold,
            (Self::Inconclusive, _) | (_, Self::Inconclusive) => Self::Inconclusive,
            (Self::Holds, Self::Holds) => Self::Holds,
        }
    }

    /// Combines an iterator of determinations using the fail-closed [`Self::meet`] lattice.
    ///
    /// An empty iterator returns [`Self::Holds`].
    #[must_use]
    pub fn meet_all(iter: impl IntoIterator<Item = Self>) -> Self {
        iter.into_iter().fold(Self::Holds, Self::meet)
    }

    /// Aggregates per-leg verdicts, ignoring [`VerdictKind::NotEvaluated`] legs.
    ///
    /// Returns [`Self::Inconclusive`] when no leg was evaluated, so an empty selection never
    /// passes a fail-closed gate.
    #[must_use]
    pub fn meet_evaluated(verdicts: impl IntoIterator<Item = VerdictKind>) -> Self {
        let mut any = false;
        let mut acc = Self::Holds;
        for verdict in verdicts.into_iter().filter(|v| v.is_evaluated()) {
            any = true;
            acc = acc.meet(verdict.to_determination());
        }
        if any { acc } else { Self::Inconclusive }
    }

    /// Returns `true` iff this determination is strictly [`Self::Holds`] (fail-closed gate check).
    #[must_use]
    pub const fn is_holds(self) -> bool {
        matches!(self, Self::Holds)
    }
}

impl fmt::Display for Determination {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Holds => f.write_str("holds"),
            Self::DoesNotHold => f.write_str("does_not_hold"),
            Self::Inconclusive => f.write_str("inconclusive"),
        }
    }
}

/// Fail-closed gate verdict classification shared across `kayo-check` and `kayo-lang-flow`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerdictKind {
    /// Obligation satisfied.
    Pass,
    /// Obligation violated.
    Fail,
    /// Obligation intentionally waived.
    Waived,
    /// Obligation could not be decided (for example budget exhaustion).
    Inconclusive,
    /// Obligation was not evaluated (for example missing leg or skipped run).
    NotEvaluated,
    /// Underlying verifier, solver, or harness tool failed.
    ToolError,
}

impl VerdictKind {
    /// Returns `true` only when this verdict satisfies a fail-closed gate (`Pass` or `Waived`).
    #[must_use]
    pub const fn satisfies_gate(self) -> bool {
        matches!(self, Self::Pass | Self::Waived)
    }

    /// Returns `false` only for [`Self::NotEvaluated`].
    #[must_use]
    pub const fn is_evaluated(self) -> bool {
        !matches!(self, Self::NotEvaluated)
    }

    /// Maps this fine-grained verdict into the 3-valued fail-closed [`Determination`] lattice.
    ///
    /// A [`Self::ToolError`] is never a refutation: it maps to [`Determination::Inconclusive`],
    /// which still fails closed because [`Determination::is_holds`] is `false`.
    #[must_use]
    pub const fn to_determination(self) -> Determination {
        match self {
            Self::Pass | Self::Waived => Determination::Holds,
            Self::Fail => Determination::DoesNotHold,
            Self::Inconclusive | Self::NotEvaluated | Self::ToolError => {
                Determination::Inconclusive
            }
        }
    }
}

/// Per-leg judgment: the leg verdict plus its optional mutation kill classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LegJudgment {
    /// Fine-grained verdict of the leg.
    pub verdict: VerdictKind,
    /// Mutation kill classification, when the leg judged a mutant.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kill_class: Option<KillClass>,
}

impl LegJudgment {
    /// Returns `true` only for a [`VerdictKind::Fail`] verdict with a semantic-kill class.
    #[must_use]
    pub const fn is_kill(self) -> bool {
        matches!(self.verdict, VerdictKind::Fail)
            && matches!(self.kill_class, Some(k) if k.is_kill())
    }

    /// Maps the verdict into the aggregate [`Determination`] lattice.
    #[must_use]
    pub const fn determination(self) -> Determination {
        self.verdict.to_determination()
    }
}

/// Fail-closed mutant outcome lattice: invalid mutants, leg errors, and host crashes NEVER fold
/// into `Killed` or pass.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutantOutcome {
    /// Mutant was genuinely distinguished from the baseline by a valid witness.
    Killed {
        /// Witness identifying the killing case or property.
        witness: String,
    },
    /// Mutant produced outputs indistinguishable from baseline on all evaluated cases.
    Survived,
    /// Mutant patch failed to apply, parse, or elaborate.
    InvalidMutant {
        /// Reason the mutant itself was invalid.
        reason: String,
    },
    /// A backend leg reported an execution or compiler error on the mutant.
    LegError {
        /// Leg error diagnostic.
        reason: String,
    },
    /// The host/harness encountered an infrastructure failure (crash, OOM, timeout, I/O).
    HostError {
        /// Host error diagnostic.
        reason: String,
    },
}

impl MutantOutcome {
    /// Returns `true` ONLY when the mutant was genuinely killed (never on errors or invalid mutants).
    #[must_use]
    pub const fn is_killed(&self) -> bool {
        matches!(self, Self::Killed { .. })
    }
}

/// Shared fail-closed gate predicate: returns `true` ONLY when `obligations > 0` (unless
/// `allow_empty` is explicitly set) and every verdict is [`VerdictKind::Pass`] or
/// [`VerdictKind::Waived`].
#[must_use]
pub fn gate_passed(
    obligations: usize,
    allow_empty: bool,
    verdicts: impl IntoIterator<Item = VerdictKind>,
) -> bool {
    if obligations == 0 && !allow_empty {
        return false;
    }
    verdicts.into_iter().all(VerdictKind::satisfies_gate)
}

/// Subject evaluated on a corpus case (`terminology.toml`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Subject {
    /// The reference specification declared by `[spec]`.
    Specification,
    /// A mutant derived from `[spec]` by a `MUTATIONS.toml` edit.
    Mutant {
        /// Stable mutation identifier.
        id: String,
    },
    /// An external implementation leg.
    Implementation {
        /// Implementation name.
        name: String,
    },
}

/// Projection deriving an observed value from a subject's run result (`terminology.toml`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FlowProjection {
    /// Observes the end cell(s) (for example `answer`) against argued end rulings.
    End {
        /// Projection name.
        name: String,
        /// Cell names compared by this projection.
        compare: Vec<String>,
        /// Optional domain selector.
        domain: Option<String>,
        /// Optional boundary ledger path.
        boundary: Option<String>,
    },
    /// Observes whether the specification accepts (finished) or refuses a text.
    Accepts {
        /// Projection name.
        name: String,
        /// Optional domain selector.
        domain: Option<String>,
    },
    /// Observes a single named cell (`kayo.toml` `kind = "cell"`).
    Cell {
        /// Projection name.
        name: String,
        /// Target cell name.
        target: String,
    },
    /// Classifies an execution outcome into a finite bucket (`kayo.toml` `kind = "classify"`).
    Classify {
        /// Projection name.
        name: String,
        /// Classifier target description.
        target: String,
    },
}

impl FlowProjection {
    /// Returns the projection's declared name.
    #[must_use]
    pub fn name(&self) -> &str {
        match self {
            Self::End { name, .. }
            | Self::Accepts { name, .. }
            | Self::Cell { name, .. }
            | Self::Classify { name, .. } => name,
        }
    }
}

/// Comparison relation applied by a check (`terminology.toml`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Relation {
    /// Exact structural equality over parsed KORE/KAST terms (order-insensitive on sets).
    StructuralEqual,
    /// Membership in an admitted set of ruling ends (with optional side conditions).
    SetMember,
    /// Agreement on answer kind alone (used for non-final `same_theory` comparisons).
    KindOnly,
    /// Boundary-admitted incomplete answer (`unsupported(_)` on outside/unjudged cases).
    BoundaryAdmitted,
    /// Determinacy invariance between two presentations of the same KORE theory.
    SameTheory,
}

/// Scope of a `[[waiver]]` entry (`terminology.toml`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WaiverKind {
    /// Waives a case expectation while recording what the specification currently reaches.
    Expectation,
    /// Waives a surviving or undecided mutation.
    Mutation,
}

/// First-principles K-side mutation kill classification.
///
/// The unified taxonomy shared with the lang side is [`evidence::KillClass`] (re-exported as
/// [`MutantKillClass`]); this type converts into it with [`From`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KillClass {
    /// Stuck leaf: mutant halts with work remaining in `<k>` and an empty/missing `<answer>`.
    StuckLeaf,
    /// Value diff: mutant produces a different answer value/kind (or regresses an owed value to a ticket).
    ValueDiff,
    /// Conditioned: mutant differs on a conditioned final answer.
    Conditioned,
    /// Residual: mutant differs on a residual/unnamed application final.
    Residual,
    /// Determinacy: mutant breaks agreement on a `[[same_theory]]` determinacy pair.
    Determinacy,
    /// Poll/step bound exceeded at an Inside, owed control whose baseline finished unwaived.
    PollLimit,
    /// Mutant survived all judged cases and determinacy pairs.
    Survived,
    /// Mutant was not killed and at least one case was inconclusive (budget/timeout).
    Inconclusive,
}

impl KillClass {
    /// Returns the concise canonical code used in reports.
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::StuckLeaf => "stuck-leaf",
            Self::ValueDiff => "value-diff",
            Self::Conditioned => "conditioned",
            Self::Residual => "residual",
            Self::Determinacy => "determinacy",
            Self::PollLimit => "poll-limit",
            Self::Survived => "survived",
            Self::Inconclusive => "inconclusive",
        }
    }

    /// Returns `true` when this class represents a genuine kill.
    #[must_use]
    pub const fn is_kill(self) -> bool {
        matches!(
            self,
            Self::StuckLeaf
                | Self::ValueDiff
                | Self::Conditioned
                | Self::Residual
                | Self::Determinacy
                | Self::PollLimit
        )
    }
}

impl fmt::Display for KillClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}

/// Boundary classification from `BOUNDARY.toml`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BoundaryStatus {
    /// Program is inside the boundary: owes its recorded end without accepting `unsupported(_)`.
    Inside,
    /// Program is outside the boundary: admits `unsupported(_)` beside non-refusal ends.
    Outside,
    /// Boundary checker left the program unjudged: admits `unsupported(_)` beside non-refusal ends.
    Unjudged,
}

impl BoundaryStatus {
    /// Returns `true` when boundary acceptance admits `unsupported(_)` beside non-refusal ends.
    #[must_use]
    pub const fn admits_unsupported(self) -> bool {
        matches!(self, Self::Outside | Self::Unjudged)
    }
}

/// Reason a case is listed in `RULED.toml`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RuledWhy {
    /// `why = "p3"`: nomodel document beside a `[[p3]]` record.
    P3,
    /// `why = "ticket-value"`: outside/unjudged document with a value-bearing end.
    TicketValue,
    /// Any other tag string.
    Other(String),
}

impl RuledWhy {
    /// Parse an optional `why` tag string from `RULED.toml`.
    #[must_use]
    pub fn from_tag(tag: Option<&str>) -> Self {
        match tag {
            Some("p3") => Self::P3,
            Some("ticket-value") => Self::TicketValue,
            Some(other) => Self::Other(other.to_owned()),
            None => Self::Other(String::new()),
        }
    }
}

/// Corpus or specification obligation checked by a verification gate (`terminology.toml`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Obligation {
    /// Program inside the boundary that owes its argued finals value (`OWED.toml`).
    OwedValue {
        /// Case identifier.
        program: String,
    },
    /// Program judged directly by its ruling document (`RULED.toml`).
    RuledByDocument {
        /// Case identifier.
        program: String,
        /// Tag explaining why it is judged by its document (`p3` or `ticket-value`).
        why: RuledWhy,
    },
    /// Determinacy invariance pair (`[[same_theory]]`).
    SameTheoryPair {
        /// First case identifier.
        left: String,
        /// Second case identifier.
        right: String,
        /// Stated invariance relation (`reorder`, `reprint`, etc.).
        relation: String,
    },
    /// Dense rule sentence index expected to be covered.
    CoverageRule {
        /// Dense sentence index in the compiled workspace.
        sentence_index: u32,
    },
    /// Named specification law or property obligation (Z3 or Lean).
    LawProof {
        /// Law name.
        name: String,
    },
    /// Named mutation expected to be killed.
    MutationKill {
        /// Mutation identifier.
        id: String,
    },
}

/// Outcome of one named verification obligation inside a [`VerifyLedger`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObligationOutcome {
    /// Stable obligation name (e.g. `"baseline"`, `"mutations"`, `"law:foo"`).
    pub name: String,
    /// Fail-closed determination for this obligation.
    pub determination: Determination,
    /// Optional concise human-readable note.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Unified fail-closed verification ledger shared across `kayo check` (`kayo-check`) and
/// `kayo hillclimb --gate` (`kayo-lang-flow`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyLedger {
    /// Engine family that produced this ledger (e.g. `"kore-flow"`, `"kayo-lang-flow"`, `"spec-flow"`).
    pub engine: String,
    /// Overall fail-closed determination computed via [`Determination::meet`].
    pub determination: Determination,
    /// Total checked items.
    pub total: usize,
    /// Number of items that held.
    pub holds: usize,
    /// Number of items that did not hold.
    pub does_not_hold: usize,
    /// Number of inconclusive items.
    pub inconclusive: usize,
    /// Number of waived items.
    pub waived: usize,
    /// Per-obligation breakdown.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub obligations: Vec<ObligationOutcome>,
}

impl VerifyLedger {
    /// Builds a fail-closed [`VerifyLedger`] from named obligation outcomes.
    #[must_use]
    pub fn from_obligations(
        engine: impl Into<String>,
        obligations: Vec<ObligationOutcome>,
        waived: usize,
    ) -> Self {
        let mut holds = 0usize;
        let mut does_not_hold = 0usize;
        let mut inconclusive = 0usize;
        let mut overall = Determination::Holds;
        for ob in &obligations {
            overall = overall.meet(ob.determination);
            match ob.determination {
                Determination::Holds => holds += 1,
                Determination::DoesNotHold => does_not_hold += 1,
                Determination::Inconclusive => inconclusive += 1,
            }
        }
        Self {
            engine: engine.into(),
            determination: overall,
            total: obligations.len(),
            holds,
            does_not_hold,
            inconclusive,
            waived,
            obligations,
        }
    }

    /// Builds a fail-closed [`VerifyLedger`] from aggregate counts and explicit obligations.
    #[must_use]
    pub fn from_counts(
        engine: impl Into<String>,
        holds: usize,
        does_not_hold: usize,
        inconclusive: usize,
        waived: usize,
        obligations: Vec<ObligationOutcome>,
    ) -> Self {
        let mut overall = if does_not_hold > 0 {
            Determination::DoesNotHold
        } else if inconclusive > 0 {
            Determination::Inconclusive
        } else {
            Determination::Holds
        };
        for ob in &obligations {
            overall = overall.meet(ob.determination);
        }
        Self {
            engine: engine.into(),
            determination: overall,
            total: holds + does_not_hold + inconclusive,
            holds,
            does_not_hold,
            inconclusive,
            waived,
            obligations,
        }
    }

    /// Returns `true` iff the ledger strictly holds (`determination == Determination::Holds`).
    #[must_use]
    pub const fn is_clean(&self) -> bool {
        self.determination.is_holds()
    }

    /// Computes a deterministic BLAKE3 hex digest of this ledger.
    #[must_use]
    pub fn digest_hex(&self) -> String {
        let json = serde_json::to_vec(self).unwrap_or_default();
        blake3::hash(&json).to_hex().to_string()
    }
}

/// Typed `kayo.toml` `[readings]` table consolidating standalone `READINGS.toml` files.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadingsManifestTable {
    /// Hypothesis reading rows (`[[readings.hypothesis]]`), matching `READINGS.toml`.
    #[serde(default)]
    pub hypothesis: Vec<ReadingHypothesisEntry>,
    /// Named reading profiles (`[[readings.reading]]`).
    #[serde(default)]
    pub reading: Vec<ReadingEntry>,
    /// Named reading maps keyed by reading ID.
    #[serde(default)]
    pub profiles: BTreeMap<String, Vec<String>>,
}

/// Single hypothesis row inside `[readings]` (`kayo.toml`) or `READINGS.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadingHypothesisEntry {
    /// Hypothesis identifier.
    pub id: String,
    /// Corpus entry identifier.
    pub entry: String,
    /// Reading label.
    pub reading: String,
    /// Catalogue point path.
    pub point: String,
}

/// Single declared reading entry inside `kayo.toml` or `READINGS.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadingEntry {
    /// Reading identifier.
    pub id: String,
    /// Optional KORE readings term override.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kore: Option<String>,
    /// Optional human-readable description.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub description: Option<String>,
}

/// Typed `kayo.toml` `[tickets]` table consolidating standalone `TICKETS.toml` files.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TicketsManifestTable {
    /// Admitted ticket entries (`[[tickets.ticket]]`).
    #[serde(default)]
    pub ticket: Vec<TicketEntry>,
}

/// Single declared ticket entry inside `kayo.toml` or `TICKETS.toml`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TicketEntry {
    /// Stable ticket identifier (`ticket` or `name` alias).
    #[serde(alias = "name")]
    pub ticket: String,
    /// Optional rationale or scope description.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

/// Optional `[readings]` and `[tickets]` tables embedded directly in a `kayo.toml` manifest.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayoVerifyManifestTables {
    /// Optional `[readings]` section.
    #[serde(default)]
    pub readings: Option<ReadingsManifestTable>,
    /// Optional `[tickets]` section.
    #[serde(default)]
    pub tickets: Option<TicketsManifestTable>,
}

impl KayoVerifyManifestTables {
    /// Parses optional `[readings]` and `[tickets]` sections from a `kayo.toml` document,
    /// ignoring unrelated manifest sections (`[package]`, `[hooks]`, `[spec]`, etc.).
    ///
    /// # Errors
    /// Returns a TOML parse error if the document or embedded `[readings]` / `[tickets]` tables
    /// are malformed.
    pub fn parse_from_kayo_toml(source: &str) -> Result<Self, toml::de::Error> {
        toml::from_str(source)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn determination_lattice_is_fail_closed_commutative_and_associative() {
        use Determination::{DoesNotHold, Holds, Inconclusive};
        let all = [Holds, DoesNotHold, Inconclusive];
        for &a in &all {
            for &b in &all {
                assert_eq!(a.meet(b), b.meet(a), "commutativity failed for {a:?}, {b:?}");
                for &c in &all {
                    assert_eq!(
                        a.meet(b).meet(c),
                        a.meet(b.meet(c)),
                        "associativity failed for {a:?}, {b:?}, {c:?}"
                    );
                }
            }
        }
        assert_eq!(Holds.meet(Holds), Holds);
        assert_eq!(Holds.meet(Inconclusive), Inconclusive);
        assert_eq!(Holds.meet(DoesNotHold), DoesNotHold);
        assert_eq!(Inconclusive.meet(DoesNotHold), DoesNotHold);
        assert!(Holds.is_holds());
        assert!(!Inconclusive.is_holds());
        assert!(!DoesNotHold.is_holds());
    }

    #[test]
    fn tool_error_maps_to_inconclusive_never_does_not_hold() {
        assert_eq!(VerdictKind::ToolError.to_determination(), Determination::Inconclusive);
        assert!(!VerdictKind::ToolError.to_determination().is_holds());
        assert!(!VerdictKind::ToolError.satisfies_gate());
        assert_eq!(VerdictKind::Fail.to_determination(), Determination::DoesNotHold);
        assert_eq!(VerdictKind::Waived.to_determination(), Determination::Holds);
    }

    #[test]
    fn meet_evaluated_ignores_not_evaluated() {
        use VerdictKind::{Fail, NotEvaluated, Pass, ToolError, Waived};
        assert_eq!(Determination::meet_evaluated([Pass, NotEvaluated]), Determination::Holds);
        assert_eq!(Determination::meet_evaluated([NotEvaluated]), Determination::Inconclusive);
        assert_eq!(Determination::meet_evaluated([]), Determination::Inconclusive);
        assert_eq!(Determination::meet_evaluated([Pass, ToolError]), Determination::Inconclusive);
        assert_eq!(Determination::meet_evaluated([Fail, ToolError]), Determination::DoesNotHold);
        assert_eq!(Determination::meet_evaluated([Waived, Pass]), Determination::Holds);
    }

    #[test]
    fn tool_error_is_never_a_kill() {
        let tool_error = LegJudgment {
            verdict: VerdictKind::ToolError,
            kill_class: Some(KillClass::ValueDiff),
        };
        assert!(!tool_error.is_kill());
        assert_eq!(tool_error.determination(), Determination::Inconclusive);
        let inconclusive = LegJudgment {
            verdict: VerdictKind::Inconclusive,
            kill_class: Some(KillClass::Inconclusive),
        };
        assert!(!inconclusive.is_kill());
        let survived = LegJudgment {
            verdict: VerdictKind::Fail,
            kill_class: Some(KillClass::Survived),
        };
        assert!(!survived.is_kill());
        let killed = LegJudgment {
            verdict: VerdictKind::Fail,
            kill_class: Some(KillClass::ValueDiff),
        };
        assert!(killed.is_kill());
    }

    #[test]
    fn verify_ledger_fails_closed_on_inconclusive_or_refutation() {
        let clean = VerifyLedger::from_obligations(
            "kayo-lang-flow",
            vec![ObligationOutcome {
                name: "baseline".into(),
                determination: Determination::Holds,
                detail: None,
            }],
            0,
        );
        assert!(clean.is_clean());
        assert_eq!(clean.digest_hex().len(), 64);

        let inc = VerifyLedger::from_obligations(
            "kayo-lang-flow",
            vec![
                ObligationOutcome {
                    name: "baseline".into(),
                    determination: Determination::Holds,
                    detail: None,
                },
                ObligationOutcome {
                    name: "law:soundness".into(),
                    determination: Determination::Inconclusive,
                    detail: Some("z3 timeout".into()),
                },
            ],
            0,
        );
        assert!(!inc.is_clean());
        assert_eq!(inc.determination, Determination::Inconclusive);
    }

    #[test]
    fn parses_typed_readings_and_tickets_from_kayo_toml() {
        let raw = r#"
[package]
name = "demo"
entry = "main.kayo"

[readings]
[[readings.reading]]
id = "strict"
kore = "readings{}()"

[tickets]
[[tickets.ticket]]
name = "unsupported:example"
reason = "tracked in roadmap"
"#;
        let parsed = KayoVerifyManifestTables::parse_from_kayo_toml(raw).expect("parse kayo.toml");
        assert_eq!(parsed.readings.as_ref().expect("readings").reading[0].id, "strict");
        assert_eq!(
            parsed.tickets.as_ref().expect("tickets").ticket[0].ticket,
            "unsupported:example"
        );
    }
}

#![forbid(unsafe_code)]
//! Kayo v2 verification stages (`D0`–`D1`) and contract adequacy gates (`Q0`–`Q7`).
//!
//! Every failure carries a [`BlameTarget`], and [`GateFailure::route`] maps it to the
//! [`RepairLane`] allowed to fix it (proof-only autoresearch, contract edit, human sign-off,
//! or infrastructure).

mod adequacy;
mod branches;
mod smt;

pub use super::hillclimb::{MutantOrigin, MutationScope, run_scoped_mutation_kills};
pub use adequacy::{
    AdequacyInputs, AdequacyReport, CtCanary, CtClaim, HarnessSubmission, HookTapeLeg,
    IMPL_KILL_FLOOR_PERCENT, MutationKillCounts, NonVacuityEvidence, ObservationSample,
    PackageSnapshot, ProofLaneSubmission, RelationMutants, SIDECAR_THEOREM_PREFIX, SidecarDischarge,
    UbObservation,
    collect_q0_observations, collect_ub_observations, harness_submission,
    harness_submission_from_verdict, implication_laws,
    check_machine_constant_time,
    q0_observation_collapse, q1_non_vacuity, q2_hook_tape_parity, q3_delta_ub, q4_branch_coverage,
    q5_mutation_kills, q6_ct_canaries, q7_six_tuple_discipline, run_adequacy_gates,
    statically_vacuous_laws,
};
pub use branches::{
    BranchClass, BranchKind, BranchRecord, BranchUniverse, CoverageFloorReport, DeadBranchProof,
    PathFact, Waiver, branch_universe, classify_branches, dead_branch_query,
    hits_from_rich_coverage, iso_date, verify_dead_branch_with_z3, verify_dead_branches_with_z3,
};

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

use super::val::{KayoOut, KayoRun, Val};

/// Named verification stage or adequacy gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum GateId {
    /// `CoreEval`/`Native` differential testing and Stage 5 `kayo-fuzz`.
    D0,
    /// `KayoPlausible` property trials and the untrusted `bv_decide` counterexample oracle.
    D1,
    /// Observation collapse.
    Q0,
    /// Non-vacuity (`O1` witness).
    Q1,
    /// Hook-tape parity (Ackermann congruence across legs).
    Q2,
    /// `ΔUB = 0` / scoped `allow_undef` audit.
    Q3,
    /// Validator / unified branch-ID coverage floor.
    Q4,
    /// Spec / relation / impl mutation kills.
    Q5,
    /// Constant-time canaries.
    Q6,
    /// Autoresearch 6-tuple and sidecar discipline.
    Q7,
}

impl GateId {
    /// Adequacy gates in order.
    pub const ADEQUACY: [Self; 8] = [
        Self::Q0,
        Self::Q1,
        Self::Q2,
        Self::Q3,
        Self::Q4,
        Self::Q5,
        Self::Q6,
        Self::Q7,
    ];

    /// Whether this is an adequacy gate (`Q0`–`Q7`).
    #[must_use]
    pub const fn is_adequacy(self) -> bool {
        matches!(
            self,
            Self::Q0 | Self::Q1 | Self::Q2 | Self::Q3 | Self::Q4 | Self::Q5 | Self::Q6 | Self::Q7
        )
    }

    /// Stable short code (`"D0"` … `"Q7"`).
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::D0 => "D0",
            Self::D1 => "D1",
            Self::Q0 => "Q0",
            Self::Q1 => "Q1",
            Self::Q2 => "Q2",
            Self::Q3 => "Q3",
            Self::Q4 => "Q4",
            Self::Q5 => "Q5",
            Self::Q6 => "Q6",
            Self::Q7 => "Q7",
        }
    }
}

impl fmt::Display for GateId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}

/// Artifact responsible for a gate failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BlameTarget {
    /// The `.kayo` specification or refinement contract (`observes`, `allow_undef`, laws).
    SpecContract,
    /// The implementation subject.
    ImplCode,
    /// The refinement `map` relation or synthesized invariants.
    RefinementMap,
    /// `Pkg.Proofs.*` proof scripts.
    ProofScript,
    /// `Pkg.Sidecar.Proofs.*` sidecar discharge proofs.
    SidecarProof,
    /// `trust-ledger.toml` premises.
    PremiseLedger,
    /// Recorded pure-hook tapes.
    HookTape,
    /// Toolchain, backend legs, or harness configuration.
    Toolchain,
}

impl BlameTarget {
    /// Repair lane allowed to address a failure blamed on `self`.
    #[must_use]
    pub const fn lane(self) -> RepairLane {
        match self {
            Self::ProofScript | Self::SidecarProof => RepairLane::ProofOnly,
            Self::SpecContract | Self::ImplCode | Self::RefinementMap | Self::HookTape => {
                RepairLane::ContractEdit
            }
            Self::PremiseLedger => RepairLane::HumanSignOff,
            Self::Toolchain => RepairLane::Infrastructure,
        }
    }
}

/// Two-lane trust boundary plus the human and infrastructure escalations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RepairLane {
    /// Autoresearch lane: only `Pkg.Proofs.*` / `Pkg.Sidecar.Proofs.*` may change and the frozen
    /// 6-tuple must be recomputed unchanged.
    ProofOnly,
    /// Any 6-tuple change: mandatory `Q0`–`Q7` plus mechanical `.kayo` contract diff sign-off.
    ContractEdit,
    /// `trust-ledger.toml` premise changes require a human sign-off record.
    HumanSignOff,
    /// Toolchain, kernel, or harness defects.
    Infrastructure,
}

impl RepairLane {
    /// Whether `path` (relative to the Lean package root) may change in this lane for package
    /// `pkg`. Only the proof-only lane restricts paths.
    #[must_use]
    pub fn permits_path(self, pkg: &str, path: &str) -> bool {
        match self {
            Self::ProofOnly => proof_only_path(pkg, path),
            Self::ContractEdit | Self::HumanSignOff | Self::Infrastructure => true,
        }
    }
}

/// Whether `path` is a `Pkg.Proofs.*` or `Pkg.Sidecar.Proofs.*` module of `pkg`.
#[must_use]
pub fn proof_only_path(pkg: &str, path: &str) -> bool {
    let normalized = path.replace('\\', "/");
    let Some(rest) = normalized.strip_prefix(&format!("{pkg}/")) else {
        return false;
    };
    let in_dir = |dir: &str| {
        rest == format!("{dir}.lean")
            || rest.strip_prefix(&format!("{dir}/")).is_some_and(|r| {
                std::path::Path::new(r)
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("lean"))
                    && !r.contains("..")
            })
    };
    in_dir("Proofs") || in_dir("Sidecar/Proofs")
}

/// Why a gate did not pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FailureKind {
    /// The gate found a violation or lacks required evidence.
    Violation,
    /// The gate evaluated no probe, so it neither holds nor is refuted.
    Inconclusive,
}

/// Typed failure of one funnel stage or adequacy gate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateFailure {
    /// Failing gate.
    pub gate: GateId,
    /// Whether the gate was violated or evaluated nothing.
    pub kind: FailureKind,
    /// Artifact responsible.
    pub blame: BlameTarget,
    /// Diagnostic.
    pub detail: String,
    /// Concrete witness (counterexample, case ID, branch ID, tape index, ...).
    pub witness: Option<String>,
}

impl GateFailure {
    /// Failure without a witness.
    #[must_use]
    pub fn new(gate: GateId, blame: BlameTarget, detail: impl Into<String>) -> Self {
        Self {
            gate,
            kind: FailureKind::Violation,
            blame,
            detail: detail.into(),
            witness: None,
        }
    }

    /// Non-passing result of a gate that evaluated no probe. It stops the funnel and blames the
    /// harness that supplied no evidence.
    #[must_use]
    pub fn inconclusive(gate: GateId, reason: impl Into<String>) -> Self {
        Self {
            kind: FailureKind::Inconclusive,
            ..Self::new(gate, BlameTarget::Toolchain, reason)
        }
    }

    /// Attaches a witness.
    #[must_use]
    pub fn with_witness(mut self, witness: impl Into<String>) -> Self {
        self.witness = Some(witness.into());
        self
    }

    /// Repair lane this failure routes to.
    #[must_use]
    pub const fn route(&self) -> RepairLane {
        self.blame.lane()
    }
}

impl fmt::Display for GateFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] blame={:?}: ", self.gate, self.blame)?;
        if self.kind == FailureKind::Inconclusive {
            f.write_str("inconclusive: ")?;
        }
        f.write_str(&self.detail)?;
        if let Some(w) = &self.witness {
            write!(f, " (witness: {w})")?;
        }
        Ok(())
    }
}

impl std::error::Error for GateFailure {}

/// Non-failing result of one stage.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StageOutcome {
    /// The stage passed with this evidence summary.
    Passed {
        /// Evidence summary.
        evidence: String,
    },
    /// The stage had nothing to check.
    Skipped {
        /// Why.
        reason: String,
    },
}

/// Result of one stage or gate.
pub type GateResult = Result<StageOutcome, GateFailure>;

#[expect(
    clippy::unnecessary_wraps,
    reason = "tail helper of every gate returning `GateResult`"
)]
fn passed(evidence: impl Into<String>) -> GateResult {
    Ok(StageOutcome::Passed {
        evidence: evidence.into(),
    })
}

/// One `D0` differential observation of a case on the (already projected) observation of the
/// specification and every implementation leg.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiffObservation {
    /// Case or fuzz-input identifier.
    pub case: String,
    /// Projected specification outcome.
    pub spec: KayoRun<Val>,
    /// Projected implementation outcome per leg (`CoreEval`, `Native`, ...).
    pub impl_legs: BTreeMap<String, KayoRun<Val>>,
}

/// Fails `gate` when a run of `case` ended in a soundness fault: a defect of Kayo, which decides
/// nothing about the specification or the implementation.
fn reject_soundness_fault<'a, T: 'a>(
    gate: GateId,
    case: &str,
    runs: impl IntoIterator<Item = (&'a str, &'a KayoRun<T>)>,
) -> Result<(), GateFailure> {
    for (side, run) in runs {
        if let KayoRun::SoundnessFault(reason) = run {
            return Err(GateFailure::new(
                gate,
                BlameTarget::Toolchain,
                format!("{side} run has a soundness fault: {reason}"),
            )
            .with_witness(case.to_owned()));
        }
    }
    Ok(())
}

/// `D0`: differential testing of implementation legs against each other and the specification.
///
/// Legs that disagree on a `done` outcome break 6-leg parity ([`BlameTarget::Toolchain`]).
/// A specification `undef` absorbs any implementation outcome (`Sem.absorbUB`).
/// An implementation `undef` is deferred to `Q3` (the `ΔUB` audit owns UB policy).
/// `exhausted` runs are never compared.
/// A soundness fault on any side fails at once ([`BlameTarget::Toolchain`]).
///
/// # Errors
///
/// Returns the first leg divergence or specification mismatch, or
/// [`FailureKind::Inconclusive`] when no case was compared with a defined specification outcome.
pub fn d0_diff_fuzz(observations: &[DiffObservation]) -> GateResult {
    let (mut compared, mut absorbed, mut deferred, mut exhausted) =
        (0usize, 0usize, 0usize, 0usize);
    for obs in observations {
        let runs = std::iter::once(("specification", &obs.spec))
            .chain(obs.impl_legs.iter().map(|(leg, run)| (leg.as_str(), run)));
        reject_soundness_fault(GateId::D0, &obs.case, runs)?;
        let done: Vec<(&String, &KayoOut<Val>)> = obs
            .impl_legs
            .iter()
            .filter_map(|(leg, run)| match run {
                KayoRun::Done(out) => Some((leg, out)),
                KayoRun::Exhausted(_) | KayoRun::SoundnessFault(_) => None,
            })
            .collect();
        if let Some(((leg_a, a), (leg_b, b))) = done
            .iter()
            .flat_map(|x| done.iter().map(move |y| (*x, *y)))
            .find(|((_, a), (_, b))| a != b)
        {
            return Err(GateFailure::new(
                GateId::D0,
                BlameTarget::Toolchain,
                format!("implementation legs `{leg_a}` and `{leg_b}` diverge: {a:?} vs {b:?}"),
            )
            .with_witness(obs.case.clone()));
        }
        let Some((_, imp)) = done.first() else {
            exhausted += 1;
            continue;
        };
        match &obs.spec {
            KayoRun::SoundnessFault(_) => unreachable!("rejected above"),
            KayoRun::Exhausted(_) => exhausted += 1,
            KayoRun::Done(KayoOut::Undef(_)) => absorbed += 1,
            KayoRun::Done(_) if matches!(imp, KayoOut::Undef(_)) => deferred += 1,
            KayoRun::Done(spec) => {
                if spec != *imp {
                    return Err(GateFailure::new(
                        GateId::D0,
                        BlameTarget::ImplCode,
                        format!(
                            "implementation outcome {imp:?} differs from specification {spec:?}"
                        ),
                    )
                    .with_witness(obs.case.clone()));
                }
                compared += 1;
            }
        }
    }
    if compared == 0 {
        return Err(GateFailure::inconclusive(
            GateId::D0,
            format!(
                "0 probes compared: {} observation(s), {absorbed} absorbed by spec undef, {deferred} impl undef deferred to Q3, {exhausted} exhausted",
                observations.len()
            ),
        ));
    }
    passed(format!(
        "{compared} agreeing case(s), {absorbed} absorbed by spec undef, {deferred} impl undef deferred to Q3, {exhausted} exhausted"
    ))
}

/// Source of a `D1` oracle verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum OracleSource {
    /// `KayoPlausible` generator over the guard-literal dictionary.
    KayoPlausible,
    /// Untrusted `bv_decide` used only as a counterexample oracle (never as a proof).
    BvDecideOracle,
}

/// `D1` oracle verdict.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum OracleVerdict {
    /// No counterexample in `trials` attempts (evidence only, never a proof).
    NoCounterexample {
        /// Trials run.
        trials: u64,
    },
    /// A concrete counterexample.
    Counterexample {
        /// Rendered witness.
        witness: String,
    },
    /// The obligation is outside the oracle's fragment.
    Unsupported {
        /// Why.
        reason: String,
    },
}

/// One `D1` oracle row.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OracleRow {
    /// Obligation name.
    pub obligation: String,
    /// Artifact blamed by a counterexample.
    pub blame: BlameTarget,
    /// Oracle.
    pub source: OracleSource,
    /// Verdict.
    pub verdict: OracleVerdict,
}

/// `D1`: `KayoPlausible` and untrusted `bv_decide` counterexample search.
///
/// A counterexample fails the gate. Absence of a counterexample is recorded as evidence only.
///
/// # Errors
///
/// Returns the first counterexample, or [`FailureKind::Inconclusive`] when no trial ran, either
/// in total or for an obligation reported as [`OracleVerdict::NoCounterexample`].
pub fn d1_plausible_oracle(rows: &[OracleRow]) -> GateResult {
    let mut trials: BTreeMap<&str, u64> = BTreeMap::new();
    let mut unsupported = 0usize;
    for row in rows {
        match &row.verdict {
            OracleVerdict::Counterexample { witness } => {
                return Err(GateFailure::new(
                    GateId::D1,
                    row.blame,
                    format!(
                        "{:?} found a counterexample to `{}`",
                        row.source, row.obligation
                    ),
                )
                .with_witness(witness.clone()));
            }
            OracleVerdict::NoCounterexample { trials: t } => {
                let n = trials.entry(&row.obligation).or_default();
                *n = n.saturating_add(*t);
            }
            OracleVerdict::Unsupported { .. } => unsupported += 1,
        }
    }
    if let Some((obligation, _)) = trials.iter().find(|(_, n)| **n == 0) {
        return Err(GateFailure::inconclusive(
            GateId::D1,
            format!("0 trials evaluated for `{obligation}`"),
        )
        .with_witness(*obligation));
    }
    if trials.is_empty() {
        return Err(GateFailure::inconclusive(
            GateId::D1,
            format!(
                "0 trials evaluated: {} oracle row(s), {unsupported} unsupported",
                rows.len()
            ),
        ));
    }
    let total = trials.values().fold(0u64, |a, n| a.saturating_add(*n));
    passed(format!(
        "{} oracle row(s), {total} trial(s) without counterexample, {unsupported} unsupported (evidence only)",
        rows.len()
    ))
}

/// One Lean file of a proof submission.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofFile {
    /// Path relative to the Lean package root (`Pkg/Proofs.lean`).
    pub path: String,
    /// File contents.
    pub source: String,
}

const BANNED_PROOF_TACTICS: [&str; 6] = [
    "bv_decide",
    "native_decide",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "sorryAx",
    "implemented_by",
];

fn banned_tactic_violation(source: &str) -> Option<String> {
    let code = source
        .lines()
        .map(|l| l.split_once("--").map_or(l, |(code, _)| code))
        .collect::<Vec<_>>()
        .join("\n");
    for tok in code
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
        .filter(|t| !t.is_empty())
    {
        let leaf = tok.rsplit('.').next().unwrap_or(tok);
        if let Some(b) = BANNED_PROOF_TACTICS
            .iter()
            .find(|b| tok == **b || (!b.contains('.') && leaf == **b))
        {
            return Some(format!("banned tactic/constant `{b}`"));
        }
    }
    let squashed: String = code.split_whitespace().collect::<Vec<_>>().join(" ");
    if squashed.contains("decide +native") || squashed.contains("decide (config := { native") {
        return Some("banned `decide +native`".to_owned());
    }
    None
}

/// Whether `path` is prover-owned: `<Pkg>/Proofs.lean` or a module under `<Pkg>/Proofs/` or
/// `<Pkg>/Sidecar/`.
fn is_prover_path(path: &str) -> bool {
    let p = path.replace('\\', "/");
    let parts: Vec<&str> = p.split('/').collect();
    match parts.as_slice() {
        [_, "Proofs.lean"] => true,
        [_, "Sidecar" | "Proofs", .., last] => std::path::Path::new(last)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("lean")),
        _ => false,
    }
}

/// Source-policy violations of a submitted Lean file: the base policy
/// ([`super::backend::lean::v2::lint_v2_source`]: banned tokens, global `@[simp]`), `sorry` /
/// `admit` holes and banned decision tactics, followed, for a prover-owned file, by the
/// remaining violations of the prover allow-list policy
/// ([`super::backend::lean::v2::lint_v2_prover_source`]).
#[must_use]
pub fn proof_source_violations(path: &str, source: &str) -> Vec<String> {
    let mut out = super::backend::lean::v2::lint_v2_source(path, source);
    for tok in lean_tokens(source) {
        if tok == "sorry" || tok == "admit" {
            out.push(format!("{path}: proof hole `{tok}`"));
        }
    }
    if let Some(v) = banned_tactic_violation(source) {
        out.push(format!("{path}: {v}"));
    }
    out.sort();
    out.dedup();
    if is_prover_path(path) {
        let mut extra: Vec<String> = super::backend::lean::v2::lint_v2_prover_source(path, source)
            .into_iter()
            .filter(|v| !out.contains(v))
            .collect();
        extra.sort();
        extra.dedup();
        out.extend(extra);
    }
    out
}

fn lean_tokens(source: &str) -> impl Iterator<Item = &str> {
    source
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == '\''))
        .filter(|t| !t.is_empty())
}

/// Lane a submission was made in, derived from what changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SubmissionLane {
    /// Proof-only autoresearch submission.
    ProofOnly,
    /// Contract edit (any 6-tuple change).
    ContractEdit,
}

/// Maps 6-tuple drift to a blamed failure at `gate` (`None` when nothing drifted).
#[must_use]
pub fn six_tuple_drift_failure(gate: GateId, drift: &[&'static str]) -> Option<GateFailure> {
    let first = *drift.first()?;
    let blame = if drift.contains(&"subject_bound_impl") {
        BlameTarget::ImplCode
    } else if drift.contains(&"stmt_digest") || drift.contains(&"subject_bound_spec") {
        BlameTarget::SpecContract
    } else {
        BlameTarget::Toolchain
    };
    Some(
        GateFailure::new(
            gate,
            blame,
            format!(
                "proof-only lane rejected: frozen 6-tuple drifted in {}",
                drift.join(", ")
            ),
        )
        .with_witness(first),
    )
}

#[cfg(test)]
mod tests;

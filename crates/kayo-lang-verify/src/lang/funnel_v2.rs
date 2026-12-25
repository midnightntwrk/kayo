#![forbid(unsafe_code)]
//! Kayo v2 AI verification funnel (`D0`–`D6`) and contract adequacy gates (`Q0`–`Q7`).
//!
//! The funnel stages run in order and stop at the first [`GateFailure`]:
//!
//! | Stage | Gate | Evidence |
//! |---|---|---|
//! | [`FunnelStage::D0_DiffFuzz`] | `D0` | `CoreEval`/`Native` differential + Stage 5 fuzz rows |
//! | [`FunnelStage::D1_PlausibleOracle`] | `D1` | `KayoPlausible` trials + untrusted `bv_decide` oracle |
//! | [`FunnelStage::D2_InvariantSynth`] | `D2` | Spacer/IC3/Burch–Dill/CEGIS candidates checked by Z3 |
//! | [`FunnelStage::D3_PerRuleRefine`] | `D3` | per-rule `kayo_refine` routed through `BV0`–`BV3` |
//! | [`FunnelStage::D4_ProofSketch`] | `D4` | AI Draft-Sketch-Prove Lean files (proof-only paths) |
//! | [`FunnelStage::D5_FreezeCheck`] | `D5` | recomputed frozen 6-tuple (+ `Q0`–`Q7` on contract edits) |
//! | [`FunnelStage::D6_SixKernelComparator`] | `D6` | `lake comparator --paranoid` over 6 kernels |
//!
//! Every failure carries a [`BlameTarget`], and [`GateFailure::route`] maps it to the
//! [`RepairLane`] allowed to fix it (proof-only autoresearch, contract edit, human sign-off,
//! or infrastructure).

mod adequacy;
mod branches;
mod smt;
mod tactics;

pub use super::hillclimb::{MutantOrigin, MutationScope, run_scoped_mutation_kills};
pub use adequacy::{
    AdequacyInputs, AdequacyReport, CtCanary, CtClaim, HarnessSubmission, HookTapeLeg,
    IMPL_KILL_FLOOR_PERCENT, MutationKillCounts, NonVacuityEvidence, ObservationSample,
    PackageSnapshot, ProofLaneSubmission, RelationMutants, SIDECAR_THEOREM_PREFIX, SidecarDischarge,
    UbObservation,
    collect_q0_observations, collect_ub_observations, harness_submission, implication_laws,
    check_machine_constant_time,
    q0_observation_collapse, q1_non_vacuity, q2_hook_tape_parity, q3_delta_ub, q4_branch_coverage,
    q5_mutation_kills, q6_ct_canaries, q7_recomputed, q7_six_tuple_discipline, run_adequacy_gates,
    statically_vacuous_laws,
};
pub use branches::{
    BranchClass, BranchKind, BranchRecord, BranchUniverse, CoverageFloorReport, DeadBranchProof,
    FuzzHandoffEntry, PathFact, STAGE5_HANDOFF_FORMAT, Stage5Handoff, Waiver, branch_universe,
    classify_branches, dead_branch_query, hits_from_rich_coverage, iso_date,
    verify_dead_branch_with_z3, verify_dead_branches_with_z3,
};
pub use tactics::{
    BANNED_PROOF_TACTICS, BV0_MAX_INPUT_BITS, BvProfile, BvTier, TacticViolation,
    check_tactic_script, kayo_lrat_replay_term, route_bv_obligation,
};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};

use super::backend::lean::audit::{PERMITTED_AXIOMS, RefineVerdict};
use super::cache::FrozenSixTuple;
use super::ide::LawProofStatus;
use super::prove::ProveReport;
use super::val::{KayoOut, KayoRun, Val};

/// Number of independent kernels `lake comparator --paranoid` must agree on.
pub const REQUIRED_KERNELS: usize = 6;

/// Ordered AI funnel stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[expect(
    non_camel_case_types,
    reason = "frozen v2 contract spells stages `D<n>_<Name>` so gate IDs read off the variant"
)]
pub enum FunnelStage {
    /// `CoreEval`/`Native` differential testing and Stage 5 `kayo-fuzz` (`CmpLog` + choice tape).
    D0_DiffFuzz,
    /// `KayoPlausible` property trials and the untrusted `bv_decide` counterexample oracle.
    D1_PlausibleOracle,
    /// Spacer / IC3 / Burch–Dill / CEGIS invariant synthesis, admitted only when Z3 proves it.
    D2_InvariantSynth,
    /// Per-rule `kayo_refine` obligations routed through `BV0`–`BV3` (incl. `KayoLRAT`).
    D3_PerRuleRefine,
    /// AI Draft-Sketch-Prove Lean proof files.
    D4_ProofSketch,
    /// Frozen 6-tuple freeze check (and `Q0`–`Q7` on contract edits).
    D5_FreezeCheck,
    /// Six-kernel `lake comparator --paranoid`.
    D6_SixKernelComparator,
}

impl FunnelStage {
    /// Every stage in funnel order.
    pub const ALL: [Self; 7] = [
        Self::D0_DiffFuzz,
        Self::D1_PlausibleOracle,
        Self::D2_InvariantSynth,
        Self::D3_PerRuleRefine,
        Self::D4_ProofSketch,
        Self::D5_FreezeCheck,
        Self::D6_SixKernelComparator,
    ];

    /// Gate identifier of this stage.
    #[must_use]
    pub const fn gate(self) -> GateId {
        match self {
            Self::D0_DiffFuzz => GateId::D0,
            Self::D1_PlausibleOracle => GateId::D1,
            Self::D2_InvariantSynth => GateId::D2,
            Self::D3_PerRuleRefine => GateId::D3,
            Self::D4_ProofSketch => GateId::D4,
            Self::D5_FreezeCheck => GateId::D5,
            Self::D6_SixKernelComparator => GateId::D6,
        }
    }

    /// Stages from `self` (inclusive) to the end of the funnel.
    #[must_use]
    pub fn and_after(self) -> &'static [Self] {
        let idx = Self::ALL.iter().position(|s| *s == self).unwrap_or(0);
        &Self::ALL[idx..]
    }
}

/// Named funnel stage or adequacy gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum GateId {
    /// [`FunnelStage::D0_DiffFuzz`].
    D0,
    /// [`FunnelStage::D1_PlausibleOracle`].
    D1,
    /// [`FunnelStage::D2_InvariantSynth`].
    D2,
    /// [`FunnelStage::D3_PerRuleRefine`].
    D3,
    /// [`FunnelStage::D4_ProofSketch`].
    D4,
    /// [`FunnelStage::D5_FreezeCheck`].
    D5,
    /// [`FunnelStage::D6_SixKernelComparator`].
    D6,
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
            Self::D2 => "D2",
            Self::D3 => "D3",
            Self::D4 => "D4",
            Self::D5 => "D5",
            Self::D6 => "D6",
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

/// Supplies stage evidence to [`run_funnel`].
pub trait FunnelDriver {
    /// Runs `stage`.
    ///
    /// # Errors
    ///
    /// Returns the stage's [`GateFailure`].
    fn run_stage(&mut self, stage: FunnelStage) -> GateResult;
}

/// One executed stage.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StageRecord {
    /// Stage.
    pub stage: FunnelStage,
    /// Outcome (`Err` stops the funnel).
    pub outcome: GateResult,
}

/// Result of [`run_funnel`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunnelReport {
    /// Executed stages in order.
    pub stages: Vec<StageRecord>,
}

impl FunnelReport {
    /// First failure, if any.
    #[must_use]
    pub fn failure(&self) -> Option<&GateFailure> {
        self.stages.iter().find_map(|s| s.outcome.as_ref().err())
    }

    /// Whether every stage passed or was skipped, and `D6` was reached.
    #[must_use]
    pub fn accepted(&self) -> bool {
        self.failure().is_none()
            && self
                .stages
                .last()
                .is_some_and(|s| s.stage == FunnelStage::D6_SixKernelComparator)
            && self.stages.iter().any(|s| {
                s.stage == FunnelStage::D6_SixKernelComparator
                    && matches!(s.outcome, Ok(StageOutcome::Passed { .. }))
            })
    }

    /// Repair lane of the first failure.
    #[must_use]
    pub fn next_lane(&self) -> Option<RepairLane> {
        self.failure().map(GateFailure::route)
    }
}

/// Runs the funnel from `from` through `D6`, stopping at the first failure.
///
/// A stage may only fail at its own gate, or (at `D5` on contract edits) at an adequacy gate;
/// any other gate attribution is a harness defect and fails closed with
/// [`BlameTarget::Toolchain`]. `D6` must pass, never be skipped.
pub fn run_funnel(driver: &mut dyn FunnelDriver, from: FunnelStage) -> FunnelReport {
    let mut report = FunnelReport::default();
    for &stage in from.and_after() {
        let mut outcome = driver.run_stage(stage);
        if let Err(f) = &outcome {
            let attributable = f.gate == stage.gate()
                || (stage == FunnelStage::D5_FreezeCheck && f.gate.is_adequacy());
            if !attributable {
                outcome = Err(GateFailure::new(
                    stage.gate(),
                    BlameTarget::Toolchain,
                    format!(
                        "stage {:?} reported a failure at foreign gate {}: {f}",
                        stage, f.gate
                    ),
                ));
            }
        }
        if stage == FunnelStage::D6_SixKernelComparator
            && let Ok(StageOutcome::Skipped { reason }) = &outcome
        {
            outcome = Err(GateFailure::new(
                GateId::D6,
                BlameTarget::Toolchain,
                format!("six-kernel comparator cannot be skipped ({reason})"),
            ));
        }
        let stop = outcome.is_err();
        report.stages.push(StageRecord { stage, outcome });
        if stop {
            break;
        }
    }
    report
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

/// `D2`: admits synthesized invariants that Z3 proved (`report` from
/// [`super::prove::prove_slice_with_z3`] rooted at the `candidates`).
///
/// A refuted candidate blames the [`BlameTarget::RefinementMap`] it was synthesized for;
/// `unknown` candidates are dropped, not admitted. Tool errors blame the toolchain.
///
/// # Errors
///
/// Returns the first refuted candidate, a tool error, or a candidate missing from `report`.
pub fn d2_invariant_synth(report: &ProveReport, candidates: &[String]) -> GateResult {
    if candidates.is_empty() {
        return Ok(StageOutcome::Skipped {
            reason: "no invariant candidates".to_owned(),
        });
    }
    let mut admitted = Vec::new();
    let mut dropped = Vec::new();
    for name in candidates {
        let Some(entry) = report.laws.iter().find(|l| &l.name == name) else {
            return Err(GateFailure::new(
                GateId::D2,
                BlameTarget::Toolchain,
                format!("candidate invariant `{name}` never reached Z3 (not in the Z3 slice)"),
            ));
        };
        match entry.status {
            LawProofStatus::Proved => admitted.push(name.as_str()),
            LawProofStatus::Refuted => {
                return Err(GateFailure::new(
                    GateId::D2,
                    BlameTarget::RefinementMap,
                    format!("synthesized invariant `{name}` is not inductive"),
                )
                .with_witness(entry.detail.clone().unwrap_or_default()));
            }
            LawProofStatus::Unknown => dropped.push(name.as_str()),
            LawProofStatus::SoundnessFault => {
                return Err(GateFailure::new(
                    GateId::D2,
                    BlameTarget::Toolchain,
                    format!(
                        "soundness fault on `{name}`: {}",
                        entry.detail.clone().unwrap_or_default()
                    ),
                ));
            }
            LawProofStatus::ToolError => {
                return Err(GateFailure::new(
                    GateId::D2,
                    BlameTarget::Toolchain,
                    format!(
                        "Z3 tool error on `{name}`: {}",
                        entry.detail.clone().unwrap_or_default()
                    ),
                ));
            }
        }
    }
    passed(format!(
        "admitted {admitted:?}, dropped {dropped:?} (unknown)"
    ))
}

/// Status of one per-rule refinement obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RuleStatus {
    /// Discharged by `tactic`.
    Discharged {
        /// Lean tactic script (or proof term) used.
        tactic: String,
    },
    /// Refuted with a counterexample.
    Refuted {
        /// Rendered witness.
        witness: String,
    },
    /// Not yet discharged.
    Pending,
}

/// One `D3` per-rule `kayo_refine` obligation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuleObligation {
    /// Implementation machine.
    pub machine: String,
    /// Implementation rule.
    pub rule: String,
    /// Bit-vector shape of the obligation.
    pub profile: BvProfile,
    /// Status.
    pub status: RuleStatus,
}

/// `D3`: per-rule refinement obligations, each routed to its `BV0`–`BV3` tier.
///
/// A discharge must use a tactic the routed tier permits ([`check_tactic_script`]);
/// `bv_decide` / `native_decide` are never accepted and SAT refutations must replay through
/// `KayoLRAT` under `decide +kernel`.
///
/// # Errors
///
/// Returns the first refuted, pending, or illegally discharged rule.
pub fn d3_per_rule_refine(obligations: &[RuleObligation]) -> GateResult {
    if obligations.is_empty() {
        return Ok(StageOutcome::Skipped {
            reason: "no per-rule obligations".to_owned(),
        });
    }
    let mut tiers: BTreeMap<BvTier, usize> = BTreeMap::new();
    for ob in obligations {
        let id = format!("{}::{}", ob.machine, ob.rule);
        let tier = route_bv_obligation(&ob.profile);
        match &ob.status {
            RuleStatus::Refuted { witness } => {
                return Err(GateFailure::new(
                    GateId::D3,
                    BlameTarget::ImplCode,
                    format!("rule `{id}` does not refine its specification step"),
                )
                .with_witness(witness.clone()));
            }
            RuleStatus::Pending => {
                return Err(GateFailure::new(
                    GateId::D3,
                    BlameTarget::ProofScript,
                    format!(
                        "rule `{id}` is undischarged (routed to {tier:?}: `{}`)",
                        tier.tactic()
                    ),
                ));
            }
            RuleStatus::Discharged { tactic } => {
                if let Err(v) = check_tactic_script(tactic, tier) {
                    return Err(GateFailure::new(
                        GateId::D3,
                        BlameTarget::ProofScript,
                        format!("rule `{id}`: {v}"),
                    )
                    .with_witness(tactic.clone()));
                }
                *tiers.entry(tier).or_default() += 1;
            }
        }
    }
    passed(format!(
        "{} rule(s) discharged by tier {tiers:?}",
        obligations.len()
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

/// `D4`: AI Draft-Sketch-Prove output must stay inside the lane's paths, contain no `sorry`,
/// and pass the v2 source policy (banned constructs, global `@[simp]`).
///
/// # Errors
///
/// Returns the first scope or policy violation.
pub fn d4_proof_sketch(pkg: &str, lane: RepairLane, files: &[ProofFile]) -> GateResult {
    if files.is_empty() {
        return Ok(StageOutcome::Skipped {
            reason: "no proof files submitted".to_owned(),
        });
    }
    for file in files {
        let blame = if file.path.contains("/Sidecar/") {
            BlameTarget::SidecarProof
        } else {
            BlameTarget::ProofScript
        };
        if !lane.permits_path(pkg, &file.path) {
            return Err(GateFailure::new(
                GateId::D4,
                blame,
                format!("{lane:?} lane may not edit `{}`", file.path),
            )
            .with_witness(file.path.clone()));
        }
        let violations = proof_source_violations(&file.path, &file.source);
        if let Some(first) = violations.first() {
            return Err(GateFailure::new(
                GateId::D4,
                blame,
                format!("proof policy rejected {} construct(s)", violations.len()),
            )
            .with_witness(first.clone()));
        }
    }
    passed(format!(
        "{} proof file(s) within {lane:?} scope",
        files.len()
    ))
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
    if let Err(v) = check_tactic_script(source, BvTier::Bv0Decide) {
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

/// `D5`: freeze check of the recomputed frozen 6-tuple.
///
/// In the proof-only lane any drift rejects the run; drift in `subject_bound_impl` blames the
/// implementation, `stmt_digest` / `subject_bound_spec` the specification contract, and
/// toolchain / comparator / dependency drift the toolchain. In the contract-edit lane drift is
/// expected but every adequacy gate in `adequacy` must have passed.
///
/// # Errors
///
/// Returns the drift or the first adequacy failure.
pub fn d5_freeze_check(
    lane: SubmissionLane,
    expected: &FrozenSixTuple,
    recomputed: &FrozenSixTuple,
    adequacy: Option<&AdequacyReport>,
) -> GateResult {
    let drift = expected.drift(recomputed);
    match lane {
        SubmissionLane::ProofOnly => {
            if let Some(failure) = six_tuple_drift_failure(GateId::D5, &drift) {
                return Err(failure);
            }
            passed("frozen 6-tuple recomputed unchanged")
        }
        SubmissionLane::ContractEdit => {
            let Some(report) = adequacy else {
                return Err(GateFailure::new(
                    GateId::D5,
                    BlameTarget::SpecContract,
                    format!("contract edit drifted {drift:?} without running Q0–Q7"),
                ));
            };
            if !report.verify_binding(recomputed) {
                return Err(GateFailure::new(
                    GateId::D5,
                    BlameTarget::Toolchain,
                    if report.is_bound() {
                        "adequacy report is bound to a different frozen 6-tuple or was altered after binding"
                    } else {
                        "adequacy report is not bound to the recomputed frozen 6-tuple"
                    },
                )
                .with_witness(hex_digest(&recomputed.digest())));
            }
            if let Some(f) = report.first_failure() {
                return Err(f.clone());
            }
            let missing: Vec<&str> = GateId::ADEQUACY
                .iter()
                .filter(|g| !report.passed_gates().contains(g))
                .map(|g| g.code())
                .collect();
            if !missing.is_empty() {
                return Err(GateFailure::new(
                    GateId::D5,
                    BlameTarget::SpecContract,
                    format!("contract edit is missing adequacy gate(s) {missing:?}"),
                ));
            }
            passed(format!(
                "contract edit drift {drift:?} accepted after Q0–Q7"
            ))
        }
    }
}

/// `D5` on harness evidence: [`d5_freeze_check`] of the lane and 6-tuple that the trusted
/// harness recomputed ([`harness_submission`]), never of a caller-supplied 6-tuple. In the
/// contract-edit lane the adequacy report must be bound to that same harness 6-tuple.
///
/// # Errors
///
/// Returns the drift or the first adequacy failure.
pub fn d5_harness_freeze_check(
    expected: &FrozenSixTuple,
    evidence: &HarnessSubmission,
    adequacy: Option<&AdequacyReport>,
) -> GateResult {
    d5_freeze_check(evidence.lane, expected, &evidence.recomputed, adequacy)
}

fn hex_digest(d: &kayo_cas_core::ContentDigest) -> String {
    use std::fmt::Write as _;
    d.as_bytes()
        .iter()
        .fold(String::with_capacity(64), |mut s, b| {
            let _ = write!(s, "{b:02x}");
            s
        })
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

/// `D6` comparator evidence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComparatorEvidence {
    /// Kernels that accepted the solution.
    pub kernels_passed: Vec<String>,
    /// Axioms the solution depends on.
    pub axioms: Vec<String>,
    /// Whether the comparator ran sandboxed.
    pub sandboxed: bool,
    /// Whether `--paranoid` was used.
    pub paranoid: bool,
    /// Comparator rejection (timeout, OOM, crash, kernel disagreement), if any.
    pub rejection: Option<String>,
}

impl From<&RefineVerdict> for ComparatorEvidence {
    fn from(v: &RefineVerdict) -> Self {
        Self {
            kernels_passed: v.summary.kernels.clone(),
            axioms: v.summary.axioms.clone(),
            sandboxed: v.summary.sandboxed,
            paranoid: v.summary.paranoid,
            rejection: None,
        }
    }
}

/// `D6`: all [`REQUIRED_KERNELS`] kernels agree under `--paranoid` with axioms ⊆
/// `{propext, Classical.choice, Quot.sound}`; timeouts, OOM, or crashes reject.
///
/// # Errors
///
/// Returns the comparator rejection, a missing kernel, or a forbidden axiom.
pub fn d6_six_kernel_comparator(evidence: &ComparatorEvidence) -> GateResult {
    if let Some(r) = &evidence.rejection {
        return Err(GateFailure::new(
            GateId::D6,
            BlameTarget::ProofScript,
            format!("lake comparator rejected the submission: {r}"),
        ));
    }
    if !evidence.paranoid {
        return Err(GateFailure::new(
            GateId::D6,
            BlameTarget::Toolchain,
            "lake comparator must run with --paranoid",
        ));
    }
    let distinct: BTreeSet<&String> = evidence.kernels_passed.iter().collect();
    if distinct.len() < REQUIRED_KERNELS {
        return Err(GateFailure::new(
            GateId::D6,
            BlameTarget::Toolchain,
            format!(
                "only {} of {REQUIRED_KERNELS} kernels accepted: {distinct:?}",
                distinct.len()
            ),
        ));
    }
    if let Some(ax) = evidence
        .axioms
        .iter()
        .find(|a| !PERMITTED_AXIOMS.contains(&a.as_str()))
    {
        return Err(GateFailure::new(
            GateId::D6,
            BlameTarget::ProofScript,
            format!("forbidden axiom `{ax}`"),
        )
        .with_witness(ax.clone()));
    }
    passed(format!(
        "{} kernels agree (sandboxed={}, axioms {:?})",
        distinct.len(),
        evidence.sandboxed,
        evidence.axioms
    ))
}

#[cfg(test)]
mod tests;

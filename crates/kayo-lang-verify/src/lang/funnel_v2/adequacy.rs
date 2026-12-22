//! Contract adequacy gates `Q0`–`Q7`, mandatory on every contract edit (any 6-tuple change).
//!
//! Each gate is a pure kernel over sealed Core-IR plus recorded evidence, failing closed with a
//! [`GateFailure`] at its own [`GateId`]. `kayo-lang-flow`'s `audit::adequacy_v2` feeds these
//! kernels from the audit engine (`law_antecedents`, `mutant_dominators`, rich coverage).

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use super::super::backend::lean::audit::PremiseStatus;
use super::super::backend::lean::v2::proof_only_mentions;
use super::super::cache::FrozenSixTuple;
use super::super::hillclimb::{MutantOrigin, MutationKillReport};
use super::super::ide::{LawProofEntry, LawProofStatus};
use super::branches::CoverageFloorReport;
use super::{
    BlameTarget, GateFailure, GateId, GateResult, ProofFile, StageOutcome, SubmissionLane, passed,
    proof_only_path, proof_source_violations, six_tuple_drift_failure,
};
use crate::lang::ast::{BinOp, UnOp};
use crate::lang::core_eval::eval_fn_with_coverage;
use crate::lang::core_ir::{
    BinaryMode, CalleeTarget, CoreProgram, CoreRefinement, Expr, FieldPat, IntWidth, LawBody,
    LawDecl, Pat, TypeExpr, WhereClause, for_each_child,
};
use crate::lang::val::{CodeInterner, EvalOutcome, KayoOut, KayoRun, Val};
use kayo_hooks::tape::{TapeEntry, verify_ackermann_congruence};

fn refinement<'a>(
    core: &'a CoreProgram,
    gate: GateId,
    name: &str,
) -> Result<&'a CoreRefinement, GateFailure> {
    core.refinements
        .iter()
        .find(|r| r.name == name)
        .ok_or_else(|| {
            GateFailure::new(
                gate,
                BlameTarget::SpecContract,
                format!("refinement `{name}` is not declared"),
            )
        })
}

fn machine_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named(n, _) => Some(n.as_str()),
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// Q0 observation collapse
// ---------------------------------------------------------------------------------------------

/// One witness run of the specification with its projected observation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservationSample {
    /// Case identifier.
    pub case: String,
    /// Canonical rendering of the full specification outcome (state + events + result).
    pub spec_outcome: String,
    /// Canonical rendering of the `observes` projection of that outcome.
    pub observed: String,
}

/// `Q0`: rejects a degenerate `observes = {}` and any projection that maps every distinct
/// specification outcome of the witness corpus to one observation (for example a constant-`0`
/// projection). At least two distinct specification outcomes must be witnessed.
///
/// # Errors
///
/// Returns the collapse.
pub fn q0_observation_collapse(
    core: &CoreProgram,
    refinement_name: &str,
    samples: &[ObservationSample],
) -> GateResult {
    let r = refinement(core, GateId::Q0, refinement_name)?;
    if r.observes.is_empty() {
        return Err(GateFailure::new(
            GateId::Q0,
            BlameTarget::SpecContract,
            format!(
                "refinement `{}` declares `observes = {{}}`: every specification outcome is observationally equal",
                r.name
            ),
        )
        .with_witness("observes = {}"));
    }
    let outcomes: BTreeSet<&str> = samples.iter().map(|s| s.spec_outcome.as_str()).collect();
    if outcomes.len() < 2 {
        return Err(GateFailure::new(
            GateId::Q0,
            BlameTarget::SpecContract,
            format!(
                "refinement `{}` has {} distinct specification outcome(s) in its witness corpus; at least 2 are required to rule out collapse",
                r.name,
                outcomes.len()
            ),
        ));
    }
    let mut by_obs: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for s in samples {
        by_obs
            .entry(s.observed.as_str())
            .or_default()
            .insert(s.spec_outcome.as_str());
    }
    if by_obs.len() == 1 {
        let (obs, merged) = by_obs.iter().next().map_or(("", 0), |(o, m)| (*o, m.len()));
        let cases: Vec<&str> = samples.iter().take(2).map(|s| s.case.as_str()).collect();
        return Err(GateFailure::new(
            GateId::Q0,
            BlameTarget::SpecContract,
            format!(
                "observation projection of `{}` (observes {:?}) is constant `{obs}` over {merged} distinct specification outcomes",
                r.name, r.observes
            ),
        )
        .with_witness(cases.join(" vs ")));
    }
    passed(format!(
        "{} distinct specification outcome(s) map to {} distinct observation(s) via {:?}",
        outcomes.len(),
        by_obs.len(),
        r.observes
    ))
}

// ---------------------------------------------------------------------------------------------
// Q1 non-vacuity
// ---------------------------------------------------------------------------------------------

/// Evidence for `Q1`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct NonVacuityEvidence {
    /// Z3 law verdicts ([`super::super::prove::ProveReport::laws`]).
    pub z3_laws: Vec<LawProofEntry>,
    /// Eligible, unwaived `law_antecedent::<law>` obligations whose joint antecedent Z3 did not
    /// verify satisfiable (`LawAntecedentEval::unverified_for_strict`).
    pub unverified_antecedents: Vec<String>,
    /// Rules that committed in the witness corpus (`Machine::rule` → count).
    pub rule_fired: BTreeMap<String, u32>,
}

fn same_expr(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Var(x, _), Expr::Var(y, _)) => x.id == y.id,
        (Expr::Int(x, _), Expr::Int(y, _)) => x == y,
        (Expr::Bool(x, _), Expr::Bool(y, _)) => x == y,
        (Expr::Const(x, _), Expr::Const(y, _)) => x == y,
        (
            Expr::Field {
                base: b1,
                field: f1,
                ..
            },
            Expr::Field {
                base: b2,
                field: f2,
                ..
            },
        ) => f1 == f2 && same_expr(b1, b2),
        _ => false,
    }
}

/// Whether `e` is false under every assignment by constant folding.
fn statically_false(e: &Expr) -> bool {
    match e {
        Expr::Bool(false, _) => true,
        Expr::Unary {
            op: UnOp::Not,
            expr,
            ..
        } => statically_true(expr),
        Expr::Binary { op, lhs, rhs, .. } => match op {
            BinOp::And => {
                statically_false(lhs)
                    || statically_false(rhs)
                    || contradicts(lhs, rhs)
                    || contradicts(rhs, lhs)
            }
            BinOp::Or => statically_false(lhs) && statically_false(rhs),
            BinOp::Ne | BinOp::Lt | BinOp::Gt => same_expr(lhs, rhs),
            BinOp::Eq => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Int(a, _), Expr::Int(b, _)) => a != b,
                (Expr::Bool(a, _), Expr::Bool(b, _)) => a != b,
                _ => false,
            },
            _ => false,
        },
        Expr::Let { body, .. } => statically_false(body),
        _ => false,
    }
}

fn statically_true(e: &Expr) -> bool {
    match e {
        Expr::Bool(true, _) => true,
        Expr::Unary {
            op: UnOp::Not,
            expr,
            ..
        } => statically_false(expr),
        Expr::Binary {
            op: BinOp::Eq | BinOp::Le | BinOp::Ge,
            lhs,
            rhs,
            ..
        } => same_expr(lhs, rhs),
        _ => false,
    }
}

fn contradicts(a: &Expr, b: &Expr) -> bool {
    matches!(b, Expr::Unary { op: UnOp::Not, expr, .. } if same_expr(a, expr))
}

/// Antecedents of the implication chain of a law body.
fn antecedents(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Let { body, .. } => antecedents(body, out),
        Expr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
            ..
        } => {
            out.push((**lhs).clone());
            antecedents(rhs, out);
        }
        _ => {}
    }
}

fn law_body(body: &LawBody) -> Option<&Expr> {
    match body {
        LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } | LawBody::Steps { body: e, .. } => {
            Some(e)
        }
        LawBody::Runs { .. } => None,
    }
}

/// Laws and premises (top level and `law_group` members) whose implication antecedent is
/// statically false, e.g. `forall x. False ==> P(x)`.
#[must_use]
pub fn statically_vacuous_laws(core: &CoreProgram) -> Vec<String> {
    let mut out = Vec::new();
    let mut check = |qualified: String, body: &LawBody| {
        let Some(e) = law_body(body) else {
            return;
        };
        let mut ants = Vec::new();
        antecedents(e, &mut ants);
        if ants.iter().any(statically_false) {
            out.push(qualified);
        }
    };
    for l in &core.laws {
        check(l.name.clone(), &l.body);
    }
    for g in &core.law_groups {
        for l in &g.laws {
            let LawDecl { name, body, .. } = l;
            check(format!("{}::{name}", g.name), body);
        }
    }
    out
}

/// `Q1`: non-vacuity. Rejects statically false antecedents, Z3-vacuous laws, unverified
/// `law_antecedent::` obligations, and refinements whose implementation or specification
/// never committed a rule in the witness corpus (no `O1` execution witness).
///
/// # Errors
///
/// Returns the first vacuity.
pub fn q1_non_vacuity(core: &CoreProgram, evidence: &NonVacuityEvidence) -> GateResult {
    if let Some(law) = statically_vacuous_laws(core).first() {
        return Err(GateFailure::new(
            GateId::Q1,
            BlameTarget::SpecContract,
            format!("law `{law}` has a statically false premise and holds vacuously"),
        )
        .with_witness(law.clone()));
    }
    if let Some(entry) = evidence.z3_laws.iter().find(|l| {
        l.status == LawProofStatus::Refuted
            && l.detail
                .as_deref()
                .is_some_and(|d| d.starts_with("vacuous"))
    }) {
        return Err(GateFailure::new(
            GateId::Q1,
            BlameTarget::SpecContract,
            format!(
                "Z3 found law `{}` vacuous (unsatisfiable premises)",
                entry.name
            ),
        )
        .with_witness(entry.name.clone()));
    }
    if let Some(ob) = evidence.unverified_antecedents.first() {
        return Err(GateFailure::new(
            GateId::Q1,
            BlameTarget::SpecContract,
            format!(
                "{} implication antecedent(s) lack a Z3 satisfiability witness",
                evidence.unverified_antecedents.len()
            ),
        )
        .with_witness(ob.clone()));
    }
    let fired = |machine: &str| {
        evidence
            .rule_fired
            .iter()
            .any(|(k, n)| *n > 0 && k.split_once("::").is_some_and(|(m, _)| m == machine))
    };
    let mut witnessed = Vec::new();
    for r in &core.refinements {
        for (ty, blame, side) in [
            (&r.impl_ty, BlameTarget::ImplCode, "implementation"),
            (&r.spec_ty, BlameTarget::SpecContract, "specification"),
        ] {
            let Some(m) = machine_name(ty) else {
                continue;
            };
            if !fired(m) {
                return Err(GateFailure::new(
                    GateId::Q1,
                    blame,
                    format!(
                        "refinement `{}`: {side} `{m}` never commits a rule in the witness corpus (unreachable / no O1 witness)",
                        r.name
                    ),
                )
                .with_witness(m));
            }
        }
        witnessed.push(r.name.as_str());
    }
    passed(format!(
        "no vacuous law; {} Z3 verdict(s); O1 execution witnesses for {witnessed:?}",
        evidence.z3_laws.len()
    ))
}

// ---------------------------------------------------------------------------------------------
// Q2 hook-tape parity
// ---------------------------------------------------------------------------------------------

/// Pure-hook tape recorded by one execution leg.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HookTapeLeg {
    /// Leg name (`CoreEval`, `Native`, `Wasm`, ...).
    pub leg: String,
    /// Entries in call order.
    pub entries: Vec<TapeEntry>,
}

fn hex8(b: &[u8; 32]) -> String {
    b.iter()
        .take(8)
        .fold(String::with_capacity(16), |mut s, x| {
            use std::fmt::Write as _;
            let _ = write!(s, "{x:02x}");
            s
        })
}

/// `Q2`: every leg's tape satisfies Ackermann congruence, the union of all legs is congruent,
/// and every leg made the same set of `(fn_id, args_hash)` calls.
///
/// # Errors
///
/// Returns `AckermannViolation` or a cross-leg divergence.
pub fn q2_hook_tape_parity(legs: &[HookTapeLeg]) -> GateResult {
    if legs.len() < 2 {
        return Err(GateFailure::new(
            GateId::Q2,
            BlameTarget::Toolchain,
            format!("hook-tape parity needs at least 2 legs, got {}", legs.len()),
        ));
    }
    for leg in legs {
        if let Err(v) = verify_ackermann_congruence(&leg.entries) {
            return Err(GateFailure::new(
                GateId::Q2,
                BlameTarget::HookTape,
                format!("AckermannViolation on leg `{}`: {v}", leg.leg),
            )
            .with_witness(format!(
                "{}: fn {} calls #{} and #{}",
                leg.leg, v.fn_id, v.first_index, v.conflicting_index
            )));
        }
    }
    let merged: Vec<TapeEntry> = legs
        .iter()
        .flat_map(|l| l.entries.iter().copied())
        .collect();
    if let Err(v) = verify_ackermann_congruence(&merged) {
        let leg_of = |idx: usize| {
            let mut start = 0;
            for l in legs {
                if idx < start + l.entries.len() {
                    return l.leg.as_str();
                }
                start += l.entries.len();
            }
            "?"
        };
        return Err(GateFailure::new(
            GateId::Q2,
            BlameTarget::HookTape,
            format!(
                "AckermannViolation across legs `{}` and `{}`: {v}",
                leg_of(v.first_index),
                leg_of(v.conflicting_index)
            ),
        )
        .with_witness(format!("fn {} args {}", v.fn_id, hex8(&v.args_hash))));
    }
    let keys = |l: &HookTapeLeg| -> BTreeSet<(u32, [u8; 32])> {
        l.entries.iter().map(|e| (e.fn_id, e.args_hash)).collect()
    };
    let reference = keys(&legs[0]);
    if let Some(other) = legs[1..].iter().find(|l| keys(l) != reference) {
        return Err(GateFailure::new(
            GateId::Q2,
            BlameTarget::HookTape,
            format!(
                "legs `{}` and `{}` made different pure-hook calls",
                legs[0].leg, other.leg
            ),
        ));
    }
    passed(format!(
        "{} leg(s), {} distinct congruent hook call(s)",
        legs.len(),
        reference.len()
    ))
}

// ---------------------------------------------------------------------------------------------
// Q3 ΔUB = 0
// ---------------------------------------------------------------------------------------------

/// One differential run for the `ΔUB` audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UbObservation {
    /// Case identifier.
    pub case: String,
    /// Specification outcome.
    pub spec: KayoRun<Val>,
    /// Implementation outcome.
    pub impl_run: KayoRun<Val>,
}

/// `Q3`: `ΔUB = 0`. An implementation `undef(l)` is acceptable only where the specification
/// is itself `undef`, or where `l` is scoped by the refinement's `allow_undef` and the
/// specification did not specify a `fail`. The unlabelled catch-all `undef` may not be allowed.
///
/// # Errors
///
/// Returns the first undeclared widening, `fail`→`undef` rewrite, or unscoped allowance.
pub fn q3_delta_ub(
    core: &CoreProgram,
    refinement_name: &str,
    interner: &CodeInterner,
    observations: &[UbObservation],
) -> GateResult {
    let r = refinement(core, GateId::Q3, refinement_name)?;
    let allowed: BTreeSet<&str> = r.allow_undef.iter().map(String::as_str).collect();
    if allowed.contains("undef") || allowed.contains("_") || allowed.contains("*") {
        return Err(GateFailure::new(
            GateId::Q3,
            BlameTarget::SpecContract,
            format!("refinement `{}` allows unscoped `undef`", r.name),
        ));
    }
    let label = |l: u16| interner.undef_name(l).unwrap_or("<unknown>").to_owned();
    let mut declared = BTreeSet::new();
    let mut absorbed = 0usize;
    for o in observations {
        let KayoRun::Done(KayoOut::Undef(l)) = &o.impl_run else {
            continue;
        };
        let name = label(*l);
        match &o.spec {
            KayoRun::Exhausted(_) => {}
            KayoRun::Done(KayoOut::Undef(_)) => absorbed += 1,
            KayoRun::Done(KayoOut::Fail(c)) => {
                let blame = if allowed.contains(name.as_str()) {
                    BlameTarget::SpecContract
                } else {
                    BlameTarget::ImplCode
                };
                return Err(GateFailure::new(
                    GateId::Q3,
                    blame,
                    format!(
                        "implementation turns specified `fail({})` into `undef({name})`",
                        interner.fail_name(*c).unwrap_or("<unknown>")
                    ),
                )
                .with_witness(o.case.clone()));
            }
            KayoRun::Done(_) if allowed.contains(name.as_str()) => {
                declared.insert(name);
            }
            KayoRun::Done(spec) => {
                return Err(GateFailure::new(
                    GateId::Q3,
                    BlameTarget::ImplCode,
                    format!(
                        "undeclared UB widening: implementation raises `undef({name})` where the specification yields {spec:?} (allow_undef = {:?})",
                        r.allow_undef
                    ),
                )
                .with_witness(o.case.clone()));
            }
        }
    }
    let unused: Vec<&&str> = allowed.iter().filter(|a| !declared.contains(**a)).collect();
    passed(format!(
        "ΔUB = 0: {absorbed} absorbed by spec undef, declared widenings {declared:?}, unused allow_undef {unused:?}"
    ))
}

// ---------------------------------------------------------------------------------------------
// Q4 branch coverage floor
// ---------------------------------------------------------------------------------------------

/// `Q4`: every unified branch is covered, Z3-proven dead, or explicitly waived (owner + expiry).
///
/// # Errors
///
/// Returns the uncovered branches (with the Stage 5 handoff size).
pub fn q4_branch_coverage(report: &CoverageFloorReport) -> GateResult {
    let (covered, dead, waived, uncovered) = report.counts();
    if let Some(first) = report.uncovered().first() {
        return Err(GateFailure::new(
            GateId::Q4,
            BlameTarget::SpecContract,
            format!(
                "{uncovered} branch(es) neither covered, Z3-proven dead, nor waived; {} handed off to Stage 5 kayo-fuzz",
                report.handoff.entries.len()
            ),
        )
        .with_witness(*first));
    }
    if report.rows.is_empty() {
        return Ok(StageOutcome::Skipped {
            reason: "no branches in slice".to_owned(),
        });
    }
    passed(format!(
        "{covered} covered, {dead} Z3-dead, {waived} waived, 0 uncovered"
    ))
}

// ---------------------------------------------------------------------------------------------
// Q5 mutation kills
// ---------------------------------------------------------------------------------------------

/// Kill counts of one mutant origin.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MutationKillCounts {
    /// Mutants evaluated.
    pub total: usize,
    /// Mutants killed.
    pub killed: usize,
    /// Surviving mutant tags.
    pub survivors: Vec<String>,
    /// Mutants without a conclusive verdict (count as survivors).
    pub inconclusive: Vec<String>,
}

impl From<&MutationKillReport> for MutationKillCounts {
    fn from(r: &MutationKillReport) -> Self {
        Self {
            total: r.total,
            killed: r.killed,
            survivors: r.survived.clone(),
            inconclusive: r.inconclusive.keys().cloned().collect(),
        }
    }
}

/// Minimum implementation mutant kill rate in percent.
pub const IMPL_KILL_FLOOR_PERCENT: usize = 90;

/// `Q5`: 100% of specification and relation mutants and at least
/// [`IMPL_KILL_FLOOR_PERCENT`]% of implementation mutants are killed. Inconclusive mutants count
/// as survivors. A specification without any mutant fails closed.
///
/// # Errors
///
/// Returns the first surviving specification/relation mutant or the impl kill-rate shortfall.
pub fn q5_mutation_kills(counts: &BTreeMap<MutantOrigin, MutationKillCounts>) -> GateResult {
    let empty = MutationKillCounts::default();
    let spec = counts.get(&MutantOrigin::Spec).unwrap_or(&empty);
    if spec.total == 0 {
        return Err(GateFailure::new(
            GateId::Q5,
            BlameTarget::SpecContract,
            "no specification mutants were evaluated",
        ));
    }
    for (origin, blame) in [
        (MutantOrigin::Spec, BlameTarget::SpecContract),
        (MutantOrigin::Relation, BlameTarget::RefinementMap),
    ] {
        let c = counts.get(&origin).unwrap_or(&empty);
        if let Some(s) = c.survivors.iter().chain(&c.inconclusive).next() {
            return Err(GateFailure::new(
                GateId::Q5,
                blame,
                format!(
                    "{} of {} {origin:?} mutant(s) survive; 100% must be killed",
                    c.survivors.len() + c.inconclusive.len(),
                    c.total
                ),
            )
            .with_witness(s.clone()));
        }
    }
    let imp = counts.get(&MutantOrigin::Impl).unwrap_or(&empty);
    let imp_killed = imp
        .total
        .saturating_sub(imp.survivors.len() + imp.inconclusive.len());
    if imp_killed * 100 < IMPL_KILL_FLOOR_PERCENT * imp.total {
        return Err(GateFailure::new(
            GateId::Q5,
            BlameTarget::SpecContract,
            format!(
                "implementation mutant kill rate {imp_killed}/{} is below {IMPL_KILL_FLOOR_PERCENT}%",
                imp.total
            ),
        )
        .with_witness(imp.survivors.first().cloned().unwrap_or_default()));
    }
    let rel = counts.get(&MutantOrigin::Relation).unwrap_or(&empty);
    passed(format!(
        "spec {}/{}, relation {}/{}, impl {imp_killed}/{} killed",
        spec.killed, spec.total, rel.killed, rel.total, imp.total
    ))
}

// ---------------------------------------------------------------------------------------------
// Q6 constant-time canaries
// ---------------------------------------------------------------------------------------------

/// Constant-time claim: the root-owned `pub transparent fn` disclosure projection and the
/// secrets the contract promises never to leak.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CtClaim {
    /// Disclosure function (`disclosed(s)`).
    pub disclosure_fn: String,
    /// Machine whose rules must be constant-time in the secrets.
    pub machine: Option<String>,
    /// Root-declared secret tape / field names.
    pub secrets: BTreeSet<String>,
}

/// The four constant-time canaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CtCanary {
    /// The disclosure reads a declared secret (e.g. bijective `disclosed(s) = s.key + 1`), or
    /// the claim has no secret at all.
    VacuousDisclosure,
    /// The disclosure's value changes when only secrets change.
    DisclosureSecretSensitivity,
    /// A guard, `if`, `match`, or short-circuit operator depends on a secret.
    BranchOnSecret,
    /// A variable-time primitive or a lookup is indexed by a secret.
    VariableTimeOnSecret,
}

fn ct_fail(canary: CtCanary, blame: BlameTarget, detail: &str, witness: String) -> GateFailure {
    GateFailure::new(GateId::Q6, blame, format!("CT canary {canary:?}: {detail}"))
        .with_witness(witness)
}

fn fields_read(core: &CoreProgram, fn_name: &str) -> BTreeSet<String> {
    fn walk(e: &Expr, out: &mut BTreeSet<String>, callees: &mut Vec<String>) {
        match e {
            Expr::Field { field, .. } => {
                out.insert(field.clone());
            }
            Expr::Call {
                target: CalleeTarget::Fn(_),
                callee,
                ..
            } => callees.push(callee.clone()),
            _ => {}
        }
        for_each_child(e, &mut |c| walk(c, out, callees));
    }
    let mut out = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut work = vec![fn_name.to_owned()];
    while let Some(name) = work.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some(f) = core.fns.iter().find(|f| f.name == name) {
            walk(&f.body, &mut out, &mut work);
        }
    }
    out
}

fn scalar_val(ty: &TypeExpr, n: u8) -> Option<Val> {
    let w = match ty {
        TypeExpr::Bool => return Some(Val::Bool(n % 2 == 1)),
        TypeExpr::U8 => IntWidth::U8,
        TypeExpr::U16 => IntWidth::U16,
        TypeExpr::U32 => IntWidth::U32,
        TypeExpr::U64 => IntWidth::U64,
        TypeExpr::I64 => IntWidth::I64,
        _ => return None,
    };
    Some(Val::Int(w, i128::from(n)))
}

/// Evaluates the disclosure on states that differ only in secret fields; `None` when the
/// parameter is not a struct of scalar fields.
fn secret_sensitivity(core: &CoreProgram, claim: &CtClaim) -> Option<Result<usize, String>> {
    let f = core.fns.iter().find(|f| f.name == claim.disclosure_fn)?;
    let [param] = f.params.as_slice() else {
        return None;
    };
    let TypeExpr::Named(sname, _) = &param.ty else {
        return None;
    };
    let s = core.structs.iter().find(|s| &s.name == sname)?;
    if !s.fields.iter().any(|fd| claim.secrets.contains(&fd.name)) {
        return None;
    }
    let make = |variant: u8| -> Option<Val> {
        let mut fields = BTreeMap::new();
        for fd in &s.fields {
            let n = if claim.secrets.contains(&fd.name) {
                variant
            } else {
                0
            };
            fields.insert(fd.name.clone(), scalar_val(&fd.ty, n)?);
        }
        Some(Val::Struct(sname.clone(), fields))
    };
    let mut outcomes: BTreeMap<String, u8> = BTreeMap::new();
    for variant in [0u8, 1, 2, 7] {
        let arg = make(variant)?;
        let (out, _, _) =
            eval_fn_with_coverage(core, &claim.disclosure_fn, vec![arg], &BTreeMap::new());
        let rendered = match out {
            EvalOutcome::Finished(v) => format!("{v:?}"),
            other => format!("{other:?}"),
        };
        outcomes.entry(rendered).or_insert(variant);
    }
    Some(if outcomes.len() > 1 {
        let shown: Vec<String> = outcomes
            .iter()
            .take(2)
            .map(|(o, v)| format!("secrets={v} ↦ {o}"))
            .collect();
        Err(shown.join(" vs "))
    } else {
        Ok(4)
    })
}

fn pat_binders(p: &Pat, out: &mut BTreeSet<u32>) {
    match p {
        Pat::Bind(v) | Pat::EqVar(v) => {
            out.insert(v.id);
        }
        Pat::At(v, inner) => {
            out.insert(v.id);
            pat_binders(inner, out);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
            pat_binders(a, out);
            pat_binders(b, out);
        }
        Pat::Some(i) | Pat::Ok(i) | Pat::Err(i) | Pat::ListSingle(i) => pat_binders(i, out),
        Pat::Ctor { args, .. } => args.iter().for_each(|a| pat_binders(a, out)),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => pat_binders(p, out),
                    FieldPat::Shorthand(v) => {
                        out.insert(v.id);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        _ => {}
    }
}

fn reads(e: &Expr, tainted: &BTreeSet<u32>) -> bool {
    if let Expr::Var(v, _) = e
        && tainted.contains(&v.id)
    {
        return true;
    }
    let mut hit = false;
    for_each_child(e, &mut |c| hit = hit || reads(c, tainted));
    hit
}

const fn variable_time(op: BinOp) -> bool {
    matches!(op, BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr)
}

fn indexing_callee(name: &str) -> bool {
    let leaf = name.rsplit("::").next().unwrap_or(name);
    matches!(
        leaf,
        "get" | "nth" | "index" | "at" | "lookup" | "contains" | "contains_key"
    )
}

/// Secret-flow analysis of one declaration body.
struct Taint<'a> {
    core: &'a CoreProgram,
    owner: String,
    tainted: BTreeSet<u32>,
    calls: Vec<(String, BTreeSet<usize>)>,
}

impl Taint<'_> {
    fn bind_let(&mut self, pat: &Pat, value: &Expr) {
        if reads(value, &self.tainted) {
            pat_binders(pat, &mut self.tainted);
        }
    }

    fn check(&mut self, e: &Expr) -> Result<(), GateFailure> {
        match e {
            Expr::Let {
                pat, value, body, ..
            } => {
                self.check(value)?;
                self.bind_let(pat, value);
                return self.check(body);
            }
            Expr::If { cond, .. } if reads(cond, &self.tainted) => {
                return Err(ct_fail(
                    CtCanary::BranchOnSecret,
                    BlameTarget::ImplCode,
                    &format!("`if` in `{}` branches on a secret", self.owner),
                    self.owner.clone(),
                ));
            }
            Expr::Match { scrutinee, .. } if reads(scrutinee, &self.tainted) => {
                return Err(ct_fail(
                    CtCanary::BranchOnSecret,
                    BlameTarget::ImplCode,
                    &format!("`match` in `{}` branches on a secret", self.owner),
                    self.owner.clone(),
                ));
            }
            Expr::Binary {
                op,
                mode: BinaryMode::Logical,
                lhs,
                ..
            } if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies)
                && reads(lhs, &self.tainted) =>
            {
                return Err(ct_fail(
                    CtCanary::BranchOnSecret,
                    BlameTarget::ImplCode,
                    &format!(
                        "short-circuit operator in `{}` branches on a secret",
                        self.owner
                    ),
                    self.owner.clone(),
                ));
            }
            Expr::Binary { op, lhs, rhs, .. }
                if variable_time(*op)
                    && (reads(lhs, &self.tainted) || reads(rhs, &self.tainted)) =>
            {
                return Err(ct_fail(
                    CtCanary::VariableTimeOnSecret,
                    BlameTarget::ImplCode,
                    &format!("variable-time `{op:?}` on a secret in `{}`", self.owner),
                    self.owner.clone(),
                ));
            }
            Expr::Call {
                target,
                callee,
                args,
                ..
            } => {
                let secret_args: BTreeSet<usize> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| reads(a, &self.tainted))
                    .map(|(i, _)| i)
                    .collect();
                if !secret_args.is_empty() {
                    if indexing_callee(callee) {
                        return Err(ct_fail(
                            CtCanary::VariableTimeOnSecret,
                            BlameTarget::ImplCode,
                            &format!("secret-indexed lookup `{callee}` in `{}`", self.owner),
                            self.owner.clone(),
                        ));
                    }
                    if matches!(target, CalleeTarget::Fn(_))
                        && self.core.fns.iter().any(|f| &f.name == callee)
                    {
                        self.calls.push((callee.clone(), secret_args));
                    }
                }
            }
            _ => {}
        }
        let mut res = Ok(());
        for_each_child(e, &mut |c| {
            if res.is_ok() {
                res = self.check(c);
            }
        });
        res
    }
}

fn ct_machine(
    core: &CoreProgram,
    machine: &str,
    secrets: &BTreeSet<String>,
) -> Result<usize, GateFailure> {
    let Some(m) = core.machines.iter().find(|m| m.name == machine) else {
        return Err(GateFailure::new(
            GateId::Q6,
            BlameTarget::SpecContract,
            format!("CT claim names unknown machine `{machine}`"),
        ));
    };
    let mut work: Vec<(String, BTreeSet<usize>)> = Vec::new();
    for r in &m.rules {
        let mut t = Taint {
            core,
            owner: format!("rule::{}::{}", m.name, r.name),
            tainted: BTreeSet::new(),
            calls: Vec::new(),
        };
        for d in &r.diffs {
            if secrets.contains(&d.tape) {
                pat_binders(&d.pat, &mut t.tainted);
            }
        }
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Requires(c) => {
                    if reads(c, &t.tainted) {
                        return Err(ct_fail(
                            CtCanary::BranchOnSecret,
                            BlameTarget::ImplCode,
                            &format!("rule guard of `{}` depends on a secret", t.owner),
                            t.owner.clone(),
                        ));
                    }
                    t.check(c)?;
                }
                WhereClause::Let(p, e) => {
                    t.check(e)?;
                    t.bind_let(p, e);
                }
                WhereClause::Emit(e) => t.check(e)?,
            }
        }
        for d in &r.diffs {
            if let Some(after) = &d.after {
                t.check(after)?;
            }
        }
        if let Some(ret) = &r.ret_expr {
            t.check(ret)?;
        }
        work.append(&mut t.calls);
    }
    let mut seen = BTreeSet::new();
    while let Some((callee, params)) = work.pop() {
        if !seen.insert((callee.clone(), params.clone())) {
            continue;
        }
        let Some(f) = core.fns.iter().find(|f| f.name == callee) else {
            continue;
        };
        let mut t = Taint {
            core,
            owner: format!("fn::{}", f.name),
            tainted: params
                .iter()
                .filter_map(|i| f.params.get(*i).map(|p| p.id))
                .collect(),
            calls: Vec::new(),
        };
        t.check(&f.body)?;
        work.append(&mut t.calls);
    }
    Ok(m.rules.len())
}

/// `Q6`: the four constant-time canaries of a CT claim (`None` = constant time not claimed).
///
/// # Errors
///
/// Returns the first failing canary.
pub fn q6_ct_canaries(core: &CoreProgram, claim: Option<&CtClaim>) -> GateResult {
    let Some(claim) = claim else {
        return passed("constant time not claimed");
    };
    let Some(f) = core.fns.iter().find(|f| f.name == claim.disclosure_fn) else {
        return Err(GateFailure::new(
            GateId::Q6,
            BlameTarget::SpecContract,
            format!("disclosure `{}` is not declared", claim.disclosure_fn),
        ));
    };
    if !f.is_transparent {
        return Err(GateFailure::new(
            GateId::Q6,
            BlameTarget::SpecContract,
            format!("disclosure `{}` must be a `pub transparent fn`", f.name),
        ));
    }
    if claim.secrets.is_empty() {
        return Err(ct_fail(
            CtCanary::VacuousDisclosure,
            BlameTarget::SpecContract,
            "constant-time claim declares no secret",
            claim.disclosure_fn.clone(),
        ));
    }
    let read = fields_read(core, &claim.disclosure_fn);
    if let Some(leak) = read.intersection(&claim.secrets).next() {
        return Err(ct_fail(
            CtCanary::VacuousDisclosure,
            BlameTarget::SpecContract,
            &format!(
                "disclosure `{}` reads declared secret `{leak}` (an invertible disclosure discloses everything)",
                claim.disclosure_fn
            ),
            leak.clone(),
        ));
    }
    let c2 = match secret_sensitivity(core, claim) {
        Some(Err(w)) => {
            return Err(ct_fail(
                CtCanary::DisclosureSecretSensitivity,
                BlameTarget::SpecContract,
                &format!(
                    "disclosure `{}` varies with secrets only",
                    claim.disclosure_fn
                ),
                w,
            ));
        }
        Some(Ok(n)) => format!("{n} secret variants agree"),
        None => "static field-read fallback".to_owned(),
    };
    let rules = match &claim.machine {
        Some(m) => ct_machine(core, m, &claim.secrets)?,
        None => 0,
    };
    passed(format!(
        "4/4 CT canaries: disclosure reads {read:?} ∌ secrets; {c2}; {rules} rule(s) free of secret branches and variable-time ops"
    ))
}

// ---------------------------------------------------------------------------------------------
// Q7 6-tuple & sidecar discipline
// ---------------------------------------------------------------------------------------------

/// Sidecar premise discharge claimed by a submission.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SidecarDischarge {
    /// Sidecar theorem (`thm_e2e_discharged_*`).
    pub theorem: String,
    /// Premise it discharges.
    pub premise: String,
    /// Status the submission claims for the premise.
    pub claimed: PremiseStatus,
}

/// Evidence of one submission for `Q7`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofLaneSubmission {
    /// Lean package root.
    pub package: String,
    /// Lane the submission claims.
    pub lane: SubmissionLane,
    /// Frozen 6-tuple of the challenge.
    pub expected: FrozenSixTuple,
    /// 6-tuple recomputed by the trusted harness.
    pub recomputed: FrozenSixTuple,
    /// Changed Lean files.
    pub changed_files: Vec<ProofFile>,
    /// Regenerated `Pkg/Challenge.lean`.
    pub challenge_source: String,
    /// Constants of the frozen statement cone.
    pub stmt_cone: BTreeSet<String>,
    /// `#[proof_only] relation` Lean names.
    pub proof_only: Vec<String>,
    /// Claimed sidecar discharges.
    pub sidecars: Vec<SidecarDischarge>,
    /// Theorems accepted by this comparator run.
    pub accepted_theorems: BTreeSet<String>,
}

/// Prefix every sidecar discharge theorem must carry.
pub const SIDECAR_THEOREM_PREFIX: &str = "thm_e2e_discharged";

fn path_blame(pkg: &str, path: &str) -> BlameTarget {
    let p = path.replace('\\', "/");
    if p == format!("{pkg}/Impl.lean") || p.starts_with(&format!("{pkg}/Impl/")) {
        BlameTarget::ImplCode
    } else if p == format!("{pkg}/Spec.lean")
        || p == format!("{pkg}/Challenge.lean")
        || p.starts_with(&format!("{pkg}/Spec/"))
    {
        BlameTarget::SpecContract
    } else if p.contains("/Sidecar/") {
        BlameTarget::SidecarProof
    } else {
        BlameTarget::ProofScript
    }
}

/// `Q7`: `#[proof_only] relation`s never occur in the frozen statement, proof-only submissions
/// touch only proof paths and leave the 6-tuple unchanged, every changed file passes the
/// banned-construct / scoped-`simp` policy, and a premise is `Proved` only by a
/// `thm_e2e_discharged*` theorem accepted in the same comparator run.
///
/// # Errors
///
/// Returns the first discipline violation.
pub fn q7_six_tuple_discipline(sub: &ProofLaneSubmission) -> GateResult {
    let pkg = sub.package.as_str();
    if let Some(r) = sub.stmt_cone.iter().find(|c| sub.proof_only.contains(c)) {
        return Err(GateFailure::new(
            GateId::Q7,
            BlameTarget::SpecContract,
            format!("#[proof_only] relation `{r}` occurs in the frozen statement cone (R := False exploit)"),
        )
        .with_witness(r.clone()));
    }
    let leaked = proof_only_mentions(&sub.challenge_source, pkg, &sub.proof_only);
    if let Some(r) = leaked.first() {
        return Err(GateFailure::new(
            GateId::Q7,
            BlameTarget::SpecContract,
            format!("{pkg}/Challenge.lean names #[proof_only] relation(s) {leaked:?}"),
        )
        .with_witness(r.clone()));
    }
    if sub.lane == SubmissionLane::ProofOnly {
        if let Some(f) = sub
            .changed_files
            .iter()
            .find(|f| !proof_only_path(pkg, &f.path))
        {
            return Err(GateFailure::new(
                GateId::Q7,
                path_blame(pkg, &f.path),
                format!(
                    "proof-only lane edited `{}` outside Pkg.Proofs.* / Pkg.Sidecar.Proofs.*",
                    f.path
                ),
            )
            .with_witness(f.path.clone()));
        }
        if let Some(f) = six_tuple_drift_failure(GateId::Q7, &sub.expected.drift(&sub.recomputed)) {
            return Err(f);
        }
    }
    for f in &sub.changed_files {
        let violations = proof_source_violations(&f.path, &f.source);
        if let Some(v) = violations.first() {
            return Err(GateFailure::new(
                GateId::Q7,
                path_blame(pkg, &f.path),
                format!("{} policy violation(s) in `{}`", violations.len(), f.path),
            )
            .with_witness(v.clone()));
        }
    }
    for s in &sub.sidecars {
        let leaf = s.theorem.rsplit('.').next().unwrap_or(&s.theorem);
        if !leaf.starts_with(SIDECAR_THEOREM_PREFIX) {
            return Err(GateFailure::new(
                GateId::Q7,
                BlameTarget::SidecarProof,
                format!(
                    "sidecar theorem `{}` for premise `{}` is not a `{SIDECAR_THEOREM_PREFIX}*` theorem",
                    s.theorem, s.premise
                ),
            )
            .with_witness(s.theorem.clone()));
        }
        if s.claimed == PremiseStatus::Proved && !sub.accepted_theorems.contains(&s.theorem) {
            return Err(GateFailure::new(
                GateId::Q7,
                BlameTarget::PremiseLedger,
                format!(
                    "premise `{}` claimed Proved but `{}` was not accepted in this comparator run",
                    s.premise, s.theorem
                ),
            )
            .with_witness(s.premise.clone()));
        }
    }
    passed(format!(
        "{:?} lane: {} file(s), statement cone free of {} proof-only relation(s), {} sidecar(s) consistent",
        sub.lane,
        sub.changed_files.len(),
        sub.proof_only.len(),
        sub.sidecars.len()
    ))
}

// ---------------------------------------------------------------------------------------------
// Suite
// ---------------------------------------------------------------------------------------------

/// Evidence for all adequacy gates. A missing input fails its gate closed.
#[derive(Clone, Debug)]
pub struct AdequacyInputs<'a> {
    /// Sealed program containing the refinement.
    pub core: &'a CoreProgram,
    /// Refinement under audit.
    pub refinement: String,
    /// `Q0` witnesses.
    pub observations: Option<Vec<ObservationSample>>,
    /// `Q1` evidence.
    pub non_vacuity: Option<NonVacuityEvidence>,
    /// `Q2` tapes.
    pub hook_tapes: Option<Vec<HookTapeLeg>>,
    /// `Q3` code interner.
    pub interner: CodeInterner,
    /// `Q3` runs.
    pub ub: Option<Vec<UbObservation>>,
    /// `Q4` classification.
    pub coverage: Option<CoverageFloorReport>,
    /// `Q5` kill counts.
    pub mutation: Option<BTreeMap<MutantOrigin, MutationKillCounts>>,
    /// `Q6` claim (`None` = constant time not claimed).
    pub ct: Option<CtClaim>,
    /// `Q7` submission.
    pub submission: Option<ProofLaneSubmission>,
}

/// Results of every adequacy gate.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdequacyReport {
    /// Per-gate results in `Q0`…`Q7` order.
    pub results: Vec<(GateId, GateResult)>,
}

impl AdequacyReport {
    /// First failing gate.
    #[must_use]
    pub fn first_failure(&self) -> Option<&GateFailure> {
        self.results.iter().find_map(|(_, r)| r.as_ref().err())
    }

    /// Gates that passed (or had nothing to check).
    #[must_use]
    pub fn passed_gates(&self) -> BTreeSet<GateId> {
        self.results
            .iter()
            .filter(|(_, r)| r.is_ok())
            .map(|(g, _)| *g)
            .collect()
    }

    /// Whether all eight gates passed.
    #[must_use]
    pub fn all_passed(&self) -> bool {
        self.passed_gates().len() == GateId::ADEQUACY.len()
    }
}

fn missing(gate: GateId) -> GateResult {
    Err(GateFailure::new(
        gate,
        BlameTarget::SpecContract,
        "no adequacy evidence supplied (fail closed)",
    ))
}

/// Runs `Q0`–`Q7`.
#[must_use]
pub fn run_adequacy_gates(inputs: &AdequacyInputs<'_>) -> AdequacyReport {
    let core = inputs.core;
    let name = inputs.refinement.as_str();
    let results = vec![
        (
            GateId::Q0,
            inputs.observations.as_ref().map_or_else(
                || missing(GateId::Q0),
                |s| q0_observation_collapse(core, name, s),
            ),
        ),
        (
            GateId::Q1,
            inputs
                .non_vacuity
                .as_ref()
                .map_or_else(|| missing(GateId::Q1), |e| q1_non_vacuity(core, e)),
        ),
        (
            GateId::Q2,
            inputs
                .hook_tapes
                .as_ref()
                .map_or_else(|| missing(GateId::Q2), |t| q2_hook_tape_parity(t)),
        ),
        (
            GateId::Q3,
            inputs.ub.as_ref().map_or_else(
                || missing(GateId::Q3),
                |o| q3_delta_ub(core, name, &inputs.interner, o),
            ),
        ),
        (
            GateId::Q4,
            inputs
                .coverage
                .as_ref()
                .map_or_else(|| missing(GateId::Q4), q4_branch_coverage),
        ),
        (
            GateId::Q5,
            inputs
                .mutation
                .as_ref()
                .map_or_else(|| missing(GateId::Q5), q5_mutation_kills),
        ),
        (GateId::Q6, q6_ct_canaries(core, inputs.ct.as_ref())),
        (
            GateId::Q7,
            inputs
                .submission
                .as_ref()
                .map_or_else(|| missing(GateId::Q7), q7_six_tuple_discipline),
        ),
    ];
    AdequacyReport { results }
}

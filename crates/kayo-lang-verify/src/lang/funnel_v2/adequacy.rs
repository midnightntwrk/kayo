//! Contract adequacy gates `Q0`–`Q7`, mandatory on every contract edit (any 6-tuple change).
//!
//! Each gate is a pure kernel over sealed Core-IR plus recorded evidence, failing closed with a
//! [`GateFailure`] at its own [`GateId`]. `kayo-lang-flow`'s `audit::adequacy_v2` feeds these
//! kernels from the audit engine (`law_antecedents`, `mutant_dominators`, rich coverage).

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use std::fs;
use std::io;
use std::path::Path;

use super::super::backend::lean::audit::{PremiseStatus, verify_refine_challenge};
use super::super::backend::lean::v2::{V2Manifest, proof_only_mentions};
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
    CoreProgram, CoreRefinement, Expr, IntWidth, LawBody, LawDecl, TypeExpr,
};
use crate::lang::val::{CodeInterner, EvalOutcome, KayoOut, KayoRun, Val};
use kayo_hooks::tape::{TapeEntry, TapeMode, TapeSnapshot, verify_ackermann_congruence};

mod ct;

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
    if matches!(&r.observes, crate::lang::core_ir::ObservationSelection::Explicit(names) if names.is_empty()) {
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
    let obs_label = match &r.observes {
        crate::lang::core_ir::ObservationSelection::Default => "default (all rules)".to_owned(),
        crate::lang::core_ir::ObservationSelection::Explicit(names) => format!("{names:?}"),
    };
    if by_obs.len() == 1 {
        let (obs, merged) = by_obs.iter().next().map_or(("", 0), |(o, m)| (*o, m.len()));
        let cases: Vec<&str> = samples.iter().take(2).map(|s| s.case.as_str()).collect();
        return Err(GateFailure::new(
            GateId::Q0,
            BlameTarget::SpecContract,
            format!(
                "observation projection of `{}` (observes {obs_label}) is constant `{obs}` over {merged} distinct specification outcomes",
                r.name
            ),
        )
        .with_witness(cases.join(" vs ")));
    }
    passed(format!(
        "{} distinct specification outcome(s) map to {} distinct observation(s) via {obs_label}",
        outcomes.len(),
        by_obs.len()
    ))
}

fn expr_is_closed(e: &Expr) -> bool {
    if matches!(e, Expr::Var(_, _) | Expr::Try { .. }) {
        return false;
    }
    let mut closed = true;
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        if closed && !expr_is_closed(child) {
            closed = false;
        }
    });
    closed
}

fn collect_closed_rule_args(
    e: &Expr,
    trace_ty: &crate::lang::core_ir::CoreTy,
    method: &str,
    arity: usize,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<Vec<Expr>>,
) {
    if let Expr::MethodCall {
        base,
        method: m,
        args,
        result_ty,
    } = e
        && m == method
        && args.len() == arity
        && (base.ty() == trace_ty || result_ty == trace_ty)
        && args.iter().all(expr_is_closed)
    {
        let key = format!("{args:?}");
        if seen.insert(key) {
            out.push(args.clone());
        }
    }
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        collect_closed_rule_args(child, trace_ty, method, arity, seen, out);
    });
}

/// Projects every specification witness of `refinement_name` through its `observes` set by real
/// `CoreEval` runs.
///
/// A witness is a named `test` whose body is a `Trace` of the specification machine. Its full
/// outcome is the final step (tapes, state, event). Each observed rule is evaluated on that trace
/// in a probe program where the rule also emits its return value, and the emitted event is the
/// observation; an observed rule without a return value is observed by its final event.
/// Parameterized observed rules project using every distinct closed argument tuple seen calling
/// that rule across the `Trace<SpecMachine>` witnesses.
///
/// # Errors
///
/// Fails closed when the refinement or its specification machine is unknown, when there is no
/// witness trace, when an observed member is not a rule of the machine, when a parameterized
/// observed rule has no closed witness call arguments, or when an evaluation is incomplete.
#[expect(
    clippy::too_many_lines,
    reason = "resolves the observed rules, builds one probe program, and renders every witness"
)]
pub fn collect_q0_observations(
    core: &CoreProgram,
    refinement_name: &str,
) -> Result<Vec<ObservationSample>, GateFailure> {
    use crate::lang::core_ir::{CoreTy, MachineRef, WhereClause};
    let fail = |blame, detail: String| GateFailure::new(GateId::Q0, blame, detail);
    let r = refinement(core, GateId::Q0, refinement_name)?;
    let machine = machine_name(&r.spec_ty).ok_or_else(|| {
        fail(
            BlameTarget::SpecContract,
            "specification is not a machine".to_owned(),
        )
    })?;
    let Some(mi) = core.machines.iter().position(|m| m.name == machine) else {
        return Err(fail(
            BlameTarget::SpecContract,
            format!("specification machine `{machine}` is not declared"),
        ));
    };
    let trace_ty = CoreTy::Trace(MachineRef::plain(machine.to_owned()));
    let witnesses: Vec<_> = core
        .tests
        .iter()
        .filter(|t| t.body.ty() == &trace_ty)
        .collect();
    if witnesses.is_empty() {
        return Err(fail(
            BlameTarget::SpecContract,
            format!(
                "no `test` yields a `Trace<{machine}>` witness for refinement `{}`",
                r.name
            ),
        ));
    }
    let mut observed: Vec<(usize, String, Vec<Vec<Expr>>)> = Vec::new();
    match &r.observes {
        crate::lang::core_ir::ObservationSelection::Explicit(names) if names.is_empty() => {
            return Err(fail(
                BlameTarget::SpecContract,
                format!(
                    "refinement `{}` declares `observes = {{}}`: every specification outcome is observationally equal",
                    r.name
                ),
            )
            .with_witness("observes = {}"));
        }
        crate::lang::core_ir::ObservationSelection::Explicit(names) => {
            for o in names {
                let Some(ri) = core.machines[mi]
                    .rules
                    .iter()
                    .position(|rule| &rule.name == o)
                else {
                    return Err(fail(
                        BlameTarget::SpecContract,
                        format!("observed member `{o}` is not a rule of `{machine}`"),
                    ));
                };
                let rule = &core.machines[mi].rules[ri];
                let arity = usize::from(rule.input.is_some()) + rule.extra_inputs.len();
                let arg_lists = if arity == 0 {
                    vec![Vec::new()]
                } else {
                    let mut seen = BTreeSet::new();
                    let mut lists = Vec::new();
                    for w in &witnesses {
                        collect_closed_rule_args(&w.body, &trace_ty, o, arity, &mut seen, &mut lists);
                    }
                    if lists.is_empty() {
                        return Err(fail(
                            BlameTarget::SpecContract,
                            format!(
                                "observed rule `{machine}::{o}` takes inputs, and no `Trace<{machine}>` witness calls `{o}` with closed arguments for Q0 projection"
                            ),
                        ));
                    }
                    lists
                };
                observed.push((ri, o.clone(), arg_lists));
            }
        }
        crate::lang::core_ir::ObservationSelection::Default => {
            let mut seen_names = BTreeSet::new();
            for (ri, rule) in core.machines[mi].rules.iter().enumerate() {
                let is_input = rule.has_input_parens || rule.input.is_some();
                if !is_input || !seen_names.insert(rule.name.as_str()) {
                    continue;
                }
                let arity = usize::from(rule.input.is_some()) + rule.extra_inputs.len();
                let arg_lists = if arity == 0 {
                    vec![Vec::new()]
                } else {
                    let mut seen = BTreeSet::new();
                    let mut lists = Vec::new();
                    for w in &witnesses {
                        collect_closed_rule_args(
                            &w.body,
                            &trace_ty,
                            &rule.name,
                            arity,
                            &mut seen,
                            &mut lists,
                        );
                    }
                    if lists.is_empty() {
                        continue;
                    }
                    lists
                };
                observed.push((ri, rule.name.clone(), arg_lists));
            }
        }
    }
    let step = |base: Expr| Expr::Field {
        base: Box::new(base),
        field: "last".to_owned(),
        result_ty: CoreTy::Step(MachineRef::plain(machine.to_owned())),
    };
    let probe = core
        .try_reseal(|d| {
            let m = &mut d.machines[mi];
            for (ri, _, _) in &observed {
                let rule = &mut m.rules[*ri];
                if let Some(ret) = rule.ret_expr.clone()
                    && !rule
                        .where_clauses
                        .iter()
                        .any(|w| matches!(w, WhereClause::Emit(_)))
                {
                    rule.where_clauses.push(WhereClause::Emit(ret));
                }
            }
            let mut tests = Vec::new();
            for w in &witnesses {
                let mut whole = (*w).clone();
                whole.name = format!("{}#outcome", w.name);
                whole.body = step(w.body.clone());
                tests.push(whole);
                for (_, o, arg_lists) in &observed {
                    for (ai, call_args) in arg_lists.iter().enumerate() {
                        let mut t = (*w).clone();
                        t.name = if call_args.is_empty() {
                            format!("{}#{o}", w.name)
                        } else {
                            format!("{}#{o}#{ai}", w.name)
                        };
                        t.body = step(Expr::MethodCall {
                            base: Box::new(w.body.clone()),
                            method: o.clone(),
                            args: call_args.clone(),
                            result_ty: trace_ty.clone(),
                        });
                        tests.push(t);
                    }
                }
            }
            d.tests = tests;
        })
        .map_err(|e| {
            fail(
                BlameTarget::Toolchain,
                format!("Q0 probe program does not seal: {e:?}"),
            )
        })?;
    let outcomes: BTreeMap<String, EvalOutcome> =
        crate::lang::core_eval::eval_program_all_tests(&probe)
            .into_iter()
            .collect();
    let render = |name: &str, project_event: bool| -> Result<String, GateFailure> {
        match outcomes.get(name) {
            Some(EvalOutcome::Finished(Val::Step(step))) if project_event => {
                let event = &step.event;
                Ok(format!("{event:?}"))
            }
            Some(EvalOutcome::Finished(v)) => Ok(format!("{v:?}")),
            Some(EvalOutcome::Refused(reason)) => Ok(format!("refused({reason})")),
            Some(EvalOutcome::Incomplete { reason }) => Err(fail(
                BlameTarget::Toolchain,
                format!("witness `{name}` is incomplete ({reason}); Q0 fails closed"),
            )),
            Some(EvalOutcome::SoundnessFault { reason }) => Err(fail(
                BlameTarget::Toolchain,
                format!("witness `{name}` has a soundness fault: {reason}"),
            )),
            None => Err(fail(
                BlameTarget::Toolchain,
                format!("witness `{name}` was not evaluated"),
            )),
        }
    };
    let mut samples = Vec::new();
    for w in &witnesses {
        let outcome_name = format!("{}#outcome", w.name);
        if matches!(outcomes.get(&outcome_name), Some(EvalOutcome::Refused(_))) {
            continue;
        }
        let spec_outcome = render(&outcome_name, false)?;
        let observed_str = if observed.is_empty() {
            // Default observation on a machine with no probeable input rules observes the step
            // event directly.
            render(&outcome_name, true)?
        } else {
            let mut parts = Vec::new();
            for (_, o, arg_lists) in &observed {
                for (ai, call_args) in arg_lists.iter().enumerate() {
                    if call_args.is_empty() {
                        parts.push(format!("{o}={}", render(&format!("{}#{o}", w.name), true)?));
                    } else {
                        parts.push(format!(
                            "{o}#{ai}={}",
                            render(&format!("{}#{o}#{ai}", w.name), true)?
                        ));
                    }
                }
            }
            parts.join("; ")
        };
        samples.push(ObservationSample {
            case: w.name.clone(),
            spec_outcome,
            observed: observed_str,
        });
    }
    Ok(samples)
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
        (Expr::Const(x, _), Expr::Const(y, _))
        | (Expr::ConstParam { name: x, .. }, Expr::ConstParam { name: y, .. }) => x == y,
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
        Expr::Quantifier {
            universal: true,
            pred,
            ..
        } => antecedents(pred, out),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            antecedents(lhs, out);
            antecedents(rhs, out);
        }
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

/// Non-premise laws (top level, `law_group` members named `group::law`, and the `abi` laws
/// Z3 discharges per implementing machine) whose body has an implication antecedent, including
/// antecedents under nested universal quantifiers, or any other guard whose non-vacuity Z3 must
/// witness ([`crate::lang::prove::law_needs_non_vacuity`]).
#[must_use]
pub fn implication_laws(core: &CoreProgram) -> Vec<String> {
    let has_antecedent = |body: &LawBody| {
        law_body(body).is_some_and(|e| {
            let mut ants = Vec::new();
            antecedents(e, &mut ants);
            !ants.is_empty()
        })
    };
    if let Ok(program) = crate::lang::prove::z3_program(core) {
        let mut seen = BTreeSet::new();
        return program
            .laws
            .iter()
            .filter(|l| {
                !l.is_premise
                    && (has_antecedent(&l.body)
                        || crate::lang::prove::law_needs_non_vacuity(&program, l))
                    && seen.insert(&l.name)
            })
            .map(|l| l.name.clone())
            .collect();
    }
    let top = core
        .laws
        .iter()
        .filter(|l| !l.is_premise && has_antecedent(&l.body))
        .map(|l| l.name.clone());
    let members = core.law_groups.iter().flat_map(|g| {
        g.laws
            .iter()
            .filter(|l| !l.is_premise && has_antecedent(&l.body))
            .map(|l| crate::lang::prove::law_group_member_name(&g.name, &l.name))
    });
    top.chain(members).collect()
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

/// The first Z3 verdict without non-vacuity ([`crate::lang::prove::entry_non_vacuous`]): a law
/// with an unsatisfiable implication premise, or one whose premises Z3 could not show
/// satisfiable.
fn z3_vacuity_failure(z3_laws: &[LawProofEntry]) -> Option<GateFailure> {
    let entry = z3_laws
        .iter()
        .find(|l| !crate::lang::prove::entry_non_vacuous(l))?;
    let (blame, detail) = if entry.status == LawProofStatus::Refuted {
        (
            BlameTarget::SpecContract,
            format!("Z3 found law `{}` vacuous (unsatisfiable premises)", entry.name),
        )
    } else {
        (
            BlameTarget::Toolchain,
            format!(
                "law `{}` lacks a Z3 satisfiability witness for an implication premise ({})",
                entry.name,
                entry.detail.as_deref().unwrap_or_default()
            ),
        )
    };
    Some(GateFailure::new(GateId::Q1, blame, detail).with_witness(entry.name.clone()))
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
    if let Some(failure) = z3_vacuity_failure(&evidence.z3_laws) {
        return Err(failure);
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
    for law in implication_laws(core) {
        let entry = evidence.z3_laws.iter().find(|l| l.name == law);
        let verdict = match entry.map(|e| &e.status) {
            Some(LawProofStatus::Proved | LawProofStatus::Refuted) => continue,
            Some(LawProofStatus::Unknown) => "Z3 answered `unknown`",
            Some(LawProofStatus::ToolError) => "Z3 failed",
            Some(LawProofStatus::SoundnessFault) => "replaying the model has a soundness fault",
            None => "no Z3 verdict (Z3 absent or law not admitted)",
        };
        return Err(GateFailure::new(
            GateId::Q1,
            BlameTarget::Toolchain,
            format!(
                "law `{law}` has an implication antecedent but its non-vacuity is unverified: {verdict}{}",
                entry
                    .and_then(|e| e.detail.as_deref())
                    .map_or_else(String::new, |d| format!(" ({d})"))
            ),
        )
        .with_witness(law));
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

impl HookTapeLeg {
    /// Leg recorded by a real [`kayo_hooks::tape::HookTapeRecorder`] in
    /// [`TapeMode::FullCassette`], checked for length and stream-digest integrity.
    ///
    /// # Errors
    ///
    /// Returns why the snapshot cannot serve as a complete call-order tape.
    pub fn from_snapshot(leg: &str, snapshot: &TapeSnapshot) -> Result<Self, String> {
        if snapshot.mode != TapeMode::FullCassette {
            return Err(format!(
                "leg `{leg}` was recorded in {:?}; hook-tape parity needs a FullCassette",
                snapshot.mode
            ));
        }
        if snapshot.entries.len() as u64 != snapshot.total_calls {
            return Err(format!(
                "leg `{leg}` retains {} of {} calls",
                snapshot.entries.len(),
                snapshot.total_calls
            ));
        }
        if snapshot.recompute_stream_digest() != snapshot.stream_digest {
            return Err(format!(
                "leg `{leg}` stream digest does not match its entries"
            ));
        }
        Ok(Self {
            leg: leg.to_owned(),
            entries: snapshot.entries.clone(),
        })
    }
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
    let mut names = BTreeSet::new();
    for leg in legs {
        if leg.leg.trim().is_empty() || !names.insert(leg.leg.trim()) {
            return Err(GateFailure::new(
                GateId::Q2,
                BlameTarget::Toolchain,
                format!(
                    "hook-tape parity compares leg `{}` with itself; every leg must be a distinct execution",
                    leg.leg
                ),
            )
            .with_witness(leg.leg.clone()));
        }
        if leg.entries.is_empty() {
            return Err(GateFailure::new(
                GateId::Q2,
                BlameTarget::Toolchain,
                format!(
                    "leg `{}` recorded no pure-hook call; an empty tape witnesses nothing",
                    leg.leg
                ),
            )
            .with_witness(leg.leg.clone()));
        }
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
    if observations.is_empty() {
        return Err(GateFailure::new(
            GateId::Q3,
            BlameTarget::SpecContract,
            format!(
                "refinement `{}` has no differential run; ΔUB = 0 is unwitnessed",
                r.name
            ),
        ));
    }
    let label = |l: u16| interner.undef_name(l).unwrap_or("<unknown>").to_owned();
    let mut declared = BTreeSet::new();
    let mut absorbed = 0usize;
    for o in observations {
        let runs = [("specification", &o.spec), ("implementation", &o.impl_run)];
        super::reject_soundness_fault(GateId::Q3, &o.case, runs)?;
        for (side, run) in runs {
            if let KayoRun::Exhausted(fuel) = run {
                return Err(GateFailure::new(
                    GateId::Q3,
                    BlameTarget::Toolchain,
                    format!(
                        "{side} run exhausted its resource bound ({fuel:?}); ΔUB is undecided (fail closed)"
                    ),
                )
                .with_witness(o.case.clone()));
            }
        }
        let KayoRun::Done(KayoOut::Undef(l)) = &o.impl_run else {
            continue;
        };
        let name = label(*l);
        match &o.spec {
            KayoRun::Exhausted(_) | KayoRun::SoundnessFault(_) => unreachable!("rejected above"),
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

/// Runs `spec_fn` and `impl_fn` on every argument vector through `CoreEval` and pairs the
/// outcomes for [`q3_delta_ub`].
#[must_use]
pub fn collect_ub_observations(
    core: &CoreProgram,
    spec_fn: &str,
    impl_fn: &str,
    cases: &[Vec<Val>],
    interner: &mut CodeInterner,
) -> Vec<UbObservation> {
    cases
        .iter()
        .map(|args| {
            let (spec, _, _) = eval_fn_with_coverage(core, spec_fn, args.clone(), &BTreeMap::new());
            let (imp, _, _) = eval_fn_with_coverage(core, impl_fn, args.clone(), &BTreeMap::new());
            let rendered: Vec<String> = args.iter().map(|a| format!("{a:?}")).collect();
            UbObservation {
                case: format!("{impl_fn}({})", rendered.join(", ")),
                spec: spec.to_kayo_run(interner),
                impl_run: imp.to_kayo_run(interner),
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------------------------
// Q4 branch coverage floor
// ---------------------------------------------------------------------------------------------

/// `Q4`: every unified branch is covered, Z3-proven dead, or explicitly waived (owner + expiry).
///
/// # Errors
///
/// Returns the first uncovered branch.
pub fn q4_branch_coverage(report: &CoverageFloorReport) -> GateResult {
    let (covered, dead, waived, uncovered) = report.counts();
    if let Some(first) = report.uncovered().first() {
        return Err(GateFailure::new(
            GateId::Q4,
            BlameTarget::SpecContract,
            format!("{uncovered} branch(es) neither covered, Z3-proven dead, nor waived"),
        )
        .with_witness(*first));
    }
    if report.rows.is_empty() {
        return Err(GateFailure::new(
            GateId::Q4,
            BlameTarget::Toolchain,
            "the branch universe of the slice is empty; coverage of nothing is not a floor (fail closed)",
        ));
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

/// Relation mutant population a `Q5` run requires.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelationMutants {
    /// The refinement declares a `map`: its relation population must be non-empty and fully
    /// killed.
    Required,
    /// The refinement declares no `map`, so there is no relation to mutate: an empty relation
    /// population is exempt. A non-empty one must still be fully killed.
    NoMap,
}

impl RelationMutants {
    /// Policy of refinement `refinement` in `core`. An unknown refinement is
    /// [`RelationMutants::Required`], so its relation population is never exempted.
    #[must_use]
    pub fn of(core: &CoreProgram, refinement: &str) -> Self {
        match core.refinements.iter().find(|r| r.name == refinement) {
            Some(r) if r.map_expr.is_none() => Self::NoMap,
            Some(_) | None => Self::Required,
        }
    }
}

/// `Q5`: 100% of specification and relation mutants and at least
/// [`IMPL_KILL_FLOOR_PERCENT`]% of implementation mutants are killed. Inconclusive mutants count
/// as survivors. An empty specification or implementation population fails closed; an empty
/// relation population fails closed unless `relation` is [`RelationMutants::NoMap`].
///
/// # Errors
///
/// Returns the first surviving specification/relation mutant or the impl kill-rate shortfall.
pub fn q5_mutation_kills(
    counts: &BTreeMap<MutantOrigin, MutationKillCounts>,
    relation: RelationMutants,
) -> GateResult {
    let empty = MutationKillCounts::default();
    let rel_total = counts.get(&MutantOrigin::Relation).map_or(0, |c| c.total);
    let relation_exempt = relation == RelationMutants::NoMap && rel_total == 0;
    for (origin, blame) in [
        (MutantOrigin::Spec, BlameTarget::SpecContract),
        (MutantOrigin::Relation, BlameTarget::RefinementMap),
        (MutantOrigin::Impl, BlameTarget::ImplCode),
    ] {
        if origin == MutantOrigin::Relation && relation_exempt {
            continue;
        }
        let c = counts.get(&origin).unwrap_or(&empty);
        if c.total == 0 {
            return Err(GateFailure::new(
                GateId::Q5,
                blame,
                format!(
                    "no {origin:?} mutants were evaluated; an empty mutation scope fails closed"
                ),
            )
            .with_witness(format!("{origin:?}")));
        }
        if c.killed + c.survivors.len() + c.inconclusive.len() != c.total {
            return Err(GateFailure::new(
                GateId::Q5,
                BlameTarget::Toolchain,
                format!(
                    "{origin:?} kill counts are inconsistent: {} killed + {} survived + {} inconclusive != {} total",
                    c.killed,
                    c.survivors.len(),
                    c.inconclusive.len(),
                    c.total
                ),
            ));
        }
        if origin == MutantOrigin::Impl {
            continue;
        }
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
    let spec = counts.get(&MutantOrigin::Spec).unwrap_or(&empty);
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
    let relation = if relation_exempt {
        "relation exempt (the refinement declares no `map`)".to_owned()
    } else {
        format!("relation {}/{}", rel.killed, rel.total)
    };
    passed(format!(
        "spec {}/{}, {relation}, impl {imp_killed}/{} killed",
        spec.killed, spec.total, imp.total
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
    /// A guard, `if`, `match`, short-circuit operator or quantifier, or an emitted event depends on
    /// a secret.
    BranchOnSecret,
    /// A variable-time primitive or a lookup is indexed by a secret.
    VariableTimeOnSecret,
}

fn ct_fail(canary: CtCanary, blame: BlameTarget, detail: &str, witness: String) -> GateFailure {
    GateFailure::new(GateId::Q6, blame, format!("CT canary {canary:?}: {detail}"))
        .with_witness(witness)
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

/// Why a disclosure is not shown to be independent of the secrets.
#[derive(Debug, PartialEq, Eq)]
enum DisclosureFailure {
    /// Two states with equal public fields and different disclosures.
    Varies(String),
    /// An evaluation of the disclosure has a soundness fault.
    SoundnessFault(String),
}

/// Evaluates the disclosure on states that differ only in secret fields; `None` when the
/// parameter is not a struct of scalar fields.
fn secret_sensitivity(core: &CoreProgram, claim: &CtClaim) -> Option<Result<usize, DisclosureFailure>> {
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
        Some(Val::structure(sname.clone(), fields))
    };
    let mut outcomes: BTreeMap<String, u8> = BTreeMap::new();
    for variant in [0u8, 1, 2, 7] {
        let arg = make(variant)?;
        let (out, _, _) =
            eval_fn_with_coverage(core, &claim.disclosure_fn, vec![arg], &BTreeMap::new());
        let rendered = match out {
            EvalOutcome::Finished(v) => format!("{v:?}"),
            EvalOutcome::SoundnessFault { reason } => {
                return Some(Err(DisclosureFailure::SoundnessFault(reason)));
            }
            other @ (EvalOutcome::Refused(_) | EvalOutcome::Incomplete { .. }) => {
                format!("{other:?}")
            }
        };
        outcomes.entry(rendered).or_insert(variant);
    }
    Some(if outcomes.len() > 1 {
        let shown: Vec<String> = outcomes
            .iter()
            .take(2)
            .map(|(o, v)| format!("secrets={v} ↦ {o}"))
            .collect();
        Err(DisclosureFailure::Varies(shown.join(" vs ")))
    } else {
        Ok(4)
    })
}

/// `Q6`: the four constant-time canaries of a CT claim (`None` = constant time not claimed).
///
/// # Errors
///
/// Returns the first failing canary.
#[expect(
    clippy::too_many_lines,
    reason = "the four canaries plus the fail-closed claim checks in reporting order"
)]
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
    let mut disclosure_found = BTreeSet::new();
    let flow = ct::disclosure_flow(core, claim, &mut disclosure_found)?;
    if let Some(leak) = flow.origins().into_iter().next() {
        return Err(ct_fail(
            CtCanary::VacuousDisclosure,
            BlameTarget::SpecContract,
            &format!(
                "disclosure `{}` reads declared secret `{leak}` (an invertible disclosure discloses everything)",
                claim.disclosure_fn
            ),
            leak,
        ));
    }
    let fault = |reason: String| {
        GateFailure::new(
            GateId::Q6,
            BlameTarget::Toolchain,
            format!("disclosure `{}` has a soundness fault: {reason}", claim.disclosure_fn),
        )
    };
    let mut c2 = match secret_sensitivity(core, claim) {
        Some(Err(DisclosureFailure::SoundnessFault(reason))) => return Err(fault(reason)),
        Some(Err(DisclosureFailure::Varies(w))) => {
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
        None => "shape-flow proof only".to_owned(),
    };
    let smt_proved = match ct::disclosure_sensitivity_smt(core, claim) {
        Some(Err(DisclosureFailure::SoundnessFault(reason))) => return Err(fault(reason)),
        Some(Err(DisclosureFailure::Varies(w))) => {
            return Err(ct_fail(
                CtCanary::DisclosureSecretSensitivity,
                BlameTarget::SpecContract,
                &format!(
                    "Z3 finds two states with equal public fields that `{}` discloses differently",
                    claim.disclosure_fn
                ),
                w,
            ));
        }
        Some(Ok(proof)) => {
            c2 = format!("{c2}; {proof}");
            true
        }
        None => false,
    };
    let mut machine_found = BTreeSet::new();
    let rules = match &claim.machine {
        Some(m) => ct::ct_machine(core, m, &claim.secrets, &mut machine_found)?,
        None => 0,
    };
    let mut sides = vec![(
        &disclosure_found,
        format!("field of the input of disclosure `{}`", claim.disclosure_fn),
    )];
    if let Some(m) = &claim.machine {
        sides.push((
            &machine_found,
            format!("tape, rule input or payload field of machine `{m}`"),
        ));
    }
    for (found, place) in sides {
        let undeclared: Vec<&String> = claim.secrets.difference(found).collect();
        if let Some(first) = undeclared.first() {
            return Err(ct_fail(
                CtCanary::VacuousDisclosure,
                BlameTarget::SpecContract,
                &format!("claimed secret(s) {undeclared:?} name no {place}"),
                (*first).clone(),
            ));
        }
    }
    if claim.machine.is_none() {
        return Err(ct_fail(
            CtCanary::VacuousDisclosure,
            BlameTarget::SpecContract,
            "constant-time claim names no machine, so no rule is checked for secret branches or variable-time operations",
            claim.disclosure_fn.clone(),
        ));
    }
    if !smt_proved {
        return Err(ct_fail(
            CtCanary::DisclosureSecretSensitivity,
            BlameTarget::SpecContract,
            &format!(
                "Z3 did not prove `{}` independent of the secrets (solver absent, disclosure outside the QF_LIA fragment, or `unknown`); a constant-time claim fails closed",
                claim.disclosure_fn
            ),
            claim.disclosure_fn.clone(),
        ));
    }
    passed(format!(
        "4/4 CT canaries: disclosure independent of {:?}; {c2}; {rules} rule(s) free of secret branches and variable-time ops",
        claim.secrets
    ))
}

/// Runs static container-taint analysis and two-run secret-varying execution on one standalone
/// machine (`[hillclimb] secret_tapes` without a disclosure function or refinement wrapper).
///
/// # Errors
/// Returns a [`GateFailure`] for [`GateId::Q6`] if the machine or any secret name is unknown, if
/// static taint or two-run branch/outcome execution detects a secret leak, or if no comparable pair
/// completes.
pub fn check_machine_constant_time(
    core: &CoreProgram,
    machine: &str,
    secrets: &BTreeSet<String>,
) -> Result<usize, GateFailure> {
    if secrets.is_empty() {
        return Err(ct_fail(
            CtCanary::VacuousDisclosure,
            BlameTarget::SpecContract,
            "constant-time claim declares no secret",
            machine.to_owned(),
        ));
    }
    let mut found = BTreeSet::new();
    let rules = ct::ct_machine(core, machine, secrets, &mut found)?;
    let undeclared: Vec<&String> = secrets.difference(&found).collect();
    if let Some(first) = undeclared.first() {
        return Err(ct_fail(
            CtCanary::VacuousDisclosure,
            BlameTarget::SpecContract,
            &format!(
                "claimed secret(s) {undeclared:?} name no tape, rule input or payload field of machine `{machine}`"
            ),
            (*first).clone(),
        ));
    }
    Ok(rules)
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
        if let Some(f) = six_tuple_drift_failure(GateId::Q7, &sub.expected.drift(&sub.recomputed)) {
            return Err(f);
        }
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
    }
    for f in sub.changed_files.iter().filter(|f| {
        Path::new(&f.path)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("lean"))
    }) {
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

/// Every file of a Lean package directory (outside `.lake` and hidden directories), keyed by
/// `/`-separated relative path.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PackageSnapshot {
    files: BTreeMap<String, Vec<u8>>,
}

impl PackageSnapshot {
    /// Captures the package in `dir`.
    ///
    /// # Errors
    ///
    /// Returns an I/O error while walking or reading the directory.
    pub fn capture(dir: &Path) -> io::Result<Self> {
        fn walk(root: &Path, dir: &Path, out: &mut BTreeMap<String, Vec<u8>>) -> io::Result<()> {
            let mut entries: Vec<_> = fs::read_dir(dir)?.collect::<io::Result<_>>()?;
            entries.sort_by_key(fs::DirEntry::file_name);
            for entry in entries {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                let path = entry.path();
                let ty = entry.file_type()?;
                if ty.is_dir() {
                    if !name.starts_with('.') && name != "build" {
                        walk(root, &path, out)?;
                    }
                } else {
                    let rel = path
                        .strip_prefix(root)
                        .unwrap_or(&path)
                        .components()
                        .map(|c| c.as_os_str().to_string_lossy().into_owned())
                        .collect::<Vec<_>>()
                        .join("/");
                    out.insert(rel, fs::read(&path)?);
                }
            }
            Ok(())
        }
        let mut files = BTreeMap::new();
        walk(dir, dir, &mut files)?;
        Ok(Self { files })
    }

    /// Files added, modified, or deleted in `now` relative to `self` (a deleted file has empty
    /// source).
    #[must_use]
    pub fn changed_files(&self, now: &Self) -> Vec<ProofFile> {
        let paths: BTreeSet<&String> = self.files.keys().chain(now.files.keys()).collect();
        paths
            .into_iter()
            .filter(|p| self.files.get(*p) != now.files.get(*p))
            .map(|p| ProofFile {
                path: p.clone(),
                source: now
                    .files
                    .get(p)
                    .map(|b| String::from_utf8_lossy(b).into_owned())
                    .unwrap_or_default(),
            })
            .collect()
    }
}

fn harness_failure(detail: String) -> GateFailure {
    GateFailure::new(GateId::Q7, BlameTarget::Toolchain, detail)
}

/// Generated package files the trusted harness takes from the package (`Pkg` is replaced by
/// the package root).
const GENERATED_FILES: [&str; 6] = [
    "lean-toolchain",
    "kayo-v2.toml",
    "comparator.json",
    "Pkg/Spec.lean",
    "Pkg/Impl.lean",
    "Pkg/Challenge.lean",
];

/// A [`ProofLaneSubmission`] observed by the trusted harness ([`harness_submission`]), with the
/// generated files it judged. Only the harness mints one, so its 6-tuple, changed files, and
/// premise statuses are never caller-supplied; it reads as the submission through `Deref`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HarnessSubmission {
    submission: ProofLaneSubmission,
    generated: BTreeMap<String, Vec<u8>>,
}

impl std::ops::Deref for HarnessSubmission {
    type Target = ProofLaneSubmission;

    fn deref(&self) -> &ProofLaneSubmission {
        &self.submission
    }
}

impl HarnessSubmission {
    /// The harness-observed submission.
    #[must_use]
    pub const fn submission(&self) -> &ProofLaneSubmission {
        &self.submission
    }

    /// Checks that the judged package is the one `core` lowers to: every generated file the
    /// harness took from the package must equal the `kayo2lean v2` emission of `core` under
    /// the package's root, with the sidecar discharges the judged `kayo-v2.toml` declares.
    /// The prover-owned `Pkg/Proofs.lean` and `Pkg/Sidecar/**/*.lean` are never generated, so
    /// they are not compared; every sidecar premise must be a premise of `core`.
    ///
    /// # Errors
    ///
    /// Returns the first generated file that differs, or why `core` cannot be lowered.
    pub fn tie_to_core(&self, core: &CoreProgram) -> Result<(), GateFailure> {
        use super::super::backend::lean::v2::{V2Options, V2Package, emit_v2_package};
        let pkg = self.submission.package.as_str();
        let sidecar_premises: Vec<String> = self
            .generated
            .get("kayo-v2.toml")
            .and_then(|b| std::str::from_utf8(b).ok())
            .and_then(|t| toml::from_str::<V2Manifest>(t).ok())
            .map(|m| m.sidecar_theorems.into_values().collect())
            .unwrap_or_default();
        let lowered = V2Package::from_core(core, pkg).and_then(|mut p| {
            p.add_sidecars(sidecar_premises)?;
            emit_v2_package(
                &p,
                &V2Options {
                    prelude_dir: std::env::temp_dir(),
                    plausible_dir: None,
                },
            )
        });
        let emitted = lowered.map_err(|e| {
            GateFailure::new(
                GateId::Q7,
                BlameTarget::SpecContract,
                format!("the audited program does not lower to a v2 package `{pkg}`: {e}"),
            )
        })?;
        let emitted: BTreeMap<&str, &str> = emitted
            .files
            .iter()
            .map(|f| (f.path.as_str(), f.contents.as_str()))
            .collect();
        for rel in generated_paths(pkg) {
            let judged = self.generated.get(&rel).map(Vec::as_slice);
            if judged != emitted.get(rel.as_str()).map(|c| c.as_bytes()) {
                return Err(GateFailure::new(
                    GateId::Q7,
                    path_blame(pkg, &rel),
                    format!(
                        "the harness judged a `{rel}` that the audited program does not generate; the 6-tuple is not tied to this program"
                    ),
                )
                .with_witness(rel));
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn forged(
        submission: ProofLaneSubmission,
        generated: BTreeMap<String, Vec<u8>>,
    ) -> Self {
        Self {
            submission,
            generated,
        }
    }
}

fn generated_paths(pkg: &str) -> impl Iterator<Item = String> + '_ {
    GENERATED_FILES.iter().map(move |f| {
        f.strip_prefix("Pkg/")
            .map_or_else(|| (*f).to_owned(), |rest| format!("{pkg}/{rest}"))
    })
}

/// Rebuilds a [`ProofLaneSubmission`] from an already-executed paranoid
/// [`super::super::backend::lean::audit::RefineVerdict`] and the [`PackageSnapshot`] captured
/// immediately before and verified unchanged after that run, avoiding a duplicate 6-kernel
/// execution while preserving full TOCTOU and 6-tuple discipline checks.
///
/// # Errors
///
/// Returns the harness failure if the package changed on disk, `kayo-v2.toml` or
/// `Challenge.lean` cannot be read, or `dir` diverged from `judged_snapshot`.
pub fn harness_submission_from_verdict(
    dir: &Path,
    baseline: &PackageSnapshot,
    claim: &ProofLaneSubmission,
    judged_snapshot: &PackageSnapshot,
    verdict: &super::super::backend::lean::audit::RefineVerdict,
) -> Result<HarnessSubmission, GateFailure> {
    let after = PackageSnapshot::capture(dir)
        .map_err(|e| harness_failure(format!("cannot snapshot the package: {e}")))?;
    if let Some(f) = judged_snapshot.changed_files(&after).first() {
        return Err(harness_failure(format!(
            "`{}` changed while the trusted harness judged the package",
            f.path
        ))
        .with_witness(f.path.clone()));
    }
    let manifest: V2Manifest = fs::read_to_string(dir.join("kayo-v2.toml"))
        .map_err(|e| e.to_string())
        .and_then(|t| toml::from_str(&t).map_err(|e| e.to_string()))
        .map_err(|e| harness_failure(format!("cannot read kayo-v2.toml: {e}")))?;
    let pkg = manifest.package.clone();
    let challenge_source = fs::read_to_string(dir.join(&pkg).join("Challenge.lean"))
        .map_err(|e| harness_failure(format!("cannot read {pkg}/Challenge.lean: {e}")))?;
    let mut proof_only = manifest.proof_only.clone();
    for r in &claim.proof_only {
        if !proof_only.contains(r) {
            proof_only.push(r.clone());
        }
    }
    let accepted_theorems = claim
        .sidecars
        .iter()
        .filter(|s| verdict.premises.get(&s.premise) == Some(&PremiseStatus::Proved))
        .map(|s| s.theorem.clone())
        .collect();
    let generated = generated_paths(&pkg)
        .filter_map(|rel| judged_snapshot.files.get(&rel).map(|b| (rel, b.clone())))
        .collect();
    Ok(HarnessSubmission {
        submission: ProofLaneSubmission {
            package: pkg,
            lane: claim.lane,
            expected: claim.expected,
            recomputed: verdict.six,
            changed_files: baseline.changed_files(judged_snapshot),
            challenge_source,
            stmt_cone: claim.stmt_cone.clone(),
            proof_only,
            sidecars: claim.sidecars.clone(),
            accepted_theorems,
        },
        generated,
    })
}

/// Rebuilds a [`ProofLaneSubmission`] from what the trusted harness observes in `dir`: the
/// changed files are diffed against `baseline`, the 6-tuple and premise statuses come from
/// [`verify_refine_challenge`] (sandboxed `lake comparator --paranoid`), and the package,
/// challenge source, and `#[proof_only]` relations come from the package itself. Only the lane,
/// the frozen `expected` 6-tuple, the statement cone, and the sidecar claims are taken from
/// `claim`. The package must be unchanged while the harness judges it.
///
/// # Errors
///
/// Returns the harness or comparator failure.
pub fn harness_submission(
    dir: &Path,
    baseline: &PackageSnapshot,
    claim: &ProofLaneSubmission,
) -> Result<HarnessSubmission, GateFailure> {
    let now = PackageSnapshot::capture(dir)
        .map_err(|e| harness_failure(format!("cannot snapshot the package: {e}")))?;
    let _manifest: V2Manifest = fs::read_to_string(dir.join("kayo-v2.toml"))
        .map_err(|e| e.to_string())
        .and_then(|t| toml::from_str(&t).map_err(|e| e.to_string()))
        .map_err(|e| harness_failure(format!("cannot read kayo-v2.toml: {e}")))?;
    let verdict = verify_refine_challenge(dir, true, None).map_err(|e| {
        GateFailure::new(
            GateId::Q7,
            BlameTarget::ProofScript,
            format!("trusted harness rejected the package: {e}"),
        )
    })?;
    harness_submission_from_verdict(dir, baseline, claim, &now, &verdict)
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
    /// `Q7` submission observed by the trusted harness, tied to `core` by
    /// [`HarnessSubmission::tie_to_core`].
    pub submission: Option<HarnessSubmission>,
}

/// Results of every adequacy gate, bound to the frozen 6-tuple they were computed against.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct AdequacyReport {
    /// Per-gate results in `Q0`…`Q7` order.
    pub results: Vec<(GateId, GateResult)>,
    pub(crate) binding: Option<[u8; 32]>,
}

const ADEQUACY_BINDING_CONTEXT: &str = "kayo/v2/AdequacyReportBinding/1";

fn binding_digest(results: &[(GateId, GateResult)], six: &FrozenSixTuple) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(ADEQUACY_BINDING_CONTEXT);
    h.update(six.digest().as_bytes());
    h.update(&serde_json::to_vec(results).unwrap_or_default());
    *h.finalize().as_bytes()
}

impl AdequacyReport {
    /// Report of `results` bound to `six`.
    #[must_use]
    pub(crate) fn bound(results: Vec<(GateId, GateResult)>, six: &FrozenSixTuple) -> Self {
        let binding = Some(binding_digest(&results, six));
        Self { results, binding }
    }

    /// Whether the report is bound to `six` and its results are unchanged since binding.
    #[must_use]
    pub fn verify_binding(&self, six: &FrozenSixTuple) -> bool {
        self.binding == Some(binding_digest(&self.results, six))
    }

    /// Whether the report carries a binding at all.
    #[must_use]
    pub const fn is_bound(&self) -> bool {
        self.binding.is_some()
    }

    /// First failing gate.
    #[must_use]
    pub fn first_failure(&self) -> Option<&GateFailure> {
        self.results.iter().find_map(|(_, r)| r.as_ref().err())
    }

    /// Gates that passed with evidence (a `Skipped` gate does not count).
    #[must_use]
    pub fn passed_gates(&self) -> BTreeSet<GateId> {
        self.results
            .iter()
            .filter(|(_, r)| matches!(r, Ok(StageOutcome::Passed { .. })))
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

/// Runs `Q0`–`Q7`. The report is bound to the 6-tuple the trusted harness recomputed for the
/// `Q7` submission ([`harness_submission`]); without a submission it stays unbound and `D5`
/// rejects it. `Q7` fails unless that submission's package is the one `inputs.core` lowers to.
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
                .map_or_else(
                    || missing(GateId::Q5),
                    |c| q5_mutation_kills(c, RelationMutants::of(core, name)),
                ),
        ),
        (GateId::Q6, q6_ct_canaries(core, inputs.ct.as_ref())),
        (
            GateId::Q7,
            inputs.submission.as_ref().map_or_else(
                || missing(GateId::Q7),
                |sub| {
                    sub.tie_to_core(core)
                        .and_then(|()| q7_six_tuple_discipline(sub))
                },
            ),
        ),
    ];
    match &inputs.submission {
        Some(sub) => AdequacyReport::bound(results, &sub.recomputed),
        None => AdequacyReport {
            results,
            binding: None,
        },
    }
}

#[cfg(test)]
mod q0_param_tests {
    use super::{collect_q0_observations, q0_observation_collapse};

    #[test]
    fn q0_projects_parameterized_observed_rules_from_witness_calls() {
        let src = r"
abi Kv {
    rule put(v: U8);
    rule get() -> U8;
}
machine Spec : Kv {
    tapes { val: U8, }
    rule put(v: U8) { val: _ => v, }
    rule get() -> U8 { val: v, } where { v }
}
machine Impl : Kv {
    tapes { val: U8, }
    rule put(v: U8) { val: _ => v, }
    rule get() -> U8 { val: v, } where { v }
}
refinement Good : Impl => Spec {
    observes = { put, get };
}
refinement Collapse : Impl => Spec {
    observes = { put };
}
test w1 { Spec::init({ val: 0 }).put(10) }
test w2 { Spec::init({ val: 0 }).put(20) }
";
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        let good = collect_q0_observations(&core, "Good").expect("Good collects Q0");
        assert_eq!(good.len(), 2);
        q0_observation_collapse(&core, "Good", &good).expect("Good passes Q0");

        let collapse = collect_q0_observations(&core, "Collapse").expect("Collapse collects Q0");
        assert!(
            q0_observation_collapse(&core, "Collapse", &collapse).is_err(),
            "put alone collapses distinct states"
        );
    }

    #[test]
    fn q0_fails_closed_when_parameterized_rule_has_no_closed_witness_call() {
        let src = r"
abi Kv {
    rule put(v: U8);
    rule get() -> U8;
}
machine Spec : Kv {
    tapes { val: U8, }
    rule put(v: U8) { val: _ => v, }
    rule get() -> U8 { val: v, } where { v }
}
machine Impl : Kv {
    tapes { val: U8, }
    rule put(v: U8) { val: _ => v, }
    rule get() -> U8 { val: v, } where { v }
}
refinement R : Impl => Spec {
    observes = { put, get };
}
test w1 {
    let x: U8 = 10;
    Spec::init({ val: 0 }).put(x)
}
";
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        let err = collect_q0_observations(&core, "R")
            .expect_err("non-closed arg must fail closed")
            .to_string();
        assert!(
            err.contains("no `Trace<Spec>` witness calls `put` with closed arguments"),
            "{err}"
        );
    }

    #[test]
    fn q0_keeps_all_witness_arg_tuples_independent_of_test_order() {
        use std::fmt::Write as _;
        let header = r"
abi Sel {
    rule set(v: U8);
    rule sel(k: U8) -> Bool;
}
machine Spec : Sel {
    tapes { val: U8, }
    rule set(v: U8) { val: _ => v, }
    rule sel(k: U8) -> Bool { val: v, } where { k == 9 && v == 2 }
}
machine Impl : Sel {
    tapes { val: U8, }
    rule set(v: U8) { val: _ => v, }
    rule sel(k: U8) -> Bool { val: v, } where { k == 9 && v == 2 }
}
refinement R : Impl => Spec {
    observes = { sel };
}
";
        let mut tests_forward = String::new();
        for i in 0..10 {
            let _ = writeln!(
                tests_forward,
                "test w_{i} {{ Spec::init({{ val: 1 }}).sel({i}) }}"
            );
        }
        tests_forward.push_str("test w_hi { Spec::init({ val: 2 }).sel(9) }\n");

        let mut tests_reverse = String::from("test w_hi { Spec::init({ val: 2 }).sel(9) }\n");
        for i in (0..10).rev() {
            let _ = writeln!(
                tests_reverse,
                "test w_{i} {{ Spec::init({{ val: 1 }}).sel({i}) }}"
            );
        }

        for (label, body) in [("forward", tests_forward), ("reverse", tests_reverse)] {
            let core =
                crate::lang::elaborate_spec(&format!("{header}{body}")).expect("elaborate");
            let samples = collect_q0_observations(&core, "R").expect("collect Q0");
            q0_observation_collapse(&core, "R", &samples)
                .unwrap_or_else(|e| panic!("{label}: Q0 must pass regardless of order: {e}"));
        }
    }

    #[test]
    fn q0_excludes_refused_witnesses_so_they_cannot_mask_collapse() {
        let src = r"
abi Kv {
    rule put(v: U8);
    rule get() -> U8;
    rule chk(k: U8);
}
machine Spec : Kv {
    tapes { val: U8, }
    rule put(v: U8) { val: _ => v, }
    rule get() -> U8 { val: v, } where { v }
    rule chk(k: U8) { val: v => v, } where { requires k == v; }
}
machine Impl : Kv {
    tapes { val: U8, }
    rule put(v: U8) { val: _ => v, }
    rule get() -> U8 { val: v, } where { v }
    rule chk(k: U8) { val: v => v, } where { requires k == v; }
}
refinement Collapse : Impl => Spec {
    observes = { put };
}
refinement Good : Impl => Spec {
    observes = { put, get };
}
test w1 { Spec::init({ val: 0 }).put(10) }
test w2 { Spec::init({ val: 0 }).put(20) }
test bad_chk { Spec::init({ val: 2 }).chk(9) }
";
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        let collapse = collect_q0_observations(&core, "Collapse").expect("collect Collapse");
        assert_eq!(collapse.len(), 2, "refused witness must be excluded");
        assert!(
            q0_observation_collapse(&core, "Collapse", &collapse).is_err(),
            "refused witness must not mask collapsing put-only projection"
        );

        let good = collect_q0_observations(&core, "Good").expect("collect Good");
        assert_eq!(good.len(), 2);
        q0_observation_collapse(&core, "Good", &good)
            .expect("valid witnesses still pass non-collapsing projection");
    }
}

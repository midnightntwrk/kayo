#![forbid(unsafe_code)]
//! Shared refinement adequacy primitives consumed by both `kayo hillclimb` and `kayo refine` /
//! `kayo sign-off` so the two paths never disagree on mutant budgets, waiver dates, `Q2` hook
//! checks, `Q3` UB witness pairing, `Q4` Z3 dead-branch proofs, or `Q6` disclosure selection.

use std::collections::{BTreeMap, BTreeSet};

use kayo_cas_core::v2::EdgeSet;
use kayo_lang_core::lang::core_hash::CoreDigestTable;
use kayo_lang_core::lang::core_ir::{CoreProgram, CoreTy, DeclKey, DeclNamespace, Expr, MachineRef, TypeExpr};
use kayo_lang_core::lang::coverage::RichCaseCoverage;
use kayo_lang_core::lang::slice::SliceProfile;
use kayo_lang_core::lang::val::{CodeInterner, EvalOutcome};
use kayo_lang_eval::lang::core_eval::eval_program_all_tests;

use crate::lang::funnel_v2::{
    BlameTarget, CtClaim, DeadBranchProof, GateFailure, GateId, GateResult, StageOutcome,
    UbObservation, branch_universe, hits_from_rich_coverage, iso_date, verify_dead_branch_with_z3,
};
use crate::lang::prove::z3_available;

/// Unified default mutant budget per origin for `Q5`.
pub const DEFAULT_REFINEMENT_MUTANTS_PER_ORIGIN: usize = 16;

/// Detail prefix for gates without supplied evidence.
pub const MISSING_ADEQUACY_EVIDENCE: &str = "no adequacy evidence supplied (fail closed)";

/// Returns the current UTC calendar date formatted as `YYYY-MM-DD`.
#[must_use]
pub fn current_utc_iso_date() -> String {
    #[cfg(target_arch = "wasm32")]
    {
        "1970-01-01".to_owned()
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let secs = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_secs());
        unix_secs_to_iso_date(secs)
    }
}

/// Converts a Unix timestamp in seconds (UTC) to `YYYY-MM-DD` (Howard Hinnant's civil-from-days).
#[must_use]
pub fn unix_secs_to_iso_date(secs: u64) -> String {
    let days = i64::try_from(secs / 86_400).unwrap_or(0);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = y + i64::from(m <= 2);
    format!("{year:04}-{m:02}-{d:02}")
}

/// Validates an optional `--as-of` date string or defaults to [`current_utc_iso_date`].
///
/// # Errors
/// Returns an error message when `explicit` is not a valid `YYYY-MM-DD` date.
pub fn resolve_as_of_date(explicit: Option<&str>) -> Result<String, String> {
    match explicit {
        Some(date) => {
            if iso_date(date) {
                Ok(date.to_owned())
            } else {
                Err(format!(
                    "invalid --as-of date `{date}` (expected YYYY-MM-DD)"
                ))
            }
        }
        None => Ok(current_utc_iso_date()),
    }
}

/// Returns the plain (non-generic) machine name referenced by `ty`, if any.
#[must_use]
pub fn machine_of(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named(n, args) if args.is_empty() => Some(n),
        _ => None,
    }
}

/// Resolves the `Q6` constant-time claim for `refinement` using a single fail-closed rule:
/// if either CLI flags or `secret_tapes` declare secrets for the implementation machine, an
/// explicit `disclosure` or a unique `transparent fn` is required.
///
/// # Errors
/// Returns a `Q6` [`GateFailure`] when a claim is requested but the implementation is generic or
/// the disclosure function is missing/ambiguous.
pub fn resolve_ct_claim(
    core: &CoreProgram,
    refinement: &str,
    cli_secrets: &BTreeSet<String>,
    disclosure: Option<&str>,
    secret_tapes: &BTreeMap<String, Vec<String>>,
) -> Result<Option<CtClaim>, GateFailure> {
    let machine = core
        .refinements
        .iter()
        .find(|r| r.name == refinement)
        .and_then(|r| machine_of(&r.impl_ty));
    let configured = machine
        .and_then(|m| secret_tapes.get(m))
        .filter(|s| !s.is_empty());
    let requested = !cli_secrets.is_empty() || disclosure.is_some();
    if !requested && configured.is_none() {
        return Ok(None);
    }
    let absent = |why: &str| {
        GateFailure::new(
            GateId::Q6,
            BlameTarget::SpecContract,
            format!("{MISSING_ADEQUACY_EVIDENCE}: {why}"),
        )
    };
    let Some(machine) = machine else {
        return Err(absent(&format!(
            "the implementation of `{refinement}` is a generic instance, which Q6 cannot run"
        )));
    };
    let disclosure_fn = if let Some(name) = disclosure {
        name.to_owned()
    } else {
        let mut transparent = core.fns.iter().filter(|f| f.is_transparent);
        match (transparent.next(), transparent.next()) {
            (Some(f), None) => f.name.clone(),
            _ => {
                return Err(absent(&format!(
                    "secrets of `{machine}` are declared, but no single `transparent fn` gives the disclosure; pass --disclosure <fn>"
                )));
            }
        }
    };
    Ok(Some(CtClaim {
        disclosure_fn,
        machine: Some(machine.to_owned()),
        secrets: cli_secrets
            .iter()
            .chain(configured.into_iter().flatten())
            .cloned()
            .collect(),
    }))
}

/// Evaluates `Q2` (hook-tape parity) for `refinement`: vacuously exempt when its
/// [`SliceProfile::TrustLedger`] slice executes no hook (`HOOK_EXEC`), failing closed otherwise.
#[must_use]
pub fn q2_executed_hooks_gate(table: &CoreDigestTable, refinement: &str) -> GateResult {
    let root: DeclKey = (DeclNamespace::Refinement, refinement.to_owned());
    let hooks: Vec<String> = table
        .reach(&[root], SliceProfile::TrustLedger.follows())
        .into_iter()
        .filter(|(k, e)| k.0 == DeclNamespace::Effect && e.contains(EdgeSet::HOOK_EXEC))
        .map(|(k, _)| k.1)
        .collect();
    if hooks.is_empty() {
        Ok(StageOutcome::Skipped {
            reason: format!(
                "vacuously exempt: the TrustLedger slice of `{refinement}` executes no hook (no HOOK_EXEC edge), so there is no hook tape to compare"
            ),
        })
    } else {
        Err(GateFailure::new(
            GateId::Q2,
            BlameTarget::SpecContract,
            format!(
                "{MISSING_ADEQUACY_EVIDENCE}: `{refinement}` executes hook(s) {hooks:?}; hook-tape parity needs FullCassette tapes of at least two legs, which the CLI does not record"
            ),
        ))
    }
}

/// Call script of a witness trace `Machine::init(..).r1(a..).r2(b..)`: its rule calls with their
/// rendered arguments, or `None` when `body` is not a direct call chain.
fn call_script(body: &Expr, machine: &str) -> Option<Vec<String>> {
    let trace = CoreTy::Trace(MachineRef::plain(machine.to_owned()));
    if body.ty() != &trace {
        return None;
    }
    let mut script = Vec::new();
    let mut cur = body;
    while let Expr::MethodCall {
        base,
        method,
        args,
        result_ty,
    } = cur
    {
        if result_ty != &trace {
            return None;
        }
        script.push(format!("{method}{args:?}"));
        cur = base;
    }
    if cur.ty() != &trace {
        return None;
    }
    script.reverse();
    Some(script)
}

/// Paired `CoreEval` runs of every implementation witness trace with every specification
/// witness trace of the same call script for `Q3`.
#[must_use]
pub fn collect_refinement_ub_observations(
    core: &CoreProgram,
    refinement: &str,
    interner: &mut CodeInterner,
) -> Vec<UbObservation> {
    let Some(r) = core.refinements.iter().find(|r| r.name == refinement) else {
        return Vec::new();
    };
    let (Some(imp), Some(spec)) = (machine_of(&r.impl_ty), machine_of(&r.spec_ty)) else {
        return Vec::new();
    };
    let scripts = |machine: &str| -> Vec<(String, Vec<String>)> {
        core.tests
            .iter()
            .filter_map(|t| call_script(&t.body, machine).map(|s| (t.name.clone(), s)))
            .collect()
    };
    let (imp_tests, spec_tests) = (scripts(imp), scripts(spec));
    if imp_tests.is_empty() || spec_tests.is_empty() {
        return Vec::new();
    }
    let outcomes: BTreeMap<String, EvalOutcome> =
        eval_program_all_tests(core).into_iter().collect();
    let mut out = Vec::new();
    for (it, script) in &imp_tests {
        for (st, _) in spec_tests.iter().filter(|(_, s)| s == script) {
            let (Some(i), Some(s)) = (outcomes.get(it), outcomes.get(st)) else {
                continue;
            };
            out.push(UbObservation {
                case: format!("{it} ~ {st}"),
                spec: s.to_kayo_run(interner),
                impl_run: i.to_kayo_run(interner),
            });
        }
    }
    out
}

/// Proves unreachable branches in `refinement`'s Z3 slice dead using Z3 when available.
#[must_use]
pub fn prove_dead_branches_for_refinement(
    core: &CoreProgram,
    refinement: &str,
    rich: &RichCaseCoverage,
) -> BTreeMap<String, DeadBranchProof> {
    if !z3_available() {
        return BTreeMap::new();
    }
    let roots = [(DeclNamespace::Refinement, refinement.to_owned())];
    let universe = branch_universe(core, &roots);
    let hits = hits_from_rich_coverage(&universe, rich);
    let mut proofs = BTreeMap::new();
    for branch in &universe.branches {
        if hits.contains(&branch.id) || branch.facts.is_empty() {
            continue;
        }
        if let Ok(proof) = verify_dead_branch_with_z3(core, &roots, &branch.id) {
            proofs.insert(branch.id.clone(), proof);
        }
    }
    proofs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::funnel_v2::{collect_q0_observations, q0_observation_collapse};

    #[test]
    fn unix_secs_to_iso_date_matches_known_dates() {
        assert_eq!(unix_secs_to_iso_date(0), "1970-01-01");
        assert_eq!(unix_secs_to_iso_date(1_704_067_200), "2024-01-01");
        assert_eq!(unix_secs_to_iso_date(1_709_164_800), "2024-02-29");
        assert_eq!(unix_secs_to_iso_date(1_798_243_200), "2026-12-26");
        let today = current_utc_iso_date();
        assert!(iso_date(&today), "valid ISO date: {today}");
    }

    #[test]
    fn resolve_as_of_date_validates_or_defaults() {
        assert_eq!(
            resolve_as_of_date(Some("2026-12-26")).expect("valid"),
            "2026-12-26"
        );
        assert!(resolve_as_of_date(Some("not-a-date")).is_err());
        assert!(resolve_as_of_date(Some("2026-13-40")).is_err());
        let defaulted = resolve_as_of_date(None).expect("default");
        assert!(iso_date(&defaulted));
        assert_ne!(defaulted, "1970-01-01");
    }

    #[test]
    fn observation_selection_default_vs_explicit_empty_in_digest_and_q0() {
        let base = "pub abi CounterAbi {
    fn total() -> Int;
    rule bump();
}
pub machine Base : CounterAbi {
    tapes { x: Int, }
    rule bump() { x: n => n + 1 }
    rule total() -> Int { x: n, } where { n }
}
machine Impl : CounterAbi {
    tapes { y: Int, }
    rule bump() { y: n => n + 1 }
    rule total() -> Int { y: n, } where { n }
}
test b0 { Base::init({ x: 0 }).total() }
test b1 { Base::init({ x: 5 }).bump().total() }
";
        let default_src = format!("{base}refinement R : Impl => Base {{}}\n");
        let empty_src = format!("{base}refinement R : Impl => Base {{ observes = {{}}; }}\n");
        let default_core = kayo_lang_eval::lang::elaborate_spec(&default_src).expect("default");
        let empty_core = kayo_lang_eval::lang::elaborate_spec(&empty_src).expect("empty");

        assert_ne!(
            default_core.semantic_digest, empty_core.semantic_digest,
            "omitted observes (Default) and explicit `observes = {{}}` must hash distinctly"
        );
        let default_table = default_core.digest_table();
        let empty_table = empty_core.digest_table();
        let key = (DeclNamespace::Refinement, "R".to_owned());
        assert_ne!(
            default_table.defs[&key].interface,
            empty_table.defs[&key].interface
        );

        // Explicit `observes = {}` must be rejected by Q0.
        let err = collect_q0_observations(&empty_core, "R").expect_err("explicit empty rejected");
        assert_eq!(err.gate, GateId::Q0);
        assert_eq!(err.witness.as_deref(), Some("observes = {}"));
        let err2 = q0_observation_collapse(&empty_core, "R", &[]).expect_err("explicit empty");
        assert_eq!(err2.witness.as_deref(), Some("observes = {}"));

        // Omitted observes (Default) must succeed on distinct witness outcomes.
        let samples = collect_q0_observations(&default_core, "R").expect("default allowed");
        assert_eq!(samples.len(), 2);
        let q0 = q0_observation_collapse(&default_core, "R", &samples);
        assert!(q0.is_ok(), "Default observes must pass Q0: {q0:?}");
    }
}

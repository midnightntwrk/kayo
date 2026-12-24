//! `kayo selftest prims`: 8-leg boundary-matrix parity of the single guarded primitives table.
//!
//! Wired directly to [`kayo_lang_verify::lang::selftest_prims::run_prims_selftest_with`]; any
//! divergence, leg error, exhausted case, or empty leg exits non-zero.
//!
//! `kayo selftest frontend`: generated programs through parsing, elaboration and evaluation,
//! wired to [`kayo_lang_verify::lang::selftest_frontend::run_frontend_selftest`].

use std::collections::BTreeMap;
use std::fmt::Write as _;

use clap::{Args, Subcommand};
use kayo_lang_verify::lang::selftest_frontend::{FrontendReport, run_frontend_selftest};
use kayo_lang_verify::lang::selftest_prims::{
    Leg, MpmathStatus, PrimsSelftestOptions, PrimsSelftestReport, run_prims_selftest_with,
};
use serde::Serialize;

use crate::CliError;

/// `kayo selftest` subcommands.
#[derive(Debug, Subcommand)]
pub enum SelftestCommand {
    /// Parity of every guarded primitive across `val::prims`, `const_eval`, `CoreEval`,
    /// `eval.kayo`, Native, Z3 `QF_BV`, Z3 Int, and Lean.
    Prims(PrimsArgs),
    /// Generated programs, binder skeletons, source transforms and type mutants against their
    /// expected outcomes on `CoreEval`, Native and Lean.
    Frontend(FrontendArgs),
}

/// Options of `kayo selftest frontend`.
#[derive(Debug, Args)]
pub struct FrontendArgs {
    /// Generated programs for each language feature.
    #[arg(long, default_value_t = 16, value_parser = positive)]
    pub per_feature: usize,
}

fn positive(text: &str) -> Result<usize, String> {
    match text.parse() {
        Ok(0) => Err("must be at least 1".to_owned()),
        Ok(n) => Ok(n),
        Err(err) => Err(format!("{err}")),
    }
}

/// Options of `kayo selftest prims`.
#[derive(Debug, Args)]
#[expect(clippy::struct_excessive_bools, reason = "one switch per optional leg")]
pub struct PrimsArgs {
    /// Skip the self-hosted `eval.kayo` leg.
    #[arg(long)]
    pub no_self_hosted: bool,
    /// Skip the Native (`rustc`) leg.
    #[arg(long)]
    pub no_native: bool,
    /// Skip both Z3 legs.
    #[arg(long)]
    pub no_z3: bool,
    /// Skip the Lean leg.
    #[arg(long)]
    pub no_lean: bool,
}

/// Display name of a leg in the parity table.
#[must_use]
pub const fn leg_label(leg: Leg) -> &'static str {
    match leg {
        Leg::Reference => "val::prims",
        Leg::ConstEval => "const_eval",
        Leg::CoreEval => "CoreEval",
        Leg::SelfHosted => "eval.kayo",
        Leg::Native => "Native",
        Leg::Z3Bv => "Z3 QF_BV",
        Leg::Z3Lia => "Z3 Int",
        Leg::Lean => "Lean",
    }
}

#[derive(Serialize)]
struct LegView {
    leg: &'static str,
    id: &'static str,
    status: &'static str,
    compared: usize,
    agreed: usize,
    not_covered: usize,
    exhausted: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

#[derive(Serialize)]
struct DivergenceView {
    op: String,
    width: String,
    a: String,
    b: String,
    leg: &'static str,
    expected: String,
    actual: String,
}

/// Comparison of the float arithmetic with the optional Python package `mpmath`.
#[derive(Serialize)]
struct MpmathView {
    /// `agreed`, `skipped` or `failed`.
    status: &'static str,
    compared: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<String>,
}

impl MpmathView {
    fn new(status: &MpmathStatus) -> Self {
        let (status, compared, detail) = match status {
            MpmathStatus::Available(n) => ("agreed", *n, None),
            MpmathStatus::Unavailable(reason) => ("skipped", 0, Some(reason.clone())),
            MpmathStatus::Failed(e) => ("failed", 0, Some(e.clone())),
        };
        Self {
            status,
            compared,
            detail,
        }
    }
}

#[derive(Serialize)]
struct ReportView {
    schema: &'static str,
    passed: bool,
    /// Legs that ran and agreed with the reference (`ok`).
    legs_ok: usize,
    /// Total legs of the matrix.
    legs_total: usize,
    /// `PASS (n/8)` or `FAIL (n/8)`; `skipped_checks` lists what it does not cover.
    verdict: String,
    /// Optional checks that did not run.
    skipped_checks: Vec<&'static str>,
    mpmath: MpmathView,
    cases: usize,
    reference: BTreeMap<&'static str, usize>,
    reference_fails: BTreeMap<String, usize>,
    legs: Vec<LegView>,
    divergence_count: usize,
    divergences: Vec<DivergenceView>,
}

fn leg_status(l: &kayo_lang_verify::lang::selftest_prims::LegReport) -> &'static str {
    if l.error.is_some() {
        "error"
    } else if l.exhausted > 0 {
        "exhausted"
    } else if l.agreed != l.compared {
        "diverged"
    } else if l.compared == 0 && l.leg != Leg::Reference {
        "empty"
    } else {
        "ok"
    }
}

/// Legs of the full 8-leg parity matrix.
const MATRIX_LEGS: usize = 8;

fn view(r: &PrimsSelftestReport) -> ReportView {
    let [ok, fail, stuck, undef] = r.reference_tags;
    let legs_ok = r.legs.iter().filter(|l| leg_status(l) == "ok").count();
    let legs_total = MATRIX_LEGS.max(r.legs.len());
    let passed = r.passed();
    let mpmath = MpmathView::new(&r.mpmath_status);
    ReportView {
        schema: "kayo-selftest-prims",
        passed,
        legs_ok,
        legs_total,
        verdict: format!(
            "{} ({legs_ok}/{legs_total})",
            if passed { "PASS" } else { "FAIL" }
        ),
        skipped_checks: (mpmath.status == "skipped")
            .then_some("mpmath")
            .into_iter()
            .collect(),
        mpmath,
        cases: r.cases,
        reference: BTreeMap::from([("ok", ok), ("fail", fail), ("stuck", stuck), ("undef", undef)]),
        reference_fails: r.reference_fails.clone(),
        legs: r
            .legs
            .iter()
            .map(|l| LegView {
                leg: leg_label(l.leg),
                id: l.leg.name(),
                status: leg_status(l),
                compared: l.compared,
                agreed: l.agreed,
                not_covered: l.not_covered,
                exhausted: l.exhausted,
                error: l.error.clone(),
            })
            .collect(),
        divergence_count: r.divergence_count,
        divergences: r
            .divergences
            .iter()
            .map(|d| DivergenceView {
                op: d.op.name().to_owned(),
                width: format!("{:?}", d.width),
                a: d.a.clone(),
                b: d.b.clone(),
                leg: leg_label(d.leg),
                expected: format!("{:?}", d.expected),
                actual: format!("{:?}", d.actual),
            })
            .collect(),
    }
}

/// Runs `kayo selftest` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on JSON failure.
pub fn run(cmd: &SelftestCommand, json_output: bool) -> Result<(bool, String), CliError> {
    let args = match cmd {
        SelftestCommand::Prims(args) => args,
        SelftestCommand::Frontend(args) => {
            return render_frontend(&run_frontend_selftest(args.per_feature), json_output);
        }
    };
    let report = run_prims_selftest_with(PrimsSelftestOptions {
        self_hosted: !args.no_self_hosted,
        native: !args.no_native,
        z3: !args.no_z3,
        lean: !args.no_lean,
    });
    let v = view(&report);
    if json_output {
        let mut out = serde_json::to_string_pretty(&v)?;
        out.push('\n');
        return Ok((v.passed, out));
    }
    Ok((v.passed, render_prims(&v)))
}

fn render_prims(v: &ReportView) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "kayo selftest prims: {} cases (reference ok={} fail={} stuck={} undef={})",
        v.cases, v.reference["ok"], v.reference["fail"], v.reference["stuck"], v.reference["undef"]
    );
    let _ = writeln!(
        out,
        "  {:<11} {:>9} {:>9} {:>12} {:>10}  status",
        "leg", "compared", "agreed", "not-covered", "exhausted"
    );
    for l in &v.legs {
        let _ = writeln!(
            out,
            "  {:<11} {:>9} {:>9} {:>12} {:>10}  {}{}",
            l.leg,
            l.compared,
            l.agreed,
            l.not_covered,
            l.exhausted,
            l.status,
            l.error.as_ref().map(|e| format!(": {e}")).unwrap_or_default()
        );
    }
    let _ = writeln!(out, "  divergences: {}", v.divergence_count);
    for d in &v.divergences {
        let _ = writeln!(
            out,
            "    {} {} {} {} on {}: expected {}, got {}",
            d.op, d.width, d.a, d.b, d.leg, d.expected, d.actual
        );
    }
    let detail = v.mpmath.detail.as_ref().map(|d| format!(": {d}"));
    let _ = writeln!(
        out,
        "  mpmath: {}, {} compared{}",
        v.mpmath.status,
        v.mpmath.compared,
        detail.unwrap_or_default()
    );
    let _ = write!(out, "  verdict: {}", v.verdict);
    for check in &v.skipped_checks {
        let _ = write!(out, "; {check} SKIPPED");
    }
    out.push('\n');
    out
}

#[derive(Serialize)]
struct TypeMutationsView<'a> {
    erased: usize,
    overwritten: usize,
    swapped: usize,
    failures: &'a [String],
}

#[derive(Serialize)]
struct NotRunView {
    leg: &'static str,
    reason: String,
}

#[derive(Serialize)]
struct FrontendView<'a> {
    schema: &'static str,
    passed: bool,
    /// `PASS (n/3 legs)` or `FAIL (n/3 legs)`.
    verdict: String,
    feature_cases: usize,
    binder_cases: usize,
    type_mutations: TypeMutationsView<'a>,
    /// Legs that did not run.
    not_run: Vec<NotRunView>,
    failures: &'a [String],
}

/// Legs of the frontend self test: `CoreEval`, Native and Lean.
const FRONTEND_LEGS: usize = 3;
/// Failures printed in text output.
const MAX_SHOWN_FAILURES: usize = 20;

fn render_frontend(r: &FrontendReport, json: bool) -> Result<(bool, String), CliError> {
    let ran = FRONTEND_LEGS.saturating_sub(r.not_run.len());
    let types = &r.type_mutations;
    let checked = r.feature_cases > 0 && r.binder_cases > 0 && ran > 0;
    let passed = checked && r.failures.is_empty() && types.failures.is_empty();
    let view = FrontendView {
        schema: "kayo-selftest-frontend",
        passed,
        verdict: format!(
            "{} ({ran}/{FRONTEND_LEGS} legs)",
            if passed { "PASS" } else { "FAIL" }
        ),
        feature_cases: r.feature_cases,
        binder_cases: r.binder_cases,
        type_mutations: TypeMutationsView {
            erased: types.erased,
            overwritten: types.overwritten,
            swapped: types.swapped,
            failures: &types.failures,
        },
        not_run: r
            .not_run
            .iter()
            .map(|(leg, reason)| NotRunView {
                leg: leg.as_str(),
                reason: reason.to_string(),
            })
            .collect(),
        failures: &r.failures,
    };
    if json {
        let mut out = serde_json::to_string_pretty(&view)?;
        out.push('\n');
        return Ok((passed, out));
    }
    let mut out = format!(
        "kayo selftest frontend: {} feature program(s), {} binder skeleton(s)\n  \
         type mutants: {} erased, {} overwritten, {} swapped\n",
        r.feature_cases, r.binder_cases, types.erased, types.overwritten, types.swapped
    );
    for leg in &view.not_run {
        let _ = writeln!(out, "  leg {} NOT RUN: {}", leg.leg, leg.reason);
    }
    let failures: Vec<&String> = r.failures.iter().chain(&types.failures).collect();
    let _ = writeln!(out, "  failures: {}", failures.len());
    for failure in failures.iter().take(MAX_SHOWN_FAILURES) {
        let _ = writeln!(out, "    {}", failure.replace('\n', "\n    "));
    }
    if failures.len() > MAX_SHOWN_FAILURES {
        let more = failures.len() - MAX_SHOWN_FAILURES;
        let _ = writeln!(out, "    {more} more in the --json report");
    }
    let _ = writeln!(out, "  verdict: {}", view.verdict);
    Ok((passed, out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_verify::lang::compare::{CompareLeg, NotRunReason};
    use kayo_lang_verify::lang::selftest_prims::LegReport;

    fn prims(mpmath: MpmathStatus) -> PrimsSelftestReport {
        PrimsSelftestReport {
            cases: 1,
            reference_tags: [1, 0, 0, 0],
            reference_fails: BTreeMap::new(),
            legs: Leg::ALL
                .iter()
                .map(|leg| LegReport {
                    leg: *leg,
                    compared: 1,
                    agreed: 1,
                    not_covered: 0,
                    exhausted: 0,
                    error: None,
                })
                .collect(),
            divergence_count: 0,
            divergences: Vec::new(),
            values: Vec::new(),
            mpmath_status: mpmath,
        }
    }

    #[test]
    fn selftest_prims_shows_a_skipped_mpmath_check() {
        let skipped = view(&prims(MpmathStatus::Unavailable(
            "`python3` or `mpmath` is not installed".to_owned(),
        )));
        assert_eq!(skipped.verdict, "PASS (8/8)");
        let text = render_prims(&skipped);
        assert!(
            text.contains("verdict: PASS (8/8); mpmath SKIPPED\n"),
            "{text}"
        );
        let json = serde_json::to_value(&skipped).expect("json");
        assert_eq!(json["skipped_checks"], serde_json::json!(["mpmath"]));
        assert_eq!(json["mpmath"]["status"], "skipped");

        let agreed = view(&prims(MpmathStatus::Available(5)));
        let text = render_prims(&agreed);
        assert!(text.contains("mpmath: agreed, 5 compared\n"), "{text}");
        assert!(text.contains("verdict: PASS (8/8)\n"), "{text}");
        assert!(agreed.skipped_checks.is_empty());

        let failed = view(&prims(MpmathStatus::Failed("2 != 3".to_owned())));
        assert!(
            !failed.passed && render_prims(&failed).contains("mpmath: failed, 0 compared: 2 != 3")
        );
    }

    #[test]
    fn selftest_frontend_fails_on_a_failure_and_lists_legs_that_did_not_run() {
        let mut report = run_frontend_selftest(1);
        report.not_run = vec![(CompareLeg::Lean, NotRunReason::NoCases)];
        let (clean, text) = render_frontend(&report, false).expect("text");
        assert!(clean, "{text}");
        assert!(text.contains("leg lean NOT RUN: 0 cases"), "{text}");
        assert!(text.contains("PASS (2/3 legs)"), "{text}");

        report
            .type_mutations
            .failures
            .push("mutant accepted".to_owned());
        let (clean, json) = render_frontend(&report, true).expect("json");
        let json: serde_json::Value = serde_json::from_str(&json).expect("json");
        assert!(!clean && json["passed"] == false);
        assert_eq!(json["type_mutations"]["failures"][0], "mutant accepted");
        assert_eq!(json["not_run"][0]["leg"], "lean");

        report.type_mutations.failures.clear();
        report.not_run = vec![(CompareLeg::Lean, NotRunReason::NoCases); FRONTEND_LEGS];
        assert!(
            !render_frontend(&report, false).expect("text").0,
            "no leg ran"
        );
    }
}

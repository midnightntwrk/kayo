//! `kayo selftest prims`: 8-leg boundary-matrix parity of the single guarded primitives table.
//!
//! Wired directly to [`kayo_lang_verify::lang::selftest_prims::run_prims_selftest_with`]; any
//! divergence, leg error, exhausted case, or empty leg exits non-zero.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use clap::{Args, Subcommand};
use kayo_lang_verify::lang::selftest_prims::{
    Leg, PrimsSelftestOptions, PrimsSelftestReport, run_prims_selftest_with,
};
use serde::Serialize;

use crate::CliError;

/// `kayo selftest` subcommands.
#[derive(Debug, Subcommand)]
pub enum SelftestCommand {
    /// Parity of every guarded primitive across `val::prims`, `const_eval`, `CoreEval`,
    /// `eval.kayo`, Native, Z3 `QF_BV`, Z3 Int, and Lean.
    Prims(PrimsArgs),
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

#[derive(Serialize)]
struct ReportView {
    schema: &'static str,
    passed: bool,
    /// Legs that ran and agreed with the reference (`ok`).
    legs_ok: usize,
    /// Total legs of the matrix.
    legs_total: usize,
    /// `PASS (n/8)` or `FAIL (n/8)`.
    verdict: String,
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
    ReportView {
        schema: "kayo-selftest-prims",
        passed,
        legs_ok,
        legs_total,
        verdict: format!(
            "{} ({legs_ok}/{legs_total})",
            if passed { "PASS" } else { "FAIL" }
        ),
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
    let SelftestCommand::Prims(args) = cmd;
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
    let _ = writeln!(out, "  verdict: {}", v.verdict);
    Ok((v.passed, out))
}

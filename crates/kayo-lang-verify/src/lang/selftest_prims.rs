#![forbid(unsafe_code)]
//! `kayo selftest prims`: parity of the single guarded primitives table, of `F32`/`F64`
//! arithmetic, and of `Map`/`Set` key order.
//!
//! Every admitted `(primitive, width, a, b)` over [`BOUNDARY`] × [`BOUNDARY`] and over
//! [`INTERIOR_PAIRS`] is evaluated by
//! the [`Leg`]s and compared as `Run (Out decimal)` against the [`Leg::Reference`] table
//! ([`kayo_lang_core::lang::val::prims`]).
//! Any disagreement on an `ok` value, `fail` code, `stuck`, or `undef` label is a divergence;
//! an enabled leg that cannot run, errors, or exhausts a resource fails the selftest closed.
//!
//! [`ValueSuite::Float`] and [`ValueSuite::KeyOrder`] run `.kayo` tests on `CoreEval`, Native, and
//! Lean and compare each result with a pinned value that no leg computed.

use super::compare::{CanonicalOutcome, CompareLeg, compare_core_all_tests};
use super::core_eval::{EvalOutcome, NormativeLimits, eval_fn_with_coverage};
use super::core_ir::{BuiltinOp, CoreProgram, Expr, IntWidth, TestDecl};
use super::ide::{LawProofEntry, LawProofStatus};
use super::smt_ir::prims as smt;
use super::u256::KayoU256;
use super::val::prims::{self, PrimOp};
use super::val::{CodeInterner, CtorVal, EvalFlow, ExhaustReason, KayoOut, KayoRun, Val};
use kayo_native_rt::{KayoF32, KayoF64, KayoInt};
use kayo_process::ProcessSpec;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Boundary operand values, as signed decimals.
pub const BOUNDARY: [&str; 21] = [
    "0",
    "1",
    "2",
    "7",
    "8",
    "15",
    "16",
    "31",
    "32",
    "63",
    "64",
    "127",
    "128",
    "255",
    "65535",
    "4294967295",
    "18446744073709551615",
    "-9223372036854775808",
    "9223372036854775807",
    "-1",
    "115792089237316195423570985008687907853269984665640564039457584007913129639935",
];

/// Asymmetric operand pairs away from the [`BOUNDARY`] values, as signed decimals.
///
/// They have inexact quotients, quotients next to an integer, and shift amounts strictly inside
/// each width, where an off-by-one in shift, division, or remainder agrees on every boundary pair.
pub const INTERIOR_PAIRS: [(&str, &str); 40] = [
    ("13", "5"),
    ("5", "13"),
    ("100", "101"),
    ("101", "100"),
    ("200", "7"),
    ("90", "5"),
    ("181", "3"),
    ("181", "6"),
    ("250", "11"),
    ("173", "9"),
    ("6", "250"),
    ("1000", "33"),
    ("51", "1000"),
    ("40503", "9"),
    ("40503", "13"),
    ("54321", "123"),
    ("123456789", "33"),
    ("2654435769", "29"),
    ("2654435769", "65521"),
    ("3000000019", "17"),
    ("1234567890123456789", "65"),
    ("1234567890123456789", "987654321"),
    ("12297829382473034411", "37"),
    ("12297829382473034411", "61"),
    ("11400714819323198485", "4294967311"),
    ("-13", "5"),
    ("13", "-5"),
    ("-13", "-5"),
    ("-5", "13"),
    ("-100", "-101"),
    ("-1000", "33"),
    ("-1234567890123456789", "3"),
    ("-1234567890123456789", "61"),
    ("-1234567890123456789", "987654321"),
    ("1234567890123456789", "-987654321"),
    (MID_U256, "130"),
    (MID_U256, "200"),
    (MID_U256, "257"),
    (MID_U256, "340282366920938463463374607431768211507"),
    ("340282366920938463463374607431768211507", MID_U256),
];

const MID_U256: &str =
    "71563446777022297856526126342750658392501306254664949883333486863006233104021";

/// Integer widths of the matrix.
pub const WIDTHS: [IntWidth; 7] = [
    IntWidth::U8,
    IntWidth::U16,
    IntWidth::U32,
    IntWidth::U64,
    IntWidth::I64,
    IntWidth::U256,
    IntWidth::Int,
];

/// An evaluation leg of the selftest.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Leg {
    /// `val::prims`, the single guarded primitives table.
    Reference,
    /// `stdlib_pure` operator and builtin evaluation used by constant evaluation.
    ConstEval,
    /// `CoreEval` on elaborated `.kayo` functions.
    CoreEval,
    /// Self-hosted `eval.kayo` (`eval_bin_arith` / `eval_width_qual`) run under `CoreEval`.
    SelfHosted,
    /// Emitted Native Rust, compiled with `rustc` and run by the Native runner.
    Native,
    /// `QF_BV` `tag ++ payload` lowering, reduced by `z3`.
    Z3Bv,
    /// The prover's `QF_LIA` lowering, reduced by `z3`.
    Z3Lia,
    /// `KayoPrelude.Arithmetic` instances run by `lake env lean`, plus the `KayoM.lean` layout.
    Lean,
}

impl Leg {
    /// Every leg in report order.
    pub const ALL: [Self; 8] = [
        Self::Reference,
        Self::ConstEval,
        Self::CoreEval,
        Self::SelfHosted,
        Self::Native,
        Self::Z3Bv,
        Self::Z3Lia,
        Self::Lean,
    ];

    /// Stable leg name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Reference => "reference",
            Self::ConstEval => "const-eval",
            Self::CoreEval => "core-eval",
            Self::SelfHosted => "self-hosted-eval.kayo",
            Self::Native => "native",
            Self::Z3Bv => "z3-qf_bv",
            Self::Z3Lia => "z3-prover-lia",
            Self::Lean => "lean-kayo-prelude",
        }
    }
}

/// Which optional legs to run; every enabled leg is required.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one switch per independent leg"
)]
pub struct PrimsSelftestOptions {
    /// Run [`Leg::SelfHosted`].
    pub self_hosted: bool,
    /// Run [`Leg::Native`].
    pub native: bool,
    /// Run [`Leg::Z3Bv`] and [`Leg::Z3Lia`].
    pub z3: bool,
    /// Run [`Leg::Lean`].
    pub lean: bool,
}

impl Default for PrimsSelftestOptions {
    fn default() -> Self {
        Self {
            self_hosted: true,
            native: true,
            z3: true,
            lean: true,
        }
    }
}

/// Per-leg parity statistics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegReport {
    /// The leg.
    pub leg: Leg,
    /// Cases compared against the reference.
    pub compared: usize,
    /// Compared cases that agreed.
    pub agreed: usize,
    /// Cases outside this leg's lowering (for example shifts in the prover's `QF_LIA`).
    pub not_covered: usize,
    /// Cases on which the leg exhausted a resource.
    pub exhausted: usize,
    /// Leg-level failure (unavailable tool, build error, protocol error, value-check divergence).
    pub error: Option<String>,
}

/// One disagreement with the reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    /// Primitive.
    pub op: PrimOp,
    /// Width.
    pub width: IntWidth,
    /// Left operand.
    pub a: String,
    /// Right operand.
    pub b: String,
    /// Diverging leg.
    pub leg: Leg,
    /// Reference outcome.
    pub expected: KayoRun<String>,
    /// Leg outcome.
    pub actual: KayoRun<String>,
}

/// A group of `.kayo` tests with pinned results.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueSuite {
    /// `F32`/`F64` arithmetic, comparison, and conversion on IEEE 754 bit patterns.
    Float,
    /// Declaration order of enum and struct keys in `Map` and `Set`.
    KeyOrder,
}

impl ValueSuite {
    /// Stable suite name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Float => "float",
            Self::KeyOrder => "key-order",
        }
    }
}

/// Parity of one leg with the pinned results of one [`ValueSuite`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueReport {
    /// The suite.
    pub suite: ValueSuite,
    /// The leg.
    pub leg: Leg,
    /// Tests compared against their pinned result.
    pub compared: usize,
    /// One line per test whose result differs.
    pub divergences: Vec<String>,
}

/// Comparison of the reference float arithmetic with `mpmath` at high precision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MpmathStatus {
    /// The comparison did not run, for this reason.
    Unavailable(String),
    /// `mpmath` ran and agreed on this number of operations.
    Available(usize),
    /// A result differs, or the comparison did not finish.
    Failed(String),
}

/// Result of [`run_prims_selftest`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrimsSelftestReport {
    /// Admitted `(primitive, width, a, b)` cases.
    pub cases: usize,
    /// Reference outcomes by `Out` tag (`ok`, `fail`, `stuck`, `undef`).
    pub reference_tags: [usize; 4],
    /// Reference `fail` outcomes by failure name.
    pub reference_fails: BTreeMap<String, usize>,
    /// Per-leg statistics, in [`Leg::ALL`] order for the legs that were enabled.
    pub legs: Vec<LegReport>,
    /// Total divergences.
    pub divergence_count: usize,
    /// The first divergences (at most [`MAX_REPORTED_DIVERGENCES`]).
    pub divergences: Vec<Divergence>,
    /// Value checks, one per suite and enabled leg.
    pub values: Vec<ValueReport>,
    /// Optional `mpmath` comparison. An unavailable `mpmath` does not fail the selftest.
    pub mpmath_status: MpmathStatus,
}

/// Cap on [`PrimsSelftestReport::divergences`].
pub const MAX_REPORTED_DIVERGENCES: usize = 64;

impl PrimsSelftestReport {
    /// Whether every enabled leg ran to completion and agreed with the reference on every case.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.divergence_count == 0
            && self
                .values
                .iter()
                .all(|v| v.compared > 0 && v.divergences.is_empty())
            && !matches!(self.mpmath_status, MpmathStatus::Failed(_))
            && self.legs.iter().all(|l| {
                l.error.is_none() && l.exhausted == 0 && (l.compared > 0 || l.leg == Leg::Reference)
            })
    }

    /// Human-readable parity matrix.
    #[must_use]
    pub fn summary(&self) -> String {
        let mut s = String::new();
        let [ok, fail, stuck, undef] = self.reference_tags;
        let _ = writeln!(
            s,
            "prims selftest: {} cases; reference ok={ok} fail={fail} stuck={stuck} undef={undef}",
            self.cases
        );
        for (name, n) in &self.reference_fails {
            let _ = writeln!(s, "  fail {name}: {n}");
        }
        for l in &self.legs {
            let _ = writeln!(
                s,
                "  {:<22} compared={:<6} agreed={:<6} not-covered={:<6} exhausted={} {}",
                l.leg.name(),
                l.compared,
                l.agreed,
                l.not_covered,
                l.exhausted,
                l.error.as_deref().map_or("ok", |e| e),
            );
        }
        let _ = writeln!(s, "  divergences: {}", self.divergence_count);
        for d in &self.divergences {
            let _ = writeln!(
                s,
                "    {} {:?} {} {}: {} expected {:?}, got {:?}",
                d.op.name(),
                d.width,
                d.a,
                d.b,
                d.leg.name(),
                d.expected,
                d.actual
            );
        }
        for v in &self.values {
            let _ = writeln!(
                s,
                "  {:<9} on {:<16} compared={:<4} divergences={}",
                v.suite.name(),
                v.leg.name(),
                v.compared,
                v.divergences.len()
            );
            for d in &v.divergences {
                let _ = writeln!(s, "    {d}");
            }
        }
        let _ = writeln!(s, "  mpmath: {:?}", self.mpmath_status);
        let _ = writeln!(
            s,
            "  verdict: {}",
            if self.passed() { "PASS" } else { "FAIL" }
        );
        s
    }
}

/// One matrix case.
struct Case {
    op: PrimOp,
    w: IntWidth,
    a: &'static str,
    b: &'static str,
    va: Val,
    vb: Val,
}

/// A leg's answer for one case: `None` when outside the leg's lowering.
type Cell = Option<Result<KayoRun<String>, String>>;

/// Runs every leg with [`PrimsSelftestOptions::default`].
#[must_use]
pub fn run_prims_selftest() -> PrimsSelftestReport {
    run_prims_selftest_with(PrimsSelftestOptions::default())
}

/// Runs the reference, const-eval, and `CoreEval` legs plus the legs enabled in `opts`.
#[must_use]
pub fn run_prims_selftest_with(opts: PrimsSelftestOptions) -> PrimsSelftestReport {
    let cases = matrix();
    let mut interner = CodeInterner::new();
    let reference: Vec<KayoRun<String>> = cases
        .iter()
        .map(|c| match reference_out(c) {
            Some(out) => KayoRun::Done(out.map(|v| decimal(&v))),
            None => KayoRun::Done(KayoOut::Fail(prims::codes::TYPE_MISMATCH)),
        })
        .collect();
    let program = elaborate_program();
    let mut legs: Vec<(Leg, Result<Vec<Cell>, String>)> = vec![(
        Leg::Reference,
        Ok(cases
            .iter()
            .map(|c| {
                Some(reference_out(c).map_or_else(
                    || Err("not in table".to_owned()),
                    |o| Ok(KayoRun::Done(o.map(|v| decimal(&v)))),
                ))
            })
            .collect()),
    )];
    legs.push((
        Leg::ConstEval,
        program
            .as_ref()
            .map_err(Clone::clone)
            .map(|core| const_eval_leg(core, &cases, &mut interner)),
    ));
    legs.push((
        Leg::CoreEval,
        program
            .as_ref()
            .map_err(Clone::clone)
            .map(|core| core_eval_leg(core, &cases, &mut interner)),
    ));
    if opts.self_hosted {
        legs.push((Leg::SelfHosted, self_hosted_leg(&cases, &mut interner)));
    }
    if opts.native {
        legs.push((
            Leg::Native,
            program
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|core| native_leg(core, &cases, &mut interner)),
        ));
    }
    if opts.z3 {
        legs.push((Leg::Z3Bv, z3_bv_leg(&cases)));
        legs.push((Leg::Z3Lia, z3_lia_leg(&cases)));
    }
    if opts.lean {
        legs.push((Leg::Lean, lean_leg(&cases, &mut interner)));
    }
    let mut report = tally(&cases, &reference, legs, &interner);
    let value_legs: Vec<Leg> = [(Leg::CoreEval, true), (Leg::Native, opts.native), (Leg::Lean, opts.lean)]
        .into_iter()
        .filter_map(|(leg, enabled)| enabled.then_some(leg))
        .collect();
    for (suite, source, expected) in [
        (ValueSuite::Float, float_source(), float_expected()),
        (
            ValueSuite::KeyOrder,
            KEY_ORDER_SOURCE.to_owned(),
            key_order_expected(),
        ),
    ] {
        report.add_values(run_value_suite(suite, &source, &expected, &value_legs));
    }
    report.add_mpmath(mpmath_check());
    report
}

impl PrimsSelftestReport {
    fn fail_leg(&mut self, leg: Leg, error: String) {
        if let Some(l) = self.legs.iter_mut().find(|l| l.leg == leg)
            && l.error.is_none()
        {
            l.error = Some(error);
        }
    }

    /// Adds value checks and records the first divergence of each as an error of its leg.
    fn add_values(&mut self, values: Vec<ValueReport>) {
        for v in values {
            if let Some(d) = v.divergences.first() {
                self.fail_leg(v.leg, format!("{}: {d}", v.suite.name()));
            }
            self.values.push(v);
        }
    }

    fn add_mpmath(&mut self, status: MpmathStatus) {
        if let MpmathStatus::Failed(e) = &status {
            self.fail_leg(Leg::Reference, format!("mpmath: {e}"));
        }
        self.mpmath_status = status;
    }
}

/// Runs the tests of `source` on `legs` and compares them with the `(test, value)` pairs in
/// `expected`.
fn run_value_suite(
    suite: ValueSuite,
    source: &str,
    expected: &[(String, String)],
    legs: &[Leg],
) -> Vec<ValueReport> {
    let failed = |leg: Leg, error: String| ValueReport {
        suite,
        leg,
        compared: 0,
        divergences: vec![error],
    };
    let core = match super::elaborate_spec(source) {
        Ok(core) => core,
        Err(e) => {
            return legs
                .iter()
                .map(|&leg| failed(leg, format!("source: {e:?}")))
                .collect();
        }
    };
    let compare_legs: Vec<(Leg, CompareLeg)> = legs
        .iter()
        .filter_map(|&leg| {
            let c = match leg {
                Leg::CoreEval => CompareLeg::CoreEval,
                Leg::Native => CompareLeg::Native,
                Leg::Lean => CompareLeg::Lean,
                Leg::Reference | Leg::ConstEval | Leg::SelfHosted | Leg::Z3Bv | Leg::Z3Lia => {
                    return None;
                }
            };
            Some((leg, c))
        })
        .collect();
    let requested: Vec<CompareLeg> = compare_legs.iter().map(|(_, c)| *c).collect();
    let outcomes = compare_core_all_tests(&core, &requested);
    compare_legs
        .iter()
        .map(|(leg, c)| {
            let got: Vec<(&str, Option<&CanonicalOutcome>)> = outcomes
                .iter()
                .map(|(name, by_leg)| (name.as_str(), by_leg.get(c)))
                .collect();
            compare_values(suite, *leg, expected, &got)
        })
        .collect()
}

/// Compares the outcomes of one leg with the pinned results; a missing or extra test diverges.
fn compare_values(
    suite: ValueSuite,
    leg: Leg,
    expected: &[(String, String)],
    got: &[(&str, Option<&CanonicalOutcome>)],
) -> ValueReport {
    let mut divergences = Vec::new();
    if expected.len() != got.len() {
        divergences.push(format!(
            "{} results for {} tests",
            got.len(),
            expected.len()
        ));
    }
    for ((name, want), (got_name, outcome)) in expected.iter().zip(got) {
        let agrees = name == got_name
            && matches!(outcome, Some(CanonicalOutcome::Finished { value }) if value == want);
        if !agrees {
            divergences.push(format!("{name}: expected {want}, got {got_name}: {outcome:?}"));
        }
    }
    ValueReport {
        suite,
        leg,
        compared: expected.len().min(got.len()),
        divergences,
    }
}

/// `(operation, a, b, result)` on binary32 bit patterns.
///
/// The results were computed from exact rational arithmetic with `roundTiesToEven`.
/// `rem` is the IEEE 754 `remainder`, whose quotient is rounded with `roundTiesToEven`.
/// `sqrt` ignores `b`.
const F32_VECTORS: [(&str, u32, u32, u32); 62] = [
    ("add", 0x0000_0000, 0x8000_0000, 0x0000_0000),
    ("add", 0x8000_0000, 0x8000_0000, 0x8000_0000),
    ("sub", 0x0000_0000, 0x0000_0000, 0x0000_0000),
    ("sub", 0x8000_0000, 0x0000_0000, 0x8000_0000),
    ("add", 0x3f80_0000, 0x3380_0000, 0x3f80_0000),
    ("add", 0x3f80_0001, 0x3380_0000, 0x3f80_0002),
    ("add", 0x3f80_0000, 0x3380_0001, 0x3f80_0001),
    ("sub", 0x3f80_0000, 0x3380_0000, 0x3f7f_ffff),
    ("add", 0x4b80_0000, 0x3f80_0000, 0x4b80_0000),
    ("add", 0x0000_0001, 0x0000_0001, 0x0000_0002),
    ("add", 0x007f_ffff, 0x0000_0001, 0x0080_0000),
    ("sub", 0x0080_0000, 0x0000_0001, 0x007f_ffff),
    ("add", 0x7f7f_ffff, 0x7f7f_ffff, 0x7f80_0000),
    ("sub", 0x7f80_0000, 0x7f80_0000, 0x7fc0_0000),
    ("add", 0x7f80_0000, 0xff80_0000, 0x7fc0_0000),
    ("add", 0x7fc0_0000, 0x3f80_0000, 0x7fc0_0000),
    ("add", 0x7f80_0001, 0x3f80_0000, 0x7fc0_0000),
    ("add", 0x3dcc_cccd, 0x4000_0000, 0x4006_6666),
    ("mul", 0x8000_0000, 0x4040_0000, 0x8000_0000),
    ("mul", 0x0000_0001, 0x3f00_0000, 0x0000_0000),
    ("mul", 0x0000_0001, 0xbf80_0000, 0x8000_0001),
    ("mul", 0x0080_0000, 0x3f00_0000, 0x0040_0000),
    ("mul", 0x007f_ffff, 0x4000_0000, 0x00ff_fffe),
    ("mul", 0x3f80_0001, 0x3f80_0001, 0x3f80_0002),
    ("mul", 0x3dcc_cccd, 0x4040_0000, 0x3e99_999a),
    ("mul", 0x3dcc_cccd, 0x4120_0000, 0x3f80_0000),
    ("mul", 0x7f7f_ffff, 0x4000_0000, 0x7f80_0000),
    ("mul", 0x7f7f_ffff, 0x3f80_0001, 0x7f80_0000),
    ("mul", 0x7f80_0000, 0x0000_0000, 0x7fc0_0000),
    ("mul", 0xff80_0000, 0x4040_0000, 0xff80_0000),
    ("div", 0x3f80_0000, 0x4040_0000, 0x3eaa_aaab),
    ("div", 0xbf80_0000, 0x4120_0000, 0xbdcc_cccd),
    ("div", 0x3f80_0000, 0x0000_0000, 0x7f80_0000),
    ("div", 0x3f80_0000, 0x8000_0000, 0xff80_0000),
    ("div", 0x0000_0000, 0x8000_0000, 0x7fc0_0000),
    ("div", 0x7f80_0000, 0x7f80_0000, 0x7fc0_0000),
    ("div", 0x3f80_0000, 0xff80_0000, 0x8000_0000),
    ("div", 0x0000_0001, 0x4000_0000, 0x0000_0000),
    ("div", 0x0080_0000, 0x4040_0000, 0x002a_aaab),
    ("div", 0x007f_ffff, 0x4120_0000, 0x000c_cccd),
    ("div", 0x3f80_0000, 0x0000_0001, 0x7f80_0000),
    ("div", 0x7f7f_ffff, 0x3dcc_cccd, 0x7f80_0000),
    ("rem", 0xc0b0_0000, 0x4000_0000, 0x3f00_0000),
    ("rem", 0x4040_0000, 0x4000_0000, 0xbf80_0000),
    ("rem", 0x3f80_0000, 0x4000_0000, 0x3f80_0000),
    ("rem", 0x4120_0000, 0x4040_0000, 0x3f80_0000),
    ("rem", 0x3f80_0000, 0x3dcc_cccd, 0xb280_0000),
    ("rem", 0x7f7f_ffff, 0x4040_0000, 0x0000_0000),
    ("rem", 0x0080_0000, 0x0000_0001, 0x0000_0000),
    ("rem", 0x8000_0000, 0x3f80_0000, 0x8000_0000),
    ("rem", 0x3f80_0000, 0x7f80_0000, 0x3f80_0000),
    ("rem", 0x3f80_0000, 0x0000_0000, 0x7fc0_0000),
    ("rem", 0x7f80_0000, 0x3f80_0000, 0x7fc0_0000),
    ("sqrt", 0x8000_0000, 0x8000_0000, 0x8000_0000),
    ("sqrt", 0x4000_0000, 0x4000_0000, 0x3fb5_04f3),
    ("sqrt", 0x4040_0000, 0x4040_0000, 0x3fdd_b3d7),
    ("sqrt", 0x3dcc_cccd, 0x3dcc_cccd, 0x3ea1_e89b),
    ("sqrt", 0x0000_0001, 0x0000_0001, 0x1a35_04f3),
    ("sqrt", 0x007f_ffff, 0x007f_ffff, 0x1fff_ffff),
    ("sqrt", 0x7f7f_ffff, 0x7f7f_ffff, 0x5f7f_ffff),
    ("sqrt", 0xbf80_0000, 0xbf80_0000, 0x7fc0_0000),
    ("sqrt", 0x7f80_0000, 0x7f80_0000, 0x7f80_0000),
];

/// [`F32_VECTORS`] on binary64 bit patterns.
const F64_VECTORS: [(&str, u64, u64, u64); 62] = [
    ("add", 0x0000_0000_0000_0000, 0x8000_0000_0000_0000, 0x0000_0000_0000_0000),
    ("add", 0x8000_0000_0000_0000, 0x8000_0000_0000_0000, 0x8000_0000_0000_0000),
    ("sub", 0x0000_0000_0000_0000, 0x0000_0000_0000_0000, 0x0000_0000_0000_0000),
    ("sub", 0x8000_0000_0000_0000, 0x0000_0000_0000_0000, 0x8000_0000_0000_0000),
    ("add", 0x3ff0_0000_0000_0000, 0x3ca0_0000_0000_0000, 0x3ff0_0000_0000_0000),
    ("add", 0x3ff0_0000_0000_0001, 0x3ca0_0000_0000_0000, 0x3ff0_0000_0000_0002),
    ("add", 0x3ff0_0000_0000_0000, 0x3ca0_0000_0000_0001, 0x3ff0_0000_0000_0001),
    ("sub", 0x3ff0_0000_0000_0000, 0x3ca0_0000_0000_0000, 0x3fef_ffff_ffff_ffff),
    ("add", 0x4340_0000_0000_0000, 0x3ff0_0000_0000_0000, 0x4340_0000_0000_0000),
    ("add", 0x0000_0000_0000_0001, 0x0000_0000_0000_0001, 0x0000_0000_0000_0002),
    ("add", 0x000f_ffff_ffff_ffff, 0x0000_0000_0000_0001, 0x0010_0000_0000_0000),
    ("sub", 0x0010_0000_0000_0000, 0x0000_0000_0000_0001, 0x000f_ffff_ffff_ffff),
    ("add", 0x7fef_ffff_ffff_ffff, 0x7fef_ffff_ffff_ffff, 0x7ff0_0000_0000_0000),
    ("sub", 0x7ff0_0000_0000_0000, 0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("add", 0x7ff0_0000_0000_0000, 0xfff0_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("add", 0x7ff8_0000_0000_0000, 0x3ff0_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("add", 0x7ff0_0000_0000_0001, 0x3ff0_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("add", 0x3fb9_9999_9999_999a, 0x4000_0000_0000_0000, 0x4000_cccc_cccc_cccd),
    ("mul", 0x8000_0000_0000_0000, 0x4008_0000_0000_0000, 0x8000_0000_0000_0000),
    ("mul", 0x0000_0000_0000_0001, 0x3fe0_0000_0000_0000, 0x0000_0000_0000_0000),
    ("mul", 0x0000_0000_0000_0001, 0xbff0_0000_0000_0000, 0x8000_0000_0000_0001),
    ("mul", 0x0010_0000_0000_0000, 0x3fe0_0000_0000_0000, 0x0008_0000_0000_0000),
    ("mul", 0x000f_ffff_ffff_ffff, 0x4000_0000_0000_0000, 0x001f_ffff_ffff_fffe),
    ("mul", 0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0002),
    ("mul", 0x3fb9_9999_9999_999a, 0x4008_0000_0000_0000, 0x3fd3_3333_3333_3334),
    ("mul", 0x3fb9_9999_9999_999a, 0x4024_0000_0000_0000, 0x3ff0_0000_0000_0000),
    ("mul", 0x7fef_ffff_ffff_ffff, 0x4000_0000_0000_0000, 0x7ff0_0000_0000_0000),
    ("mul", 0x7fef_ffff_ffff_ffff, 0x3ff0_0000_0000_0001, 0x7ff0_0000_0000_0000),
    ("mul", 0x7ff0_0000_0000_0000, 0x0000_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("mul", 0xfff0_0000_0000_0000, 0x4008_0000_0000_0000, 0xfff0_0000_0000_0000),
    ("div", 0x3ff0_0000_0000_0000, 0x4008_0000_0000_0000, 0x3fd5_5555_5555_5555),
    ("div", 0xbff0_0000_0000_0000, 0x4024_0000_0000_0000, 0xbfb9_9999_9999_999a),
    ("div", 0x3ff0_0000_0000_0000, 0x0000_0000_0000_0000, 0x7ff0_0000_0000_0000),
    ("div", 0x3ff0_0000_0000_0000, 0x8000_0000_0000_0000, 0xfff0_0000_0000_0000),
    ("div", 0x0000_0000_0000_0000, 0x8000_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("div", 0x7ff0_0000_0000_0000, 0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("div", 0x3ff0_0000_0000_0000, 0xfff0_0000_0000_0000, 0x8000_0000_0000_0000),
    ("div", 0x0000_0000_0000_0001, 0x4000_0000_0000_0000, 0x0000_0000_0000_0000),
    ("div", 0x0010_0000_0000_0000, 0x4008_0000_0000_0000, 0x0005_5555_5555_5555),
    ("div", 0x000f_ffff_ffff_ffff, 0x4024_0000_0000_0000, 0x0001_9999_9999_999a),
    ("div", 0x3ff0_0000_0000_0000, 0x0000_0000_0000_0001, 0x7ff0_0000_0000_0000),
    ("div", 0x7fef_ffff_ffff_ffff, 0x3fb9_9999_9999_999a, 0x7ff0_0000_0000_0000),
    ("rem", 0xc016_0000_0000_0000, 0x4000_0000_0000_0000, 0x3fe0_0000_0000_0000),
    ("rem", 0x4008_0000_0000_0000, 0x4000_0000_0000_0000, 0xbff0_0000_0000_0000),
    ("rem", 0x3ff0_0000_0000_0000, 0x4000_0000_0000_0000, 0x3ff0_0000_0000_0000),
    ("rem", 0x4024_0000_0000_0000, 0x4008_0000_0000_0000, 0x3ff0_0000_0000_0000),
    ("rem", 0x3ff0_0000_0000_0000, 0x3fb9_9999_9999_999a, 0xbc90_0000_0000_0000),
    ("rem", 0x7fef_ffff_ffff_ffff, 0x4008_0000_0000_0000, 0xbff0_0000_0000_0000),
    ("rem", 0x0010_0000_0000_0000, 0x0000_0000_0000_0001, 0x0000_0000_0000_0000),
    ("rem", 0x8000_0000_0000_0000, 0x3ff0_0000_0000_0000, 0x8000_0000_0000_0000),
    ("rem", 0x3ff0_0000_0000_0000, 0x7ff0_0000_0000_0000, 0x3ff0_0000_0000_0000),
    ("rem", 0x3ff0_0000_0000_0000, 0x0000_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("rem", 0x7ff0_0000_0000_0000, 0x3ff0_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("sqrt", 0x8000_0000_0000_0000, 0x8000_0000_0000_0000, 0x8000_0000_0000_0000),
    ("sqrt", 0x4000_0000_0000_0000, 0x4000_0000_0000_0000, 0x3ff6_a09e_667f_3bcd),
    ("sqrt", 0x4008_0000_0000_0000, 0x4008_0000_0000_0000, 0x3ffb_b67a_e858_4caa),
    ("sqrt", 0x3fb9_9999_9999_999a, 0x3fb9_9999_9999_999a, 0x3fd4_3d13_6248_490f),
    ("sqrt", 0x0000_0000_0000_0001, 0x0000_0000_0000_0001, 0x1e60_0000_0000_0000),
    ("sqrt", 0x000f_ffff_ffff_ffff, 0x000f_ffff_ffff_ffff, 0x1fff_ffff_ffff_ffff),
    ("sqrt", 0x7fef_ffff_ffff_ffff, 0x7fef_ffff_ffff_ffff, 0x5fef_ffff_ffff_ffff),
    ("sqrt", 0xbff0_0000_0000_0000, 0xbff0_0000_0000_0000, 0x7ff8_0000_0000_0000),
    ("sqrt", 0x7ff0_0000_0000_0000, 0x7ff0_0000_0000_0000, 0x7ff0_0000_0000_0000),
];

/// `(conversion, source bits, result bits)` between binary32 and binary64.
const FLOAT_CONVERSIONS: [(&str, u64, u64); 21] = [
    ("to_f64", 0x8000_0000, 0x8000_0000_0000_0000),
    ("to_f64", 0x0000_0001, 0x36a0_0000_0000_0000),
    ("to_f64", 0x807f_ffff, 0xb80f_ffff_c000_0000),
    ("to_f64", 0x3dcc_cccd, 0x3fb9_9999_a000_0000),
    ("to_f64", 0x7f7f_ffff, 0x47ef_ffff_e000_0000),
    ("to_f64", 0xff80_0000, 0xfff0_0000_0000_0000),
    ("to_f64", 0x7f80_0001, 0x7ff8_0000_0000_0000),
    ("to_f32", 0x8000_0000_0000_0000, 0x8000_0000),
    ("to_f32", 0x0000_0000_0000_0001, 0x0000_0000),
    ("to_f32", 0x3fb9_9999_9999_999a, 0x3dcc_cccd),
    ("to_f32", 0x3ff0_0000_1000_0000, 0x3f80_0000),
    ("to_f32", 0x3ff0_0000_3000_0000, 0x3f80_0002),
    ("to_f32", 0x3ff0_0000_1000_0001, 0x3f80_0001),
    ("to_f32", 0x36a0_0000_0000_0000, 0x0000_0001),
    ("to_f32", 0x3690_0000_0000_0000, 0x0000_0000),
    ("to_f32", 0x3690_0000_0000_0001, 0x0000_0001),
    ("to_f32", 0x380f_ffff_ffff_ffff, 0x0080_0000),
    ("to_f32", 0x47ef_ffff_efff_ffff, 0x7f7f_ffff),
    ("to_f32", 0x47ef_ffff_f000_0000, 0x7f80_0000),
    ("to_f32", 0xfff0_0000_0000_0000, 0xff80_0000),
    ("to_f32", 0x7ff0_0000_0000_0001, 0x7fc0_0000),
];

/// `(a, b, [ieee_eq, ieee_lt, ieee_le, ==, <])` on binary32 bit patterns.
///
/// `==` and `<` follow the total order `-Inf < -0.0 < +0.0 < +Inf < NaN`.
const F32_COMPARISONS: [(u32, u32, [bool; 5]); 8] = [
    (0x8000_0000, 0x0000_0000, [true, false, true, false, true]),
    (0x0000_0000, 0x8000_0000, [true, false, true, false, false]),
    (0x7fc0_0000, 0x7fc0_0000, [false, false, false, true, false]),
    (0x7f80_0001, 0xffc0_0001, [false, false, false, true, false]),
    (0x7f80_0000, 0x7fc0_0000, [false, false, false, false, true]),
    (0xff80_0000, 0x8000_0001, [false, true, true, false, true]),
    (0x8000_0001, 0x0000_0001, [false, true, true, false, true]),
    (0x007f_ffff, 0x0080_0000, [false, true, true, false, true]),
];

const FLOAT_OPS: [(&str, &str); 6] = [
    ("add", "x + y"),
    ("sub", "x - y"),
    ("mul", "x * y"),
    ("div", "x / y"),
    ("rem", "x % y"),
    ("sqrt", "FN::sqrt(x)"),
];

/// `.kayo` source with one test per entry of the float tables, in table order.
fn float_source() -> String {
    let mut src = String::new();
    for (f, u) in [("F32", "U32"), ("F64", "U64")] {
        for (op, body) in FLOAT_OPS {
            let _ = writeln!(
                src,
                "fn {op}_{f}(a: {u}, b: {u}) -> {u} {{ let x = {f}::from_bits(a); let y = {f}::from_bits(b); {f}::to_bits({}) }}",
                body.replace("FN", f)
            );
        }
    }
    src.push_str(
        "fn to_f64(a: U32) -> U64 { F64::to_bits(F32::to_f64(F32::from_bits(a))) }
fn to_f32(a: U64) -> U32 { F32::to_bits(F64::to_f32(F64::from_bits(a))) }
fn compare(a: U32, b: U32) -> List<Bool> {
    let x = F32::from_bits(a);
    let y = F32::from_bits(b);
    [F32::ieee_eq(x, y), F32::ieee_lt(x, y), F32::ieee_le(x, y), x == y, x < y]
}
",
    );
    for (i, (op, a, b, _)) in F32_VECTORS.iter().enumerate() {
        let _ = writeln!(src, "test f32_{i}_{op} {{ {op}_F32({a}, {b}) }}");
    }
    for (i, (op, a, b, _)) in F64_VECTORS.iter().enumerate() {
        let _ = writeln!(src, "test f64_{i}_{op} {{ {op}_F64({a}, {b}) }}");
    }
    for (i, (op, a, _)) in FLOAT_CONVERSIONS.iter().enumerate() {
        let _ = writeln!(src, "test convert_{i}_{op} {{ {op}({a}) }}");
    }
    for (i, (a, b, _)) in F32_COMPARISONS.iter().enumerate() {
        let _ = writeln!(src, "test compare_{i} {{ compare({a}, {b}) }}");
    }
    src
}

fn float_expected() -> Vec<(String, String)> {
    let int = |r: u64| format!("int({r})");
    let mut out = Vec::new();
    for (i, (op, _, _, r)) in F32_VECTORS.iter().enumerate() {
        out.push((format!("f32_{i}_{op}"), int(u64::from(*r))));
    }
    for (i, (op, _, _, r)) in F64_VECTORS.iter().enumerate() {
        out.push((format!("f64_{i}_{op}"), int(*r)));
    }
    for (i, (op, _, r)) in FLOAT_CONVERSIONS.iter().enumerate() {
        out.push((format!("convert_{i}_{op}"), int(*r)));
    }
    for (i, (_, _, r)) in F32_COMPARISONS.iter().enumerate() {
        let r: Vec<String> = r.iter().map(|b| format!("bool({b})")).collect();
        out.push((format!("compare_{i}"), format!("list([{}])", r.join(", "))));
    }
    out
}

/// Enum variants and struct fields whose declaration order differs from their name order.
///
/// Keys are inserted out of order, and each `Map` entry holds the declaration rank of its key.
const KEY_ORDER_SOURCE: &str = "enum Key { Zeta, Mid(U8, Bool), Alpha { y: U8, x: U8 }, Beta }
struct Point { y: U8, x: U8 }
fn ranks<K>(m: Map<K, U8>) -> List<U8> { List::map(Map::entries(m), |e| e.1) }
fn put<K>(m: Map<K, U8>, k: K, v: U8) -> Map<K, U8> { Map::insert(m, k, v) }
fn keys(ks: List<Key>) -> Set<Key> { List::fold(ks, Set::empty(), |s, k| Set::insert(s, k)) }
fn alpha(y: U8, x: U8) -> Key { Key::Alpha { y: y, x: x } }
fn point(y: U8, x: U8) -> Point { new Point { y: y, x: x } }

test enum_map_keys {
    let m = put(put(put(Map::empty(), Key::Beta, 6), alpha(1, 9), 4), Key::Mid(2, false), 3);
    let m = put(put(put(m, Key::Zeta, 0), alpha(2, 0), 5), Key::Mid(1, true), 2);
    ranks(put(m, Key::Mid(1, false), 1))
}
test struct_map_keys {
    let m = put(put(Map::empty(), point(2, 0), 2), point(1, 9), 1);
    ranks(put(put(m, point(0, 5), 0), point(2, 1), 3))
}
test nested_map_keys {
    let m = put(put(Map::empty(), (Key::Beta, point(0, 0)), 3), (Key::Zeta, point(1, 0)), 1);
    ranks(put(put(m, (alpha(0, 0), point(0, 0)), 2), (Key::Zeta, point(0, 1)), 0))
}
test list_map_keys {
    let m = put(put(Map::empty(), [Key::Beta], 3), [Key::Zeta, Key::Beta], 2);
    ranks(put(put(m, [Key::Zeta, Key::Mid(0, false)], 1), [Key::Zeta], 0))
}
test set_map_keys {
    let m = put(put(Map::empty(), keys([Key::Beta]), 2), keys([Key::Beta, Key::Zeta]), 1);
    ranks(put(m, keys([Key::Mid(0, true), Key::Zeta]), 0))
}
test enum_set { keys([Key::Beta, alpha(1, 0), Key::Zeta, alpha(0, 7), Key::Mid(3, true)]) }
test struct_set {
    let s: Set<Point> = Set::empty();
    Set::insert(Set::insert(Set::insert(s, point(1, 0)), point(0, 9)), point(1, 0))
}
";

fn key_order_expected() -> Vec<(String, String)> {
    let ranks = |n: u8| {
        let r: Vec<String> = (0..n).map(|i| format!("int({i})")).collect();
        format!("list([{}])", r.join(", "))
    };
    [
        ("enum_map_keys", ranks(7)),
        ("struct_map_keys", ranks(4)),
        ("nested_map_keys", ranks(4)),
        ("list_map_keys", ranks(4)),
        ("set_map_keys", ranks(3)),
        ("enum_set", "set({ctor(Key::Zeta), ctor(Key::Mid(int(3), bool(true))), ctor_struct(Key::Alpha{x: int(7), y: int(0)}), ctor_struct(Key::Alpha{x: int(0), y: int(1)}), ctor(Key::Beta)})"
                .to_owned()),
        ("struct_set", "set({struct(Point{x: int(9), y: int(0)}), struct(Point{x: int(0), y: int(1)})})".to_owned()),
    ]
    .map(|(name, value)| (name.to_owned(), value))
    .to_vec()
}

/// Recomputes `width op a b result` lines at 4400 bits and rounds once to the target format.
///
/// Exit status 3 means that `mpmath` is not installed.
const MPMATH_SCRIPT: &str = r#"
import sys
try:
    import mpmath
except ImportError:
    sys.exit(3)
from mpmath import mp, mpf

mp.prec = 4400
FORMATS = {32: (24, 127), 64: (53, 1023)}


def decode(bits, width):
    prec, emax = FORMATS[width]
    frac = bits & ((1 << (prec - 1)) - 1)
    exp = (bits & ((1 << (width - 1)) - 1)) >> (prec - 1)
    if exp:
        frac |= 1 << (prec - 1)
    value = mp.ldexp(mpf(frac), max(exp, 1) - emax - (prec - 1))
    return -value if bits >> (width - 1) else value


def encode(value, width):
    prec, emax = FORMATS[width]
    sign = (1 << (width - 1)) if value < 0 else 0
    value = abs(value)
    exp = max(mp.frexp(value)[1] - 1, 1 - emax)
    frac = int(mp.nint(mp.ldexp(value, prec - 1 - exp)))
    if frac >> prec:
        frac >>= 1
        exp += 1
    if exp > emax:
        return sign | ((2 * emax + 1) << (prec - 1))
    if not frac >> (prec - 1):
        return sign | frac
    return sign | ((exp + emax) << (prec - 1)) | (frac - (1 << (prec - 1)))


OPS = {
    "add": lambda x, y: x + y,
    "sub": lambda x, y: x - y,
    "mul": lambda x, y: x * y,
    "div": lambda x, y: x / y,
    "rem": lambda x, y: x - y * mp.nint(x / y),
    "sqrt": lambda x, y: mp.sqrt(x),
}
count = 0
for line in sys.stdin:
    width, op, a, b, got = line.split()
    width, a, b, got = int(width), int(a), int(b), int(got)
    exact = OPS[op](decode(a, width), decode(b, width))
    if exact == 0:
        agrees = got & ((1 << (width - 1)) - 1) == 0
    else:
        agrees = encode(exact, width) == got
    if not agrees:
        sys.exit(f"F{width} {op} {a:#x} {b:#x}: got {got:#x}, exact {mp.nstr(exact, 20)}")
    count += 1
print(count)
"#;

/// Lines for [`MPMATH_SCRIPT`]: every operation on every pair of finite operands in the float
/// tables, with the result of the shared runtime.
fn mpmath_input() -> String {
    let mut a32: Vec<u32> = F32_VECTORS.iter().flat_map(|v| [v.1, v.2]).collect();
    let mut a64: Vec<u64> = F64_VECTORS.iter().flat_map(|v| [v.1, v.2]).collect();
    a32.sort_unstable();
    a32.dedup();
    a64.sort_unstable();
    a64.dedup();
    let mut out = String::new();
    for (op, _) in FLOAT_OPS {
        for &a in &a32 {
            for &b in &a32 {
                let (x, y) = (KayoF32::from_bits(a), KayoF32::from_bits(b));
                let finite = |v: KayoF32| !v.is_nan() && !v.is_infinite();
                let zero_divisor = matches!(op, "div" | "rem") && y.abs() == KayoF32::ZERO;
                let negative_root = op == "sqrt" && x.ieee_lt(KayoF32::ZERO);
                if !finite(x) || !finite(y) || zero_divisor || negative_root {
                    continue;
                }
                let r = match op {
                    "add" => x.ieee_add(y),
                    "sub" => x.ieee_sub(y),
                    "mul" => x.ieee_mul(y),
                    "div" => x.ieee_div(y),
                    "rem" => x.ieee_rem(y),
                    _ => x.sqrt(),
                };
                let _ = writeln!(out, "32 {op} {a} {b} {}", r.to_bits());
            }
        }
        for &a in &a64 {
            for &b in &a64 {
                let (x, y) = (KayoF64::from_bits(a), KayoF64::from_bits(b));
                let finite = |v: KayoF64| !v.is_nan() && !v.is_infinite();
                let zero_divisor = matches!(op, "div" | "rem") && y.abs() == KayoF64::ZERO;
                let negative_root = op == "sqrt" && x.ieee_lt(KayoF64::ZERO);
                if !finite(x) || !finite(y) || zero_divisor || negative_root {
                    continue;
                }
                let r = match op {
                    "add" => x.ieee_add(y),
                    "sub" => x.ieee_sub(y),
                    "mul" => x.ieee_mul(y),
                    "div" => x.ieee_div(y),
                    "rem" => x.ieee_rem(y),
                    _ => x.sqrt(),
                };
                let _ = writeln!(out, "64 {op} {a} {b} {}", r.to_bits());
            }
        }
    }
    out
}

fn mpmath_check() -> MpmathStatus {
    run_mpmath(&mpmath_input())
}

/// Runs [`MPMATH_SCRIPT`] in an empty directory, so no local file shadows `mpmath`.
fn run_mpmath(input: &str) -> MpmathStatus {
    let dir = match tempfile::tempdir() {
        Ok(dir) => dir,
        Err(e) => return MpmathStatus::Failed(e.to_string()),
    };
    let out = match ProcessSpec::new("python3")
        .args(["-c", MPMATH_SCRIPT])
        .current_dir(dir.path())
        .stdin_bytes(input.as_bytes().to_vec())
        .timeout(Duration::from_secs(120))
        .run()
    {
        Ok(out) => out,
        Err(e) if e.is_not_found() => return MpmathStatus::Unavailable(e.to_string()),
        Err(e) => return MpmathStatus::Failed(e.to_string()),
    };
    if out.status.code() == Some(3) {
        return MpmathStatus::Unavailable("python3 has no `mpmath` module".to_owned());
    }
    let lines = input.lines().count();
    if out.success() && out.stdout_lossy().trim() == lines.to_string() {
        MpmathStatus::Available(lines)
    } else {
        MpmathStatus::Failed(format!("{}: {}", out.status, out.stderr_lossy().trim()))
    }
}

fn tally(
    cases: &[Case],
    reference: &[KayoRun<String>],
    legs: Vec<(Leg, Result<Vec<Cell>, String>)>,
    interner: &CodeInterner,
) -> PrimsSelftestReport {
    let mut report = PrimsSelftestReport {
        cases: cases.len(),
        reference_tags: [0; 4],
        reference_fails: BTreeMap::new(),
        legs: Vec::new(),
        divergence_count: 0,
        divergences: Vec::new(),
        values: Vec::new(),
        mpmath_status: MpmathStatus::Unavailable("not run".to_owned()),
    };
    for r in reference {
        if let KayoRun::Done(o) = r {
            if let Some(slot) = report.reference_tags.get_mut(usize::from(o.tag())) {
                *slot += 1;
            }
            if let KayoOut::Fail(c) = o {
                let name = interner.fail_name(*c).unwrap_or("?").to_owned();
                *report.reference_fails.entry(name).or_default() += 1;
            }
        }
    }
    for (leg, cells) in legs {
        let mut lr = LegReport {
            leg,
            compared: 0,
            agreed: 0,
            not_covered: 0,
            exhausted: 0,
            error: None,
        };
        match cells {
            Err(e) => lr.error = Some(e),
            Ok(cells) if cells.len() != cases.len() => {
                lr.error = Some(format!("{} answers for {} cases", cells.len(), cases.len()));
            }
            Ok(cells) => {
                for ((case, expected), cell) in cases.iter().zip(reference).zip(cells) {
                    match cell {
                        None => lr.not_covered += 1,
                        Some(Err(e)) => {
                            if lr.error.is_none() {
                                lr.error = Some(format!(
                                    "{} {:?} {} {}: {e}",
                                    case.op.name(),
                                    case.w,
                                    case.a,
                                    case.b
                                ));
                            }
                        }
                        Some(Ok(actual)) => match expected.semantic_eq(&actual) {
                            None => lr.exhausted += 1,
                            Some(eq) => {
                                lr.compared += 1;
                                if eq {
                                    lr.agreed += 1;
                                } else {
                                    report.divergence_count += 1;
                                    if report.divergences.len() < MAX_REPORTED_DIVERGENCES {
                                        report.divergences.push(Divergence {
                                            op: case.op,
                                            width: case.w,
                                            a: case.a.to_owned(),
                                            b: case.b.to_owned(),
                                            leg,
                                            expected: expected.clone(),
                                            actual,
                                        });
                                    }
                                }
                            }
                        },
                    }
                }
            }
        }
        report.legs.push(lr);
    }
    report
}

fn u256_max_int() -> KayoInt {
    KayoInt::from_words(KayoU256::MAX.0)
}

fn bounds(w: IntWidth) -> Option<(i128, i128)> {
    match w {
        IntWidth::U8 => Some((0, 255)),
        IntWidth::U16 => Some((0, 65_535)),
        IntWidth::U32 => Some((0, 4_294_967_295)),
        IntWidth::U64 => Some((0, i128::from(u64::MAX))),
        IntWidth::I64 => Some((i128::from(i64::MIN), i128::from(i64::MAX))),
        IntWidth::U256 | IntWidth::Int => None,
    }
}

/// The runtime value of decimal `s` at width `w`, if representable.
fn value_at(w: IntWidth, s: &str) -> Option<Val> {
    let z = KayoInt::from_signed_decimal(s)?;
    match w {
        IntWidth::Int => Some(Val::Z(z)),
        IntWidth::U256 => {
            (!z.negative() && z <= u256_max_int()).then(|| Val::U256(KayoU256(z.words())))
        }
        _ => {
            let n = i128::try_from(z).ok()?;
            let (lo, hi) = bounds(w)?;
            (lo..=hi).contains(&n).then_some(Val::Int(w, n))
        }
    }
}

fn matrix() -> Vec<Case> {
    let mut cases = Vec::new();
    for op in PrimOp::ALL {
        for w in WIDTHS {
            if !op.admits(w) {
                continue;
            }
            let boundary = BOUNDARY
                .into_iter()
                .flat_map(|a| BOUNDARY.into_iter().map(move |b| (a, b)));
            for (a, b) in boundary.chain(INTERIOR_PAIRS) {
                if let (Some(va), Some(vb)) = (value_at(w, a), value_at(w, b)) {
                    cases.push(Case { op, w, a, b, va, vb });
                }
            }
        }
    }
    cases
}

const fn builtin_of(op: PrimOp, w: IntWidth) -> Option<BuiltinOp> {
    Some(match op {
        PrimOp::WrappingAdd => BuiltinOp::IntWrappingAdd(w),
        PrimOp::WrappingSub => BuiltinOp::IntWrappingSub(w),
        PrimOp::WrappingMul => BuiltinOp::IntWrappingMul(w),
        PrimOp::TruncDiv => BuiltinOp::IntTruncDiv(w),
        PrimOp::TruncRem => BuiltinOp::IntTruncRem(w),
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Div
        | PrimOp::Rem
        | PrimOp::Shl
        | PrimOp::Shr => return None,
    })
}

fn reference_out(c: &Case) -> Option<KayoOut<Val>> {
    match (c.op.binop(), builtin_of(c.op, c.w)) {
        (Some(bop), _) => prims::eval_binop(bop, &c.va, &c.vb),
        (None, Some(b)) => prims::eval_builtin(b, &[c.va.clone(), c.vb.clone()]),
        (None, None) => None,
    }
}

fn decimal(v: &Val) -> String {
    match v {
        Val::Int(_, n) => n.to_string(),
        Val::U256(u) => u.to_dec_string(),
        Val::Z(n) => n.to_string(),
        other => format!("{other:?}"),
    }
}

fn observe(outcome: &EvalOutcome, interner: &mut CodeInterner) -> KayoRun<String> {
    match outcome.to_kayo_run(interner) {
        KayoRun::Done(o) => KayoRun::Done(o.map(|v| decimal(&v))),
        KayoRun::Exhausted(r) => KayoRun::Exhausted(r),
        KayoRun::SoundnessFault(reason) => KayoRun::SoundnessFault(reason),
    }
}

fn refusal(code: &str, interner: &mut CodeInterner) -> KayoRun<String> {
    observe(&EvalOutcome::Refused(code.to_owned()), interner)
}

fn flow_outcome(flow: EvalFlow) -> EvalOutcome {
    match flow {
        EvalFlow::Ok(v) => EvalOutcome::Finished(v),
        EvalFlow::Refused(r) => EvalOutcome::Refused(r),
        EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
        EvalFlow::SoundnessFault(reason) => EvalOutcome::SoundnessFault { reason },
        EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
        EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
    }
}

const fn type_name(w: IntWidth) -> &'static str {
    match w {
        IntWidth::U8 => "U8",
        IntWidth::U16 => "U16",
        IntWidth::U32 => "U32",
        IntWidth::U64 => "U64",
        IntWidth::I64 => "I64",
        IntWidth::U256 => "U256",
        IntWidth::Int => "Int",
    }
}

fn fn_name(op: PrimOp, w: IntWidth) -> String {
    format!("p_{}_{}", op.name(), type_name(w).to_ascii_lowercase())
}

/// `.kayo` source with one function and one literal-call template test per admitted pair.
fn program_source() -> String {
    let mut src = String::new();
    for op in PrimOp::ALL {
        for w in WIDTHS {
            if !op.admits(w) {
                continue;
            }
            let (f, t) = (fn_name(op, w), type_name(w));
            let body = op.symbol().map_or_else(
                || format!("{t}::{}(a, b)", op.name()),
                |s| format!("a {s} b"),
            );
            let _ = writeln!(src, "fn {f}(a: {t}, b: {t}) -> {t} {{ {body} }}");
            let _ = writeln!(src, "test t_{f} {{ {f}(1, 2) }}");
        }
    }
    src
}

fn elaborate_program() -> Result<CoreProgram, String> {
    super::elaborate_spec(&program_source()).map_err(|e| format!("selftest program: {e:?}"))
}

fn const_eval_leg(core: &CoreProgram, cases: &[Case], interner: &mut CodeInterner) -> Vec<Cell> {
    cases
        .iter()
        .map(|c| {
            let flow = match (c.op.binop(), builtin_of(c.op, c.w)) {
                (Some(bop), _) => super::stdlib_pure::apply_binop(bop, c.va.clone(), c.vb.clone()),
                (None, Some(b)) => {
                    super::stdlib_pure::eval_builtin_qual(b, &[c.va.clone(), c.vb.clone()], core)
                }
                (None, None) => return None,
            };
            Some(Ok(observe(&flow_outcome(flow), interner)))
        })
        .collect()
}

fn core_eval_leg(core: &CoreProgram, cases: &[Case], interner: &mut CodeInterner) -> Vec<Cell> {
    let hooks = BTreeMap::new();
    cases
        .iter()
        .map(|c| {
            let (out, _, _) = eval_fn_with_coverage(
                core,
                &fn_name(c.op, c.w),
                vec![c.va.clone(), c.vb.clone()],
                &hooks,
            );
            Some(Ok(observe(&out, interner)))
        })
        .collect()
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn enum_named<'a>(core: &'a CoreProgram, name: &str) -> Result<&'a str, String> {
    core.enums
        .iter()
        .map(|e| e.name.as_str())
        .find(|n| *n == name || n.ends_with(&format!("::{name}")))
        .ok_or_else(|| format!("self-hosted spec has no enum `{name}`"))
}

fn fn_named<'a>(core: &'a CoreProgram, name: &str) -> Result<&'a str, String> {
    core.fns
        .iter()
        .map(|f| f.name.as_str())
        .find(|n| *n == name || n.ends_with(&format!("::{name}")))
        .ok_or_else(|| format!("self-hosted spec has no fn `{name}`"))
}

/// `KVal` encoding of a matrix operand for `eval.kayo`.
fn kval(kv: &str, kw: &str, w: IntWidth, v: &Val) -> Val {
    match v {
        Val::U256(_) => Val::ctor(kv, "U256Val", vec![v.clone()]),
        Val::Int(_, n) => Val::ctor(
            kv,
            "Int",
            vec![
                Val::ctor(kw, type_name(w).to_owned(), vec![]),
                Val::Z(KayoInt::from(*n)),
            ],
        ),
        _ => Val::ctor(
            kv,
            "Int",
            vec![
                Val::ctor(kw, "Int", vec![]),
                v.clone(),
            ],
        ),
    }
}

/// Decodes an `eval.kayo` `EvalFlow` value.
fn self_hosted_flow(v: &Val, interner: &mut CodeInterner) -> Result<KayoRun<String>, String> {
    match v {
        Val::Ctor(cv) => {
            let CtorVal { variant, args, .. } = &**cv;
            match (variant.as_str(), args.as_slice()) {
                ("Ok", [Val::Ctor(cv)]) => {
                let CtorVal { variant: kind, args: payload, .. } = &**cv;
                match (kind.as_str(), payload.as_slice()) {
                        ("Int", [_, n]) | ("U256Val", [n]) => Ok(KayoRun::Done(KayoOut::Ok(decimal(n)))),
                        _ => Err(format!("unexpected KVal {v:?}")),
                    }
            }
                ("Refused", [Val::Str(r)]) => Ok(refusal(r, interner)),
                _ => Err(format!("unexpected EvalFlow {v:?}")),
            }
        }
        _ => Err(format!("unexpected EvalFlow {v:?}")),
    }
}

fn self_hosted_leg(cases: &[Case], interner: &mut CodeInterner) -> Result<Vec<Cell>, String> {
    let toml = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let proj = super::project::load_project(&toml)
        .map_err(|e| format!("load {}: {e:?}", toml.display()))?;
    let core = &proj.core;
    let (kv, kw) = (enum_named(core, "KVal")?, enum_named(core, "KWidth")?);
    let (arith, qual) = (
        fn_named(core, "eval_bin_arith")?,
        fn_named(core, "eval_width_qual")?,
    );
    let hooks = BTreeMap::new();
    Ok(cases
        .iter()
        .map(|c| {
            let (a, b) = (kval(kv, kw, c.w, &c.va), kval(kv, kw, c.w, &c.vb));
            let (entry, args) = match c.op.symbol() {
                Some(sym) => (arith, vec![Val::str(sym), a, b]),
                None => (
                    qual,
                    vec![
                        Val::str(type_name(c.w).to_owned()),
                        Val::str(c.op.name().to_owned()),
                        Val::List(vec![a, b].into()),
                    ],
                ),
            };
            let (out, _, _) = eval_fn_with_coverage(core, entry, args, &hooks);
            Some(match out {
                EvalOutcome::Finished(Val::Some(flow)) => self_hosted_flow(&flow, interner),
                EvalOutcome::Finished(Val::None) => Err("eval_width_qual: unsupported".to_owned()),
                EvalOutcome::Finished(flow) => self_hosted_flow(&flow, interner),
                other => Ok(observe(&other, interner)),
            })
        })
        .collect())
}

/// The literal argument expression for `v`, typed like the template literal `like`.
fn literal_like(like: &Expr, v: &Val) -> Option<Expr> {
    let ty = match like {
        Expr::Int(_, ty) | Expr::BigInt(_, ty) => ty.clone(),
        _ => return None,
    };
    let small = match v {
        Val::Int(_, n) => Some(*n),
        Val::U256(u) => u.to_i128(),
        Val::Z(z) => i128::try_from(z.clone()).ok(),
        _ => None,
    };
    Some(small.map_or_else(
        || Expr::BigInt(decimal(v), ty.clone()),
        |n| Expr::Int(n, ty.clone()),
    ))
}

fn native_request(template: &TestDecl, c: &Case) -> Option<TestDecl> {
    let mut t = template.clone();
    let Expr::Call { args, .. } = &mut t.body else {
        return None;
    };
    let [x, y] = args.as_mut_slice() else {
        return None;
    };
    *x = literal_like(x, &c.va)?;
    *y = literal_like(y, &c.vb)?;
    Some(t)
}

fn native_cell(
    out: CanonicalOutcome,
    interner: &mut CodeInterner,
) -> Result<KayoRun<String>, String> {
    match out {
        CanonicalOutcome::Finished { value } => Ok(KayoRun::Done(KayoOut::Ok(
            value
                .strip_prefix("int(")
                .and_then(|v| v.strip_suffix(')'))
                .map_or(value.clone(), str::to_owned),
        ))),
        CanonicalOutcome::Refused { code, .. } => Ok(refusal(&code, interner)),
        CanonicalOutcome::Incomplete { reason } => {
            Ok(KayoRun::Exhausted(ExhaustReason::classify(&reason)))
        }
        CanonicalOutcome::SoundnessFault { reason } => Ok(KayoRun::SoundnessFault(reason)),
        other => Err(format!("{other:?}")),
    }
}

fn native_leg(
    core: &CoreProgram,
    cases: &[Case],
    interner: &mut CodeInterner,
) -> Result<Vec<Cell>, String> {
    let templates: BTreeMap<&str, &TestDecl> =
        core.tests.iter().map(|t| (t.name.as_str(), t)).collect();
    let tests = cases
        .iter()
        .map(|c| {
            let name = format!("t_{}", fn_name(c.op, c.w));
            let template = templates
                .get(name.as_str())
                .ok_or_else(|| format!("missing template test `{name}`"))?;
            native_request(template, c)
                .ok_or_else(|| format!("template `{name}` is not a literal call"))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let refs: Vec<&TestDecl> = tests.iter().collect();
    let outs = super::native_runner::evaluate(core, &refs, &vec![NormativeLimits::DEFAULT; refs.len()])
        .ok_or("native runner rejected the literal calls")?;
    if outs.len() != cases.len() {
        return Err(format!("native runner returned {} outcomes", outs.len()));
    }
    Ok(outs
        .into_iter()
        .map(|o| Some(native_cell(o, interner)))
        .collect())
}

/// Two's-complement unsigned decimal of a matrix value at its operand bit width.
fn unsigned_bits(v: &Val) -> Option<String> {
    match v {
        Val::Int(IntWidth::I64, n) => Some(i64::try_from(*n).ok()?.cast_unsigned().to_string()),
        Val::Int(_, n) => Some(n.to_string()),
        Val::U256(u) => Some(u.to_dec_string()),
        _ => None,
    }
}

fn run_z3(script: &str) -> Result<String, String> {
    let z3 = kayo_process::tools::resolved_z3()
        .ok_or_else(|| "z3 binary not found on PATH or KAYO_Z3_BIN".to_owned())?;
    let out = ProcessSpec::new(&z3.path)
        .args(["-in", "-smt2"])
        .stdin_bytes(script.as_bytes().to_vec())
        .timeout(Duration::from_secs(600))
        .run()
        .map_err(|e| format!("z3: {e}"))?;
    if !out.success() {
        return Err(format!("z3 exited {}: {}", out.status, out.stderr_lossy()));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("z3 output: {e}"))
}

/// Splits `text` into top-level s-expressions.
fn sexprs(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut depth = 0usize;
    for ch in text.chars() {
        match ch {
            '(' => {
                depth += 1;
                cur.push(ch);
            }
            ')' => {
                depth = depth.saturating_sub(1);
                cur.push(ch);
                if depth == 0 {
                    out.push(std::mem::take(&mut cur));
                }
            }
            c if c.is_whitespace() => {
                if depth == 0 {
                    if !cur.is_empty() {
                        out.push(std::mem::take(&mut cur));
                    }
                } else if !cur.ends_with(' ') {
                    cur.push(' ');
                }
            }
            c => cur.push(c),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// Decodes a reduced `tag ++ payload` numeral at width `w`.
fn decode_bv(term: &str, w: IntWidth) -> Result<KayoRun<String>, String> {
    let bad = || format!("unreduced QF_BV outcome `{term}`");
    let hex = term.strip_prefix("#x").ok_or_else(bad)?;
    let total = smt::outcome_bits(w).ok_or_else(bad)?;
    if u32::try_from(hex.len()).ok() != Some(total / 4) {
        return Err(bad());
    }
    let (tag, payload) = hex.split_at(2);
    let tag = u8::from_str_radix(tag, 16).map_err(|_| bad())?;
    let n = smt::bv_bits(w).ok_or_else(bad)?;
    let payload_bits = smt::payload_bits(w).ok_or_else(bad)?;
    let digits = usize::try_from((payload_bits - n) / 4).map_err(|_| bad())?;
    let value_hex = payload.get(digits..).ok_or_else(bad)?;
    let code = || {
        u16::from_str_radix(
            payload
                .get(payload.len().saturating_sub(4)..)
                .unwrap_or("0"),
            16,
        )
        .map_err(|_| bad())
    };
    let out = match tag {
        0 => KayoOut::Ok(match w {
            IntWidth::U256 => KayoU256::from_str_radix(value_hex, 16)
                .ok_or_else(bad)?
                .to_dec_string(),
            IntWidth::I64 => u64::from_str_radix(value_hex, 16)
                .map_err(|_| bad())?
                .cast_signed()
                .to_string(),
            _ => u128::from_str_radix(value_hex, 16)
                .map_err(|_| bad())?
                .to_string(),
        }),
        1 => KayoOut::Fail(code()?),
        2 => KayoOut::Stuck,
        3 => KayoOut::Undef(code()?),
        _ => return Err(bad()),
    };
    Ok(KayoRun::Done(out))
}

fn z3_bv_leg(cases: &[Case]) -> Result<Vec<Cell>, String> {
    let mut script = String::new();
    let mut asked = Vec::new();
    for (i, c) in cases.iter().enumerate() {
        let (Some(n), Some(a), Some(b)) = (
            smt::bv_bits(c.w),
            unsigned_bits(&c.va),
            unsigned_bits(&c.vb),
        ) else {
            continue;
        };
        let Some(term) = smt::bv_outcome_term(c.op, c.w, &smt::bv_lit(&a, n), &smt::bv_lit(&b, n))
        else {
            continue;
        };
        let _ = writeln!(script, "(simplify {term})");
        asked.push(i);
    }
    let answers = sexprs(&run_z3(&script)?);
    if answers.len() != asked.len() {
        return Err(format!(
            "z3 answered {} of {} QF_BV terms",
            answers.len(),
            asked.len()
        ));
    }
    let mut cells: Vec<Cell> = (0..cases.len()).map(|_| None).collect();
    for (i, ans) in asked.into_iter().zip(answers) {
        if let (Some(cell), Some(c)) = (cells.get_mut(i), cases.get(i)) {
            *cell = Some(decode_bv(&ans, c.w));
        }
    }
    Ok(cells)
}

fn parse_smt_int(term: &str) -> Option<String> {
    term.strip_prefix("(- ")
        .and_then(|t| t.strip_suffix(')'))
        .map_or_else(
            || term.parse::<KayoInt>().ok().map(|_| term.to_owned()),
            |t| t.parse::<KayoInt>().ok().map(|_| format!("-{t}")),
        )
}

/// Widths whose prover encoding is checked with symbolic laws.
const ENCODER_WIDTHS: [IntWidth; 5] = [
    IntWidth::U8,
    IntWidth::U16,
    IntWidth::U32,
    IntWidth::U64,
    IntWidth::I64,
];

/// Pinned boundary cases per `(op, width)` sent through the prover encoding.
const ENCODER_PINS: usize = 2;

/// Symbolic identities over `a`, `b` of one width (`W` = the width) with their truth.
const ENCODER_IDENTITIES: [(&str, bool); 12] = [
    ("(a & b) == (b & a)", true),
    ("(a ^ a) == 0", true),
    ("(a | 0) == a", true),
    ("(a << 0) == a", true),
    ("(a >> 0) == a", true),
    ("(a & b) == (a | b)", false),
    ("(a ^ b) == 0", false),
    ("(a << 1) == a", false),
    ("W::wrapping_add(a, b) == W::wrapping_add(b, a)", true),
    ("W::wrapping_sub(a, a) == 0", true),
    ("W::wrapping_add(a, 1) != 0", false),
    ("W::wrapping_mul(a, 2) == W::wrapping_add(a, a)", true),
];

fn kayo_literal(n: i128) -> Option<String> {
    if n >= 0 {
        Some(n.to_string())
    } else if n > i128::from(i64::MIN) {
        Some(format!("(0 - {})", n.unsigned_abs()))
    } else {
        None
    }
}

fn op_expr(op: PrimOp, w: IntWidth) -> String {
    op.symbol().map_or_else(
        || format!("{}::{}(a, b)", type_name(w), op.name()),
        |s| format!("(a {s} b)"),
    )
}

/// One law sent through the prover's `QF_LIA` + `int2bv` encoding.
struct EncoderLaw {
    width: IntWidth,
    name: String,
    text: String,
    holds: bool,
    decidable: bool,
    symbolic: bool,
}

fn encoder_laws(cases: &[Case]) -> Vec<EncoderLaw> {
    let mut laws = Vec::new();
    for (wi, w) in ENCODER_WIDTHS.into_iter().enumerate() {
        let t = type_name(w);
        for (i, (identity, holds)) in ENCODER_IDENTITIES.iter().enumerate() {
            laws.push(EncoderLaw {
                width: w,
                name: format!("enc_sym_{wi}_{i}"),
                text: format!(
                    "forall a: {t}, b: {t}. {}",
                    identity.replace("W::", &format!("{t}::"))
                ),
                holds: *holds,
                decidable: false,
                symbolic: true,
            });
        }
        let (lo, hi) = bounds(w).unwrap_or((0, 0));
        for op in PrimOp::ALL {
            let pinned: Vec<(&Case, i128)> = cases
                .iter()
                .filter(|c| c.op == op && c.w == w)
                .filter_map(|c| match reference_out(c) {
                    Some(KayoOut::Ok(Val::Int(_, r))) => Some((c, r)),
                    _ => None,
                })
                .collect();
            let step = (pinned.len() / ENCODER_PINS).max(1);
            for (k, (c, r)) in pinned.iter().step_by(step).take(ENCODER_PINS).enumerate() {
                let (Val::Int(_, a), Val::Int(_, b)) = (&c.va, &c.vb) else {
                    continue;
                };
                let wrong = if *r < hi { r + 1 } else { r - 1 };
                if wrong < lo {
                    continue;
                }
                let (Some(la), Some(lb), Some(lr), Some(lw)) = (
                    kayo_literal(*a),
                    kayo_literal(*b),
                    kayo_literal(*r),
                    kayo_literal(wrong),
                ) else {
                    continue;
                };
                let decidable = !matches!(op, PrimOp::Shl | PrimOp::Shr);
                for (suffix, value, holds) in [("t", &lr, true), ("f", &lw, false)] {
                    laws.push(EncoderLaw {
                        width: w,
                        name: format!("enc_pin_{wi}_{}_{k}_{suffix}", op.name()),
                        text: format!(
                            "forall a: {t}, b: {t}. (a == {la} && b == {lb}) ==> {} == {value}",
                            op_expr(op, w)
                        ),
                        holds,
                        decidable,
                        symbolic: false,
                    });
                }
            }
        }
    }
    laws
}

/// Sends symbolic laws through the prover's actual encoding (`prove_core_laws_with_z3`): a true
/// law is never refuted, a false law is never proved, and pinned in-fragment arithmetic is decided.
fn prover_encoding_check(cases: &[Case]) -> Result<usize, String> {
    let laws = encoder_laws(cases);
    let mut src = String::new();
    for l in &laws {
        let _ = writeln!(src, "law {}: {};", l.name, l.text);
    }
    let core = super::elaborate_spec(&src).map_err(|e| format!("encoder laws: {e:?}"))?;
    let report = super::prove::prove_core_laws_with_z3(&core)
        .map_err(|e| format!("prover encoding: {e:?}"))?;
    check_encoder_answers(&laws, &report.laws)?;
    Ok(laws.len())
}

/// Compares the prover's `answers` with the truth of `laws`. At least one symbolic law of every
/// width must be decided, because a prover that decides none of them has not checked that width.
fn check_encoder_answers(laws: &[EncoderLaw], answers: &[LawProofEntry]) -> Result<(), String> {
    let mut undecided = ENCODER_WIDTHS.to_vec();
    for l in laws {
        let Some(entry) = answers.iter().find(|e| e.name == l.name) else {
            return Err(format!("prover encoding skipped law `{}`", l.text));
        };
        let bad = match (&entry.status, l.holds, l.decidable) {
            (LawProofStatus::ToolError, _, _) => Some("did not run"),
            (LawProofStatus::SoundnessFault, _, _) => Some("has a soundness fault"),
            (LawProofStatus::Proved, false, _) => Some("UNSOUND: proves a false law"),
            (LawProofStatus::Refuted, true, _) => Some("refutes a true law"),
            (LawProofStatus::Proved | LawProofStatus::Refuted, _, _)
            | (LawProofStatus::Unknown, _, false) => None,
            (LawProofStatus::Unknown, _, true) => Some("leaves in-fragment arithmetic undecided"),
        };
        if let Some(bad) = bad {
            return Err(format!(
                "prover encoding {bad}: `{}` is {:?} ({})",
                l.text,
                entry.status,
                entry.detail.as_deref().unwrap_or("")
            ));
        }
        if l.symbolic && entry.status != LawProofStatus::Unknown {
            undecided.retain(|w| *w != l.width);
        }
    }
    if !undecided.is_empty() {
        let widths: Vec<&str> = undecided.into_iter().map(type_name).collect();
        return Err(format!(
            "prover encoding decides none of the symbolic laws of {}",
            widths.join(", ")
        ));
    }
    Ok(())
}

fn z3_lia_leg(cases: &[Case]) -> Result<Vec<Cell>, String> {
    prover_encoding_check(cases)?;
    let mut script = String::new();
    let mut asked = Vec::new();
    for (i, c) in cases.iter().enumerate() {
        let Some(lia) = smt::lia_outcome(c.op, c.w, c.a, c.b) else {
            continue;
        };
        let d = &lia.defined;
        let _ = writeln!(script, "(simplify {d})");
        let _ = writeln!(script, "(simplify (ite {d} {} 0))", lia.value);
        let _ = writeln!(script, "(simplify (ite {d} 0 {}))", lia.refusal);
        asked.push(i);
    }
    let answers = sexprs(&run_z3(&script)?);
    if answers.len() != 3 * asked.len() {
        return Err(format!(
            "z3 answered {} of {} QF_LIA terms",
            answers.len(),
            3 * asked.len()
        ));
    }
    let mut cells: Vec<Cell> = (0..cases.len()).map(|_| None).collect();
    for (i, ans) in asked.into_iter().zip(answers.chunks(3)) {
        let [defined, value, code] = ans else {
            continue;
        };
        let out = match defined.as_str() {
            "true" => parse_smt_int(value)
                .map(KayoOut::Ok)
                .ok_or_else(|| format!("unreduced QF_LIA value `{value}`")),
            "false" => code
                .parse::<u16>()
                .map(KayoOut::Fail)
                .map_err(|_| format!("unreduced QF_LIA refusal `{code}`")),
            other => Err(format!("unreduced QF_LIA guard `{other}`")),
        };
        if let Some(cell) = cells.get_mut(i) {
            *cell = Some(out.map(KayoRun::Done));
        }
    }
    Ok(cells)
}

/// `(Lean type, operand parser, value renderer, wrapping-name suffix)` of width `w`.
const fn lean_width(w: IntWidth) -> (&'static str, &'static str, &'static str, &'static str) {
    match w {
        IntWidth::U8 => ("UInt8", "UInt8.ofNat s.toNat!", "toString v.toNat", "U8"),
        IntWidth::U16 => ("UInt16", "UInt16.ofNat s.toNat!", "toString v.toNat", "U16"),
        IntWidth::U32 => ("UInt32", "UInt32.ofNat s.toNat!", "toString v.toNat", "U32"),
        IntWidth::U64 => ("UInt64", "UInt64.ofNat s.toNat!", "toString v.toNat", "U64"),
        IntWidth::I64 => ("Int64", "Int64.ofInt s.toInt!", "toString v.toInt", "I64"),
        IntWidth::U256 => (
            "KayoU256",
            "KayoU256.ofNat s.toNat!",
            "toString v.val",
            "U256",
        ),
        IntWidth::Int => ("Int", "s.toInt!", "toString v", "Int"),
    }
}

/// The Lean term applying `op` to `a b`, as emitted by the Lean backend.
fn lean_op(op: PrimOp, suffix: &str) -> String {
    match op {
        PrimOp::Add => "KayoInt.kAdd a b".into(),
        PrimOp::Sub => "KayoInt.kSub a b".into(),
        PrimOp::Mul => "KayoInt.kMul a b".into(),
        PrimOp::Div => "KayoInt.kDiv a b".into(),
        PrimOp::Rem => "KayoInt.kRem a b".into(),
        PrimOp::TruncDiv => "KayoInt.kTruncDiv a b".into(),
        PrimOp::TruncRem => "KayoInt.kTruncRem a b".into(),
        PrimOp::Shl => ".ok (KayoInt.kShl a (KayoInt.kToNat b))".into(),
        PrimOp::Shr => ".ok (KayoInt.kShr a (KayoInt.kToNat b))".into(),
        PrimOp::WrappingAdd => format!(".ok (kayoWrapAdd{suffix} a b)"),
        PrimOp::WrappingSub => format!(".ok (kayoWrapSub{suffix} a b)"),
        PrimOp::WrappingMul => format!(".ok (kayoWrapMul{suffix} a b)"),
    }
}

const LEAN_RUNNER: &str = "import KayoPrelude.Arithmetic
open KayoSpec

def kayoSelftestRun {α : Type} (parse : String → α) (render : α → String)
    (f : α → α → KayoRes α) (xs : String) : IO Unit := do
  for line in xs.splitOn \";\" do
    match line.splitOn \" \" with
    | [a, b] =>
      match f (parse a) (parse b) with
      | .ok v => IO.println s!\"ok {render v}\"
      | .refused r => IO.println s!\"refused {r}\"
    | _ => pure ()
";

/// Checks that `KayoM.lean` lays out `Out`, `ExhaustReason`, and `Run` like [`KayoOut`].
fn kayo_m_layout() -> Result<(), String> {
    let path = repo_root().join("lean/kayo-prelude/KayoPrelude/KayoM.lean");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let squash = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    let text = squash(&text);
    let tags = [
        (KayoOut::<()>::Ok(()).tag(), "| .ok _ =>"),
        (KayoOut::<()>::Fail(0).tag(), "| .fail _ =>"),
        (KayoOut::<()>::Stuck.tag(), "| .stuck =>"),
        (KayoOut::<()>::Undef(0).tag(), "| .undef _ =>"),
    ];
    let mut required: Vec<String> = vec![
        squash(
            "inductive Out (α : Type u) where | ok : α → Out α | fail : UInt16 → Out α | stuck : Out α | undef : UInt16 → Out α",
        ),
        squash("inductive ExhaustReason where | fuel | timeout | oom"),
        squash(
            "inductive Run (α : Type u) where | done : Out α → Run α | exhausted : ExhaustReason → Run α",
        ),
    ];
    required.extend(tags.iter().map(|(t, arm)| format!("{arm} {t}")));
    let order = [
        ExhaustReason::Fuel,
        ExhaustReason::Timeout,
        ExhaustReason::Oom,
    ];
    if order
        .iter()
        .enumerate()
        .any(|(i, r)| usize::from(*r as u8) != i)
    {
        return Err("ExhaustReason discriminants drifted from KayoM.lean".into());
    }
    match required.iter().find(|r| !text.contains(r.as_str())) {
        Some(missing) => Err(format!("KayoM.lean layout drifted: missing `{missing}`")),
        None => Ok(()),
    }
}

fn lean_leg(cases: &[Case], interner: &mut CodeInterner) -> Result<Vec<Cell>, String> {
    kayo_m_layout()?;
    let mut src = LEAN_RUNNER.to_owned();
    let mut order = Vec::new();
    for op in PrimOp::ALL {
        for w in WIDTHS {
            let group: Vec<usize> = (0..cases.len())
                .filter(|&i| cases.get(i).is_some_and(|c| c.op == op && c.w == w))
                .collect();
            if group.is_empty() {
                continue;
            }
            let (ty, parse, render, suffix) = lean_width(w);
            let data: Vec<String> = group
                .iter()
                .filter_map(|&i| cases.get(i).map(|c| format!("{} {}", c.a, c.b)))
                .collect();
            let _ = writeln!(
                src,
                "#eval kayoSelftestRun (α := {ty}) (fun s => {parse}) (fun v => {render}) (fun a b => {}) \"{}\"",
                lean_op(op, suffix),
                data.join(";")
            );
            order.extend(group);
        }
    }
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let file = dir.path().join("KayoSelftestPrims.lean");
    std::fs::write(&file, src).map_err(|e| e.to_string())?;
    let out = ProcessSpec::new("lake")
        .args(["env", "lean"])
        .arg(&file)
        .current_dir(repo_root().join("lean/kayo-prelude"))
        .timeout(Duration::from_secs(600))
        .run()
        .map_err(|e| format!("lake env lean: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    if !out.success() {
        return Err(format!(
            "lake env lean exited {}: {}{}",
            out.status,
            stdout.lines().take(5).collect::<Vec<_>>().join(" | "),
            out.stderr_lossy()
        ));
    }
    let lines: Vec<&str> = stdout.lines().filter(|l| !l.is_empty()).collect();
    if lines.len() != order.len() {
        return Err(format!(
            "lean printed {} of {} outcomes",
            lines.len(),
            order.len()
        ));
    }
    let mut cells: Vec<Cell> = (0..cases.len()).map(|_| None).collect();
    for (i, line) in order.into_iter().zip(lines) {
        let cell = if let Some(v) = line.strip_prefix("ok ") {
            Ok(KayoRun::Done(KayoOut::Ok(v.to_owned())))
        } else if let Some(r) = line.strip_prefix("refused ") {
            Ok(refusal(r, interner))
        } else {
            Err(format!("unexpected lean output `{line}`"))
        };
        if let Some(slot) = cells.get_mut(i) {
            *slot = Some(cell);
        }
    }
    Ok(cells)
}

#[cfg(test)]
mod tests {
    use super::{
        BOUNDARY, CanonicalOutcome, Case, Cell, CodeInterner, EvalOutcome, ExhaustReason, IntWidth,
        KayoOut, KayoRun, Leg, MpmathStatus, PrimOp, PrimsSelftestReport, Val, ValueSuite,
        check_encoder_answers, compare_values, decimal, encoder_laws, eval_fn_with_coverage, float_expected,
        key_order_expected, matrix, mpmath_input, prover_encoding_check, reference_out, run_mpmath,
        run_prims_selftest, smt, tally,
    };
    use super::{LawProofEntry, LawProofStatus};
    use crate::lang::val::prims::codes;
    use std::collections::{BTreeMap, BTreeSet};

    #[test]
    fn prover_encoding_never_proves_false_nor_refutes_true_laws() {
        if !crate::lang::prove::z3_available() {
            return;
        }
        let cases = matrix();
        let laws = encoder_laws(&cases);
        assert!(laws.iter().any(|l| l.text.contains(" & ")));
        assert!(laws.iter().any(|l| l.text.contains("trunc_div")));
        assert!(laws.iter().any(|l| !l.holds && l.decidable));
        let checked =
            prover_encoding_check(&cases).expect("prover encoding agrees with the reference");
        assert_eq!(checked, laws.len());
    }

    #[test]
    fn symbolic_encoder_laws_must_not_all_be_unknown() {
        let laws = encoder_laws(&matrix());
        let answers = |symbolic: fn(bool) -> LawProofStatus| -> Vec<LawProofEntry> {
            let truth = |holds| if holds { LawProofStatus::Proved } else { LawProofStatus::Refuted };
            laws.iter()
                .map(|l| LawProofEntry {
                    name: l.name.clone(),
                    status: if l.symbolic { symbolic(l.holds) } else { truth(l.holds) },
                    detail: None,
                })
                .collect()
        };
        let check = |symbolic| check_encoder_answers(&laws, &answers(symbolic));
        let err = check(|_| LawProofStatus::Unknown).expect_err("nothing decided");
        assert!(err.contains("decides none"), "{err}");
        assert_eq!(
            check(|holds| if holds { LawProofStatus::Proved } else { LawProofStatus::Unknown }),
            Ok(())
        );
        for (wi, w) in super::ENCODER_WIDTHS.into_iter().enumerate() {
            let mut one_width_unknown = answers(|holds| {
                if holds { LawProofStatus::Proved } else { LawProofStatus::Refuted }
            });
            for entry in &mut one_width_unknown {
                if entry.name.starts_with(&format!("enc_sym_{wi}_")) {
                    entry.status = LawProofStatus::Unknown;
                }
            }
            let err = check_encoder_answers(&laws, &one_width_unknown)
                .expect_err("one width is never decided");
            assert!(
                err.contains("decides none") && err.contains(super::type_name(w)),
                "{err}"
            );
        }
        let err = check(|_| LawProofStatus::Proved).expect_err("false law");
        assert!(err.contains("UNSOUND"), "{err}");
        let err = check(|_| LawProofStatus::ToolError).expect_err("tool error");
        assert!(err.contains("did not run"), "{err}");
    }

    #[test]
    fn an_unavailable_mpmath_is_reported_with_its_reason() {
        let mut report = tally(&[], &[], Vec::new(), &CodeInterner::new());
        report.add_mpmath(MpmathStatus::Unavailable("no module".to_owned()));
        assert_eq!(
            report.mpmath_status,
            MpmathStatus::Unavailable("no module".to_owned())
        );
        assert!(report.passed());
        assert!(report.summary().contains("no module"), "{}", report.summary());
        report.add_mpmath(MpmathStatus::Failed("wrong".to_owned()));
        assert!(!report.passed());
    }

    #[test]
    fn every_leg_agrees_on_the_boundary_matrix() {
        let report = run_prims_selftest();
        eprintln!("{}", report.summary());
        assert_eq!(report.legs.len(), Leg::ALL.len());
        assert!(report.passed(), "{}", report.summary());
        assert!(report.reference_tags[0] > 0 && report.reference_tags[1] > 0);
        for name in ["div-by-zero", "int-overflow", "int-underflow"] {
            assert!(
                report.reference_fails.contains_key(name),
                "{name} never exercised"
            );
        }
    }

    /// Tallies a `CoreEval` leg that computes `op` on `U8` with `wrong` and is otherwise correct.
    fn tally_wrong_u8(cases: &[Case], op: PrimOp, wrong: fn(i128, i128) -> i128) -> PrimsSelftestReport {
        let reference: Vec<KayoRun<String>> = cases
            .iter()
            .map(|c| KayoRun::Done(reference_out(c).expect("table entry").map(|v| decimal(&v))))
            .collect();
        let cells: Vec<Cell> = cases
            .iter()
            .zip(&reference)
            .map(|(c, r)| {
                let (Val::Int(IntWidth::U8, a), Val::Int(_, b)) = (&c.va, &c.vb) else {
                    return Some(Ok(r.clone()));
                };
                let ok = matches!(r, KayoRun::Done(KayoOut::Ok(_)));
                Some(Ok(if c.op == op && ok {
                    KayoRun::Done(KayoOut::Ok(wrong(*a, *b).to_string()))
                } else {
                    r.clone()
                }))
            })
            .collect();
        tally(
            cases,
            &reference,
            vec![(Leg::CoreEval, Ok(cells))],
            &CodeInterner::new(),
        )
    }

    #[test]
    fn interior_pairs_catch_off_by_ones_that_boundary_pairs_miss() {
        fn wrong_div(a: i128, b: i128) -> i128 {
            (a * (8192 + b - 1).div_euclid(b)) >> 13
        }
        fn wrong_rem(a: i128, b: i128) -> i128 {
            a - b * wrong_div(a, b)
        }
        fn wrong_amount(b: i128) -> i128 {
            if (3..=6).contains(&b) { b + 1 } else { b }
        }
        fn wrong_shl(a: i128, b: i128) -> i128 {
            if b >= 8 { 0 } else { (a << wrong_amount(b)) & 255 }
        }
        fn wrong_shr(a: i128, b: i128) -> i128 {
            if b >= 8 { 0 } else { a >> wrong_amount(b) }
        }
        let all = matrix();
        let boundary: Vec<Case> = matrix()
            .into_iter()
            .filter(|c| BOUNDARY.contains(&c.a) && BOUNDARY.contains(&c.b))
            .collect();
        for (op, wrong) in [
            (PrimOp::Div, wrong_div as fn(i128, i128) -> i128),
            (PrimOp::Rem, wrong_rem),
            (PrimOp::Shl, wrong_shl),
            (PrimOp::Shr, wrong_shr),
        ] {
            let name = op.name();
            assert_eq!(tally_wrong_u8(&boundary, op, wrong).divergence_count, 0, "{name}");
            let report = tally_wrong_u8(&all, op, wrong);
            assert!(report.divergence_count > 0, "{name}");
            assert!(!report.passed(), "{name}");
        }
    }

    /// Whether a leg that returns `value` for `test` and the pinned result elsewhere is rejected.
    fn rejects(suite: ValueSuite, expected: &[(String, String)], test: &str, value: &str) -> bool {
        let outcomes: Vec<(&str, CanonicalOutcome)> = expected
            .iter()
            .map(|(name, want)| {
                let value = if name == test { value } else { want };
                (name.as_str(), CanonicalOutcome::Finished { value: value.to_owned() })
            })
            .collect();
        let got: Vec<_> = outcomes.iter().map(|(n, o)| (*n, Some(o))).collect();
        let v = compare_values(suite, Leg::Native, expected, &got);
        let mut report = tally(&[], &[], vec![(Leg::Native, Ok(Vec::new()))], &CodeInterner::new());
        report.add_values(vec![v]);
        report.legs[0].error.is_some() && !report.passed() && report.values[0].divergences.len() == 1
    }

    #[test]
    fn wrong_float_results_and_name_ordered_keys_are_divergences() {
        let float = float_expected();
        for (test, wrong) in [
            ("f32_0_add", 0x8000_0000_u64),
            ("f32_18_mul", 0x8000_0001),
            ("f32_4_add", 0x3f80_0001),
            ("f64_4_add", 0x3ff0_0000_0000_0001),
            ("f32_11_sub", 0),
        ] {
            assert!(float.iter().any(|(n, _)| n == test), "{test}");
            assert!(rejects(ValueSuite::Float, &float, test, &format!("int({wrong})")), "{test}");
        }
        let order = key_order_expected();
        for (test, name_ordered) in [
            ("enum_map_keys", "list([int(4), int(5), int(6), int(1), int(2), int(3), int(0)])"),
            ("struct_map_keys", "list([int(2), int(3), int(0), int(1)])"),
        ] {
            assert!(rejects(ValueSuite::KeyOrder, &order, test, name_ordered), "{test}");
        }
        let short = compare_values(ValueSuite::Float, Leg::Lean, &float, &[]);
        assert_eq!(short.compared, 0);
        assert!(!short.divergences.is_empty());
    }

    #[test]
    fn mpmath_agrees_or_is_unavailable() {
        let input = mpmath_input();
        let status = run_mpmath(&input);
        eprintln!("mpmath: {status:?}");
        if let MpmathStatus::Unavailable(reason) = &status {
            assert!(!reason.is_empty());
            return;
        }
        assert_eq!(status, MpmathStatus::Available(input.lines().count()));
        let one_plus_one_is_one = "32 add 1065353216 1065353216 1065353216";
        assert!(matches!(run_mpmath(one_plus_one_is_one), MpmathStatus::Failed(_)));
    }

    #[test]
    fn leftmost_failure_wins_and_right_operand_is_not_evaluated() {
        let mut ran = false;
        let out = KayoOut::<u8>::Undef(7).then_ltr(|| {
            ran = true;
            KayoOut::<u8>::Undef(9)
        });
        assert_eq!(out, KayoOut::Undef(7));
        assert!(!ran);
        assert_eq!(
            KayoOut::Ok(1u8).then_ltr(|| KayoOut::<u8>::Undef(9)),
            KayoOut::Undef(9)
        );
        assert_eq!(
            KayoOut::<u8>::Fail(2).then_ltr(|| KayoOut::<u8>::Stuck),
            KayoOut::Fail(2)
        );

        let core = crate::lang::elaborate_spec(
            "fn l(a: U8) -> U8 { (a / 0) + (255 + a) }\nfn r(a: U8) -> U8 { (255 + a) + (a / 0) }\nfn s(a: I64) -> I64 { (a % 0) - (a / -1) }",
        )
        .expect("left-to-right program");
        let mut interner = CodeInterner::new();
        let mut run = |f: &str, v: Val| {
            eval_fn_with_coverage(&core, f, vec![v], &BTreeMap::new())
                .0
                .to_kayo_run(&mut interner)
        };
        assert_eq!(
            run("l", Val::Int(IntWidth::U8, 1)),
            KayoRun::Done(KayoOut::Fail(codes::DIV_ZERO))
        );
        assert_eq!(
            run("r", Val::Int(IntWidth::U8, 1)),
            KayoRun::Done(KayoOut::Fail(codes::OVERFLOW))
        );
        assert_eq!(
            run("s", Val::Int(IntWidth::I64, i128::from(i64::MIN))),
            KayoRun::Done(KayoOut::Fail(codes::MOD_ZERO))
        );
    }

    #[test]
    fn undef_stuck_and_fail_bridge_losslessly() {
        let mut interner = CodeInterner::new();
        let undef = EvalOutcome::Refused("undef:read-uninit".into());
        let KayoRun::Done(KayoOut::Undef(label)) = undef.to_kayo_run(&mut interner) else {
            panic!("undef refusal must bridge to undef");
        };
        assert!(label >= codes::FIRST_DYNAMIC);
        let first = EvalOutcome::Refused("undef:a".into()).to_kayo_run(&mut interner);
        let second = EvalOutcome::Refused("undef:b".into()).to_kayo_run(&mut interner);
        assert_ne!(first, second);
        for outcome in [
            EvalOutcome::Finished(Val::Int(IntWidth::U8, 7)),
            EvalOutcome::Refused("div-by-zero".into()),
            EvalOutcome::Refused("custom-code".into()),
            EvalOutcome::Refused("stuck".into()),
            undef,
        ] {
            let run = outcome.to_kayo_run(&mut interner);
            assert_eq!(run.to_eval_outcome(&interner), Some(outcome));
        }
        assert_eq!(
            EvalOutcome::Refused("fail:div-by-zero".into()).to_kayo_run(&mut interner),
            KayoRun::Done(KayoOut::Fail(codes::DIV_ZERO))
        );
        assert_eq!(
            EvalOutcome::Refused("stuck".into()).to_kayo_run(&mut interner),
            KayoRun::Done(KayoOut::Stuck)
        );
    }

    #[test]
    fn choose_empty_is_stuck_and_exhausted_is_never_compared() {
        assert_eq!(KayoOut::<u8>::choose([]), BTreeSet::from([KayoOut::Stuck]));
        assert_eq!(
            KayoOut::choose([2u8, 1, 2]),
            BTreeSet::from([KayoOut::Ok(1), KayoOut::Ok(2)])
        );
        let fuel = EvalOutcome::Incomplete {
            reason: "fuel-exhausted:200000".into(),
        }
        .to_kayo_run(&mut CodeInterner::new());
        assert_eq!(fuel, KayoRun::Exhausted(ExhaustReason::Fuel));
        assert_eq!(fuel.semantic_eq(&fuel), None);
        assert_eq!(fuel.semantic_eq(&KayoRun::Done(KayoOut::Stuck)), None);
        assert_eq!(
            KayoRun::<Val>::Done(KayoOut::Stuck).semantic_eq(&KayoRun::Done(KayoOut::Stuck)),
            Some(true)
        );
    }

    #[test]
    fn native_prelude_emits_flat_out_and_the_shared_code_table() {
        let core =
            crate::lang::elaborate_spec("fn f(a: U8, b: U8) -> U8 { a / b }\ntest t { f(1, 2) }")
                .expect("program");
        let lib = crate::lang::backend::native::emit_runner_lib(&core);
        assert!(lib.contains(
            "pub enum KayoOut<T> { Ok(T) = 0, Fail(u16) = 1, Stuck = 2, Undef(u16) = 3 }"
        ));
        assert!(lib.contains("size_of::<KayoOut<u8>>() == 4"));
        for (code, name) in codes::WELL_KNOWN {
            assert!(lib.contains(&format!("({code}, {name:?})")), "{name}");
        }
        assert!(lib.contains("__kayo_div("));
        assert_eq!(std::mem::size_of::<KayoOut<u8>>(), 4);
    }

    #[test]
    fn qf_bv_guards_precede_raw_division_and_shifts() {
        for (op, w) in [
            (PrimOp::Div, IntWidth::U8),
            (PrimOp::Rem, IntWidth::U64),
            (PrimOp::Div, IntWidth::I64),
            (PrimOp::TruncRem, IntWidth::U256),
        ] {
            let bits = smt::bv_bits(w).expect("fixed width");
            let term = smt::bv_outcome_term(op, w, "x", "y").expect("lowered");
            assert!(
                term.starts_with(&format!("(ite (= y (_ bv0 {bits})) (concat #x01")),
                "{term}"
            );
        }
        let shl = smt::bv_outcome_term(PrimOp::Shl, IntWidth::I64, "x", "y").expect("lowered");
        assert!(
            shl.contains("(ite (bvslt y (_ bv0 64)) x (bvshl x y))"),
            "{shl}"
        );
        assert!(smt::bv_outcome_term(PrimOp::Shl, IntWidth::Int, "x", "y").is_none());
    }
}

#![forbid(unsafe_code)]
//! `kayo selftest prims`: boundary-matrix parity of the single guarded primitives table.
//!
//! Every admitted `(primitive, width, a, b)` over [`BOUNDARY`] × [`BOUNDARY`] is evaluated by
//! the [`Leg`]s and compared as `Run (Out decimal)` against the [`Leg::Reference`] table
//! ([`kayo_lang_core::lang::val::prims`]).
//! Any disagreement on an `ok` value, `fail` code, `stuck`, or `undef` label is a divergence;
//! an enabled leg that cannot run, errors, or exhausts a resource fails the selftest closed.

use super::compare::CanonicalOutcome;
use super::core_eval::{EvalOutcome, NormativeLimits, eval_fn_with_coverage};
use super::core_ir::{BuiltinOp, CoreProgram, Expr, IntWidth, TestDecl};
use super::smt_ir::prims as smt;
use super::u256::KayoU256;
use super::val::prims::{self, PrimOp};
use super::val::{CodeInterner, EvalFlow, ExhaustReason, KayoOut, KayoRun, Val};
use kayo_native_rt::KayoInt;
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
    /// Leg-level failure (unavailable tool, build error, protocol error).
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
}

/// Cap on [`PrimsSelftestReport::divergences`].
pub const MAX_REPORTED_DIVERGENCES: usize = 64;

impl PrimsSelftestReport {
    /// Whether every enabled leg ran to completion and agreed with the reference on every case.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.divergence_count == 0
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
    tally(&cases, &reference, legs, &interner)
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
            for a in BOUNDARY {
                let Some(va) = value_at(w, a) else { continue };
                for b in BOUNDARY {
                    let Some(vb) = value_at(w, b) else { continue };
                    cases.push(Case {
                        op,
                        w,
                        a,
                        b,
                        va: va.clone(),
                        vb,
                    });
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
        Val::U256(_) => Val::Ctor(kv.to_owned(), "U256Val".to_owned(), vec![v.clone()]),
        Val::Int(_, n) => Val::Ctor(
            kv.to_owned(),
            "Int".to_owned(),
            vec![
                Val::Ctor(kw.to_owned(), type_name(w).to_owned(), vec![]),
                Val::Z(KayoInt::from(*n)),
            ],
        ),
        _ => Val::Ctor(
            kv.to_owned(),
            "Int".to_owned(),
            vec![
                Val::Ctor(kw.to_owned(), "Int".to_owned(), vec![]),
                v.clone(),
            ],
        ),
    }
}

/// Decodes an `eval.kayo` `EvalFlow` value.
fn self_hosted_flow(v: &Val, interner: &mut CodeInterner) -> Result<KayoRun<String>, String> {
    match v {
        Val::Ctor(_, variant, args) => match (variant.as_str(), args.as_slice()) {
            ("Ok", [Val::Ctor(_, kind, payload)]) => match (kind.as_str(), payload.as_slice()) {
                ("Int", [_, n]) | ("U256Val", [n]) => Ok(KayoRun::Done(KayoOut::Ok(decimal(n)))),
                _ => Err(format!("unexpected KVal {v:?}")),
            },
            ("Refused", [Val::Str(r)]) => Ok(refusal(r, interner)),
            _ => Err(format!("unexpected EvalFlow {v:?}")),
        },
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
                Some(sym) => (arith, vec![Val::Str(sym.to_owned()), a, b]),
                None => (
                    qual,
                    vec![
                        Val::Str(type_name(c.w).to_owned()),
                        Val::Str(c.op.name().to_owned()),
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
    let out = ProcessSpec::new("z3")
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
    name: String,
    text: String,
    holds: bool,
    decidable: bool,
}

fn encoder_laws(cases: &[Case]) -> Vec<EncoderLaw> {
    let mut laws = Vec::new();
    for (wi, w) in ENCODER_WIDTHS.into_iter().enumerate() {
        let t = type_name(w);
        for (i, (identity, holds)) in ENCODER_IDENTITIES.iter().enumerate() {
            laws.push(EncoderLaw {
                name: format!("enc_sym_{wi}_{i}"),
                text: format!(
                    "forall a: {t}, b: {t}. {}",
                    identity.replace("W::", &format!("{t}::"))
                ),
                holds: *holds,
                decidable: false,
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
                        name: format!("enc_pin_{wi}_{}_{k}_{suffix}", op.name()),
                        text: format!(
                            "forall a: {t}, b: {t}. (a == {la} && b == {lb}) ==> {} == {value}",
                            op_expr(op, w)
                        ),
                        holds,
                        decidable,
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
    let status = |name: &str| report.laws.iter().find(|e| e.name == name);
    for l in &laws {
        let Some(entry) = status(&l.name) else {
            return Err(format!("prover encoding skipped law `{}`", l.text));
        };
        let bad = match (&entry.status, l.holds, l.decidable) {
            (super::ide::LawProofStatus::Proved, false, _) => Some("UNSOUND: proves a false law"),
            (super::ide::LawProofStatus::Refuted, true, _) => Some("refutes a true law"),
            (super::ide::LawProofStatus::Proved | super::ide::LawProofStatus::Refuted, _, _)
            | (_, _, false) => None,
            (_, _, true) => Some("leaves in-fragment arithmetic undecided"),
        };
        if let Some(bad) = bad {
            return Err(format!(
                "prover encoding {bad}: `{}` is {:?} ({})",
                l.text,
                entry.status,
                entry.detail.as_deref().unwrap_or("")
            ));
        }
    }
    Ok(laws.len())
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
        CodeInterner, EvalOutcome, ExhaustReason, IntWidth, KayoOut, KayoRun, Leg, PrimOp, Val,
        encoder_laws, eval_fn_with_coverage, matrix, prover_encoding_check, run_prims_selftest,
        smt,
    };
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

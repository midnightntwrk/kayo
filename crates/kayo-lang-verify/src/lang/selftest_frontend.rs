#![forbid(unsafe_code)]
//! Frontend self-test: generated programs per language feature, type mutations, binder skeletons,
//! source transforms, and a comparison of the Rust and Lean legs on all of them.
//!
//! Each generated program carries an expected outcome computed in Rust, independently of every
//! evaluator under test.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use super::backend::{Backend as _, lean::LeanBackend};
use super::compare::{
    CanonicalOutcome, CompareLeg, NotRunReason, RefusalPhase, canonicalize_val_for,
    check_val_against_ty, evaluate_core_leg_batch_with_hooks, unavailable_reason,
};
use super::core_eval::{EvalOutcome, eval_program_with_grammar_coverage};
use super::core_ir::{CoreProgram, TestDecl};
use super::hillclimb::eval_outcome_to_canonical;
use super::token::{Token, TokenKind, lex};
use super::transform::{Evaluation, EvaluationCache, check_source_transforms};
use super::{LangError, load_and_elaborate_with_overrides};

/// Default generator seed.
pub const SEED: u64 = 0x5eed_0005_0002;
/// Declarations shared by every program built from [`expressions`].
pub const PRELUDE: &str = "fn ident<T>(x: T) -> T { x }\n";
/// Number of expressions yielded by [`expressions`].
pub const COUNT: usize = 320;

const RUST_LEGS: [CompareLeg; 2] = [CompareLeg::CoreEval, CompareLeg::Native];

fn seeds(mut seed: u64) -> impl Iterator<Item = u64> {
    std::iter::repeat_with(move || {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        seed
    })
}

fn expression(index: usize, seed: u64) -> String {
    let a = seed % 251;
    let b = (seed >> 16) % 239 + 1;
    let n = if (seed >> 48) & 1 == 0 {
        format!("(-{a})")
    } else {
        a.to_string()
    };
    let d = if (seed >> 48) & 2 == 0 {
        format!("(-{b})")
    } else {
        b.to_string()
    };
    match index % 16 {
        0 => format!("(340282366920938463463374607431768211456 + {a}) * {n}"),
        1 => format!("let x: U8 = {a}; U8::wrapping_add(x,{b})"),
        2 => format!("let x: U64 = {a}; U8::to_int(U64::to_u8(x)) + {n}"),
        3 => format!("({n} / {d}, {n} % {d})"),
        4 => format!("let x: I64 = {n}; (I64::checked_div(x,{d}), I64::checked_rem(x,{d}))"),
        5 => format!("let x = {a}; let x = x + {b}; ident(x)"),
        6 => format!("match Option::Some({n}) {{ Option::Some(x) => x + {b}, Option::None => 0 }}"),
        7 => format!("let x: U32 = {a}; U32::to_int(ident(x))"),
        8 => format!("let k: U8 = {a}; let m = Map::insert(Map::empty(),k,{b}); Map::get(m,k)"),
        9 => format!("let k: U64 = {a}; Set::contains(Set::insert(Set::empty(),k),{b})"),
        10 => format!("let a: U8 = {a}; U8::checked_mul(a,{b})"),
        11 => format!("let a: U256 = {a}; U256::to_int(a + {b})"),
        12 => format!("let x: U16 = {b}; U16::to_int(x) + {n}"),
        13 => format!("Int::checked_div({n},0)"),
        14 => format!("let x: U8 = {a}; x + 255"),
        _ => format!("({n} / {d}) * {d} + {n} % {d} == {n}"),
    }
}

/// Generates [`COUNT`] integer and collection test expressions over [`PRELUDE`].
///
/// Every expression with index 15 modulo 32 is a true proposition, and index 31 a false one.
pub fn expressions() -> impl Iterator<Item = String> {
    seeds(SEED).take(COUNT).enumerate().map(|(i, seed)| {
        let expr = expression(i, seed);
        if i % 32 == 31 {
            format!("!({expr})")
        } else {
            expr
        }
    })
}

/// Language feature exercised by a generated program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Feature {
    /// `bits!` patterns.
    Bits,
    /// Bidirectional `mapping` with a `bits!` row.
    Mapping,
    /// `effect` declarations handled by `handle .. with`.
    Effect,
    /// `F32` arithmetic.
    F32,
    /// `F64` arithmetic.
    F64,
    /// `Bytes` construction and access.
    Bytes,
    /// `pub` items used through `import`, with private items of equal name in both modules.
    Modules,
    /// Calls and struct literals with fields of different types.
    Records,
    /// Local binders of functions in two modules.
    FnBinders,
    /// Binders of machine rules.
    RuleBinders,
}

impl Feature {
    /// Features covered by [`feature_cases`].
    pub const GENERATED: [Self; 8] = [
        Self::Bits,
        Self::Mapping,
        Self::Effect,
        Self::F32,
        Self::F64,
        Self::Bytes,
        Self::Modules,
        Self::Records,
    ];
}

/// Generated program of one or two modules with one test.
///
/// Top-level names contain the case index, so several cases can share one program.
#[derive(Clone, Debug)]
pub struct FrontendCase {
    /// Test name.
    pub name: String,
    /// Exercised feature.
    pub feature: Feature,
    /// Declarations of the root module.
    pub decls: String,
    /// Test expression.
    pub expr: String,
    /// Declarations of module `lib`.
    pub lib: String,
    /// Names imported from `lib`.
    pub imports: Vec<String>,
    /// Outcome required of every leg.
    pub expected: CanonicalOutcome,
}

/// Source text of a root module and its `lib` module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sources {
    /// Root module.
    pub main: String,
    /// Module `lib`; empty when nothing is imported from it.
    pub lib: String,
}

impl Sources {
    /// Joins `cases` into one program with one test per case.
    #[must_use]
    pub fn new<'a>(cases: impl IntoIterator<Item = &'a FrontendCase>) -> Self {
        let (mut imports, mut decls, mut lib) = (Vec::new(), String::new(), String::new());
        for case in cases {
            imports.extend(case.imports.iter().map(String::as_str));
            lib.push_str(&case.lib);
            let _ = writeln!(decls, "{}test {} {{ {} }}", case.decls, case.name, case.expr);
        }
        let main = if imports.is_empty() {
            decls
        } else {
            format!("import lib::{{{}}};\n{decls}", imports.join(", "))
        };
        Self { main, lib }
    }

    /// Elaborates both modules.
    ///
    /// # Errors
    /// Returns [`LangError`] when the program is refused.
    pub fn elaborate(&self) -> Result<CoreProgram, LangError> {
        let overrides = BTreeMap::from([
            (PathBuf::from("main.kayo"), self.main.clone()),
            (PathBuf::from("lib.kayo"), self.lib.clone()),
        ]);
        load_and_elaborate_with_overrides(Path::new("selftest-frontend/main.kayo"), &overrides)
            .map(|(_, core)| core)
    }
}

fn finished(value: impl Into<String>) -> CanonicalOutcome {
    CanonicalOutcome::Finished {
        value: value.into(),
    }
}

fn refused(code: &str) -> CanonicalOutcome {
    CanonicalOutcome::Refused {
        code: code.to_owned(),
        phase: RefusalPhase::Static,
    }
}

/// Generates `per_feature` programs for each of [`Feature::GENERATED`].
#[must_use]
pub fn feature_cases(seed: u64, per_feature: usize) -> Vec<FrontendCase> {
    Feature::GENERATED
        .into_iter()
        .flat_map(|feature| std::iter::repeat_n(feature, per_feature))
        .zip(seeds(seed))
        .enumerate()
        .map(|(i, (feature, seed))| feature_case(feature, i, seed))
        .collect()
}

#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one program template per language feature, each over the same four random bytes"
)]
fn feature_case(feature: Feature, i: usize, seed: u64) -> FrontendCase {
    let [a, b, c, d, ..] = seed.rotate_left(24).to_le_bytes();
    let (mut lib, mut imports) = (String::new(), Vec::new());
    let (decls, expr, expected) = match feature {
        Feature::Bits => {
            let (tag, word) = (a >> 4, u16::from_be_bytes([if c & 1 == 0 { a } else { d }, b]));
            let low = if word >> 12 == u16::from(tag) { word & 0xfff } else { 0 };
            (
                format!(
                    "fn low{i}(x: U16) -> U16 {{ match x {{ bits![{tag}:4, lo:12] => lo, _ => 0 }} }}\n\
                     fn swap{i}(x: U8) -> (U8, U8) {{ match x {{ bits![hi:3, lo:5] => (lo, hi), _ => (0, 0) }} }}\n"
                ),
                format!("(low{i}({word}), swap{i}({c}))"),
                format!("tuple(int({low}), tuple(int({}), int({})))", c & 31, c >> 5),
            )
        }
        Feature::Mapping => {
            let (dst, src) = (b & 7, c & 7);
            let decoded = match a {
                0 => format!("some(ctor(Op{i}::Nop))"),
                64..=127 => format!(
                    "some(ctor_struct(Op{i}::Ld{{dst: int({}), src: int({})}}))",
                    (a >> 3) & 7,
                    a & 7
                ),
                _ => "none".to_owned(),
            };
            (
                format!(
                    "enum Op{i} {{ Nop, Ld {{ dst: U8, src: U8 }} }}\n\
                     mapping op{i} : U8 <-> Op{i} {{ 0 <-> Op{i}::Nop, \
                     bits![1:2, dst:3, src:3] <-> Op{i}::Ld {{ dst, src }} }}\n"
                ),
                format!("(op{i}_decode({a}), op{i}_encode(Op{i}::Ld {{ dst: {dst}, src: {src} }}))"),
                format!("tuple({decoded}, int({}))", 64 + dst * 8 + src),
            )
        }
        Feature::Effect => (
            format!(
                "effect Bus{i} {{ fn read{i}(addr: U8) -> U8; }}\n\
                 machine Cpu{i}[Bus{i}] {{ tapes {{ x: U8 }} rule step(p: U8) -> U8 {{ x: v => r }} \
                 where {{ let r = Bus{i}::read{i}(p); U8::wrapping_add(v, r) }} }}\n\
                 machine Mem{i} {{ tapes {{ v: U8 }} rule read{i}(addr: U8) -> U8 {{ v: cur }} \
                 where {{ U8::wrapping_mul(cur, addr) }} }}\n\
                 machine Sys{i} {{ tapes {{ c: Cpu{i}, m: Mem{i}, r: U8 }} \
                 rule tick(p: U8) {{ c: c0 => c1, m: m0 => m1, r: _ => out }} \
                 where {{ let (c1, m1, out) = handle c0.step(p) with Bus{i} => m0; }} }}\n"
            ),
            format!(
                "Sys{i}::init({{ c: Cpu{i}::init({{ x: {a} }}), m: Mem{i}::init({{ v: {b} }}), r: 0 }})\
                 .tick({c}).last.tapes.r"
            ),
            format!("int({})", a.wrapping_add(b.wrapping_mul(c))),
        ),
        Feature::F32 => {
            let (x, y) = (f32::from(a) / 8.0, f32::from(b) + 0.1);
            (
                format!("fn f{i}(x: F32, y: F32) -> (F32, Bool) {{ (x * y - x / y, x < y) }}\n"),
                format!("f{i}({x:?}f32, {y:?}f32)"),
                format!("tuple(f32(0x{:08x}), bool({}))", (x * y - x / y).to_bits(), x < y),
            )
        }
        Feature::F64 => {
            let (x, y) = (f64::from(a) / 8.0, f64::from(b) + 0.1);
            (
                format!("fn f{i}(x: F64, y: F64) -> (F64, Bool) {{ (x * y - x / y, x < y) }}\n"),
                format!("f{i}({x:?}, {y:?})"),
                format!("tuple(f64(0x{:016x}), bool({}))", (x * y - x / y).to_bits(), x < y),
            )
        }
        Feature::Bytes => {
            let bytes = [a, 0, 0, b, c];
            let (start, at) = (usize::from(c % 5), usize::from(d % 8));
            (
                format!(
                    "fn join{i}(x: U8, y: U8, z: U8) -> Bytes \
                     {{ Bytes::from_u8(x) ++ Bytes::zeros(2) ++ Bytes::from_list([y, z]) }}\n"
                ),
                format!(
                    "let v: Bytes = join{i}({a}, {b}, {c}); \
                     (Bytes::slice(v, {start}, 5), Bytes::get_or(v, {at}, {d}))"
                ),
                format!(
                    "tuple(bytes({:?}), int({}))",
                    &bytes[start..],
                    bytes.get(at).unwrap_or(&d)
                ),
            )
        }
        Feature::Modules => {
            lib = format!(
                "pub struct Pair{i} {{ a: Int, b: Int }}\n\
                 fn hidden{i}(x: Int) -> Int {{ x * {b} }}\n\
                 pub fn make{i}(x: Int) -> Pair{i} {{ new Pair{i} {{ a: x, b: hidden{i}(x) }} }}\n"
            );
            imports = vec![format!("Pair{i}"), format!("make{i}")];
            let (a, b, c) = (i32::from(a), i32::from(b), i32::from(c));
            (
                format!(
                    "fn hidden{i}(p: Pair{i}) -> Int {{ p.b - p.a * {c} }}\n"
                ),
                format!("hidden{i}(make{i}({a}))"),
                format!("int({})", a * b - a * c),
            )
        }
        Feature::Records | Feature::FnBinders | Feature::RuleBinders => (
            format!(
                "struct Rec{i} {{ id: Int, tag: Str, on: Bool }}\n\
                 fn rec{i}(id: Int, tag: Str, on: Bool) -> Rec{i} {{ new Rec{i} {{ id: id, tag: tag, on: on }} }}\n\
                 fn use{i}(r: Rec{i}) -> (Int, Str) {{ let n: Int = r.id + 1; let s: Str = r.tag; \
                 if r.on {{ (n, s) }} else {{ (0, \"off\") }} }}\n"
            ),
            format!("use{i}(rec{i}({a}, \"t{b}\", {}))", c & 1 == 0),
            if c & 1 == 0 {
                format!("tuple(int({}), str(\"t{b}\"))", u16::from(a) + 1)
            } else {
                "tuple(int(0), str(\"off\"))".to_owned()
            },
        ),
    };
    FrontendCase {
        name: format!("t{i}"),
        feature,
        decls,
        expr,
        lib,
        imports,
        expected: finished(expected),
    }
}

const SCALAR_TYPES: [&str; 11] = [
    "U8", "U16", "U32", "U64", "U256", "I64", "Int", "Bool", "F32", "F64", "Bytes",
];

/// Kind of change that [`type_mutants`] makes to a well-typed program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeMutation {
    /// Removes the annotation of a `let` whose value has a known type. The program stays valid.
    Erase,
    /// Replaces one written type with an incompatible one.
    Overwrite,
    /// Swaps two adjacent call arguments of different types.
    SwapArgs,
}

/// Generates every [`TypeMutation`] of `sources`.
///
/// # Errors
/// Returns [`LangError`] if a module fails to lex.
pub fn type_mutants(sources: &Sources) -> Result<Vec<(TypeMutation, Sources)>, LangError> {
    let mut out = Vec::new();
    for (kind, main) in module_mutants(&sources.main)? {
        out.push((kind, Sources { main, ..sources.clone() }));
    }
    for (kind, lib) in module_mutants(&sources.lib)? {
        out.push((kind, Sources { lib, ..sources.clone() }));
    }
    Ok(out)
}

fn module_mutants(src: &str) -> Result<Vec<(TypeMutation, String)>, LangError> {
    let tokens = lex(src)?;
    let mut out = Vec::new();
    let mut push = |kind, start: usize, end: usize, text: &str| {
        out.push((kind, format!("{}{text}{}", &src[..start], &src[end..])));
    };
    let literal = |t: &Token| {
        matches!(
            t.kind,
            TokenKind::Int(_) | TokenKind::Float(_) | TokenKind::Str(_) | TokenKind::Bool(_)
        )
    };
    for (i, window) in tokens.windows(2).enumerate() {
        if let TokenKind::Ident(name) = &window[0].kind
            && window[1].kind != TokenKind::ColonColon
        {
            let wrong = if name == "Str" { "Bool" } else { "Str" };
            if name == "Str" || SCALAR_TYPES.contains(&name.as_str()) {
                push(TypeMutation::Overwrite, window[0].span.start, window[0].span.end, wrong);
            }
        }
        if let [kw, name, colon, ty, eq, ..] = &tokens[i..]
            && kw.kind == TokenKind::KwLet
            && colon.kind == TokenKind::Colon
            && matches!((&name.kind, &ty.kind), (TokenKind::Ident(_), TokenKind::Ident(_)))
            && eq.kind == TokenKind::Eq
        {
            push(TypeMutation::Erase, colon.span.start, ty.span.end, "");
        }
        if let [open, x, comma, y, close, ..] = &tokens[i..]
            && matches!(open.kind, TokenKind::LParen | TokenKind::Comma)
            && comma.kind == TokenKind::Comma
            && matches!(close.kind, TokenKind::RParen | TokenKind::Comma)
            && literal(x)
            && literal(y)
            && std::mem::discriminant(&x.kind) != std::mem::discriminant(&y.kind)
            && in_call(&tokens[..=i])
        {
            let text = |t: &Token| &src[t.span.start..t.span.end];
            let swapped = format!("{}, {}", text(y), text(x));
            push(TypeMutation::SwapArgs, x.span.start, y.span.end, &swapped);
        }
    }
    Ok(out)
}

/// Whether the innermost open parenthesis in `tokens` follows a name.
fn in_call(tokens: &[Token]) -> bool {
    let mut depth = 0_usize;
    for (i, token) in tokens.iter().enumerate().rev() {
        match token.kind {
            TokenKind::RParen => depth += 1,
            TokenKind::LParen if depth == 0 => {
                return i > 0 && matches!(tokens[i - 1].kind, TokenKind::Ident(_));
            }
            TokenKind::LParen => depth -= 1,
            _ => {}
        }
    }
    false
}

/// Counts and failures of [`check_type_mutations`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TypeMutationReport {
    /// Mutants with an erased annotation.
    pub erased: usize,
    /// Mutants with an overwritten type.
    pub overwritten: usize,
    /// Mutants with swapped arguments.
    pub swapped: usize,
    /// One message per mutant that broke its requirement.
    pub failures: Vec<String>,
}

/// Checks the typechecker `check` on every type mutant of `cases`.
///
/// `check` must refuse each ill-typed mutant statically,
/// and each program with an erased annotation must keep the outcome of its case.
pub fn check_type_mutations(
    cases: &[FrontendCase],
    check: impl Fn(&Sources) -> Result<CoreProgram, LangError>,
) -> TypeMutationReport {
    let mut report = TypeMutationReport::default();
    for case in cases {
        let mutants = match type_mutants(&Sources::new([case])) {
            Ok(mutants) => mutants,
            Err(err) => {
                report.failures.push(format!("{}: {err}", case.name));
                continue;
            }
        };
        for (kind, sources) in mutants {
            let checked = check(&sources);
            let holds = match kind {
                TypeMutation::Erase => {
                    report.erased += 1;
                    checked
                        .as_ref()
                        .is_ok_and(|core| eval_sound(core) == case.expected)
                }
                TypeMutation::Overwrite => {
                    report.overwritten += 1;
                    matches!(checked, Err(LangError::Refusal { .. }))
                }
                TypeMutation::SwapArgs => {
                    report.swapped += 1;
                    matches!(checked, Err(LangError::Refusal { .. }))
                }
            };
            if !holds {
                let got = checked.map_or_else(|e| e.to_string(), |_| "accepted".to_owned());
                report.failures.push(format!(
                    "{} {kind:?}: {got}\n{}{}",
                    case.name, sources.lib, sources.main
                ));
            }
        }
    }
    report
}

/// Evaluates the test of `core` and requires its value to have the declared type.
fn eval_sound(core: &CoreProgram) -> CanonicalOutcome {
    match eval_program_with_grammar_coverage(core, &BTreeMap::new()).0 {
        EvalOutcome::Finished(value) => {
            if let Some(test) = core.tests.first()
                && let Err(message) = check_val_against_ty(&value, test.body.ty())
            {
                return CanonicalOutcome::Error { message };
            }
            finished(canonicalize_val_for(&value, Some(core)))
        }
        other => eval_outcome_to_canonical(other),
    }
}

/// Elaborates and evaluates `case` alone.
#[must_use]
pub fn run_case(case: &FrontendCase) -> CanonicalOutcome {
    match Sources::new([case]).elaborate() {
        Ok(core) => eval_sound(&core),
        Err(err) => super::compare::lang_error_to_outcome(err),
    }
}

/// Compares `run` with the expected outcome of each case and returns one message per mismatch.
pub fn check_cases(
    cases: &[FrontendCase],
    run: impl Fn(&FrontendCase) -> CanonicalOutcome,
) -> Vec<String> {
    cases
        .iter()
        .filter_map(|case| {
            let got = run(case);
            let Sources { main, lib } = Sources::new([case]);
            (got != case.expected).then(|| {
                format!("{}: expected {:?}, got {got:?}\n{lib}{main}", case.name, case.expected)
            })
        })
        .collect()
}

const FN_HOLES: u32 = 7;
const FN_LABELS: usize = 4;

/// Enumerates the binder skeletons of a function with seven name holes across two modules.
///
/// Holes with equal labels get equal names. Each assignment of at most four labels appears once
/// up to renaming, and the names rotate through `__state`, `__env`, an imported function,
/// and a function that is private in both modules.
/// A skeleton that uses a name outside its scope must be refused with `unresolved-name`.
#[must_use]
pub fn fn_binder_cases() -> Vec<FrontendCase> {
    (0..FN_LABELS.pow(FN_HOLES))
        .filter_map(|code| {
            let labels: [usize; FN_HOLES as usize] =
                std::array::from_fn(|hole| (code >> (2 * hole)) % FN_LABELS);
            let mut fresh = 0;
            labels
                .iter()
                .all(|&label| {
                    let canonical = label <= fresh;
                    fresh = fresh.max(label + 1);
                    canonical
                })
                .then_some(labels)
        })
        .enumerate()
        .map(|(i, labels)| fn_binder_case(i, labels))
        .collect()
}

fn fn_binder_case(i: usize, labels: [usize; FN_HOLES as usize]) -> FrontendCase {
    let pool = [
        "value".to_owned(),
        "__state".to_owned(),
        "__env".to_owned(),
        format!("shared{i}"),
        format!("helper{i}"),
    ];
    let [param, outer, arm, inner, arm_use, outer_use, lib_param] =
        labels.map(|label| pool[(label + i) % pool.len()].as_str());
    let lookup = |scope: &[(&str, i64)], name: &str| {
        scope.iter().rev().find(|(n, _)| *n == name).map(|(_, v)| *v)
    };
    let input = i64::try_from(i).unwrap_or(0) % 7 + 1;
    let arm_scope = [
        (param, input),
        (outer, input + 10),
        (arm, input + 110),
        (inner, input + 1110),
    ];
    let shared = |x: i64| {
        let env = x * 100;
        env * 5 + lookup(&[(lib_param, x), ("__env", env)], lib_param).unwrap_or(0)
    };
    let value = lookup(&arm_scope, arm_use)
        .zip(lookup(&arm_scope[..2], outer_use))
        .map(|(in_arm, in_outer)| {
            in_arm * 3 + input + 1110 + in_outer * 7 + shared(input + 10) + 1
        });
    FrontendCase {
        name: format!("b{i}"),
        feature: Feature::FnBinders,
        decls: format!(
            "fn helper{i}(x: Int) -> Int {{ x + 1 }}\n\
             fn run{i}({param}: Int) -> Int {{ let {outer} = {param} + 10; \
             let result = match Option::Some({outer} + 100) {{ \
             Option::Some({arm}) => {{ let {inner} = {arm} + 1000; {arm_use} * 3 + {inner} }}, \
             Option::None => 0 }}; \
             result + {outer_use} * 7 + helper{i}(shared{i}({outer})) }}\n"
        ),
        expr: format!("run{i}({input})"),
        lib: format!(
            "fn helper{i}(x: Int) -> Int {{ x * 100 }}\n\
             pub fn shared{i}({lib_param}: Int) -> Int \
             {{ let __env = helper{i}({lib_param}); __env * 5 + {lib_param} }}\n"
        ),
        imports: vec![format!("shared{i}")],
        expected: value.map_or_else(
            || refused("unresolved-name"),
            |v| finished(format!("int({v})")),
        ),
    }
}

/// Enumerates distinct names for the input, state payload, and tape binders of a machine rule
/// whose tape is named `__state` in every second case.
///
/// An input with the name of the tape must be refused with `shadowed-tape`.
#[must_use]
pub fn rule_binder_cases() -> Vec<FrontendCase> {
    let pool = ["value", "__state", "__env", "acc", "self_"];
    let mut out = Vec::new();
    for input in pool {
        for payload in pool {
            for tape in pool {
                if BTreeSet::from([input, payload, tape]).len() < 3 {
                    continue;
                }
                let i = out.len();
                let field = if i % 2 == 0 { "acc" } else { "__state" };
                out.push(FrontendCase {
                    name: format!("r{i}"),
                    feature: Feature::RuleBinders,
                    decls: format!(
                        "machine M{i} {{ tapes {{ {field}: Int }} \
                         states {{ Start, Held(Int), terminal Done }} \
                         rule begin: Start -> Held(5) {{ {field}: {tape} => {tape} + 1 }} \
                         rule finish({input}: Int): Held({payload}) -> Done \
                         {{ {field}: {tape} => {tape} + {input} * 10 + {payload} * 100 }} }}\n"
                    ),
                    expr: format!(
                        "let {payload} = {i}; let t = M{i}::run({{ {field}: 2 }}) \
                         handle {{ Held({tape}) => finish({payload} + {tape}) }}; \
                         t.last.tapes.{field}"
                    ),
                    lib: String::new(),
                    imports: Vec::new(),
                    expected: if input == field {
                        refused("shadowed-tape")
                    } else {
                        finished(format!("int({})", 3 + (i + 5) * 10 + 500))
                    },
                });
            }
        }
    }
    out
}

/// Runs the tests of a program on one leg.
pub type LegRunner<'a> = &'a dyn Fn(CompareLeg, &CoreProgram, &[&TestDecl]) -> Vec<CanonicalOutcome>;

/// [`LegRunner`] that runs the real legs.
#[must_use]
pub fn run_leg(leg: CompareLeg, core: &CoreProgram, tests: &[&TestDecl]) -> Vec<CanonicalOutcome> {
    evaluate_core_leg_batch_with_hooks(leg, core, tests, &BTreeMap::new())
}

/// Compares each of `legs` with the expected outcomes of the accepted `cases`,
/// compiled as one program, and returns one message per mismatch.
pub fn check_legs(cases: &[&FrontendCase], legs: &[CompareLeg], run: LegRunner<'_>) -> Vec<String> {
    let sources = Sources::new(cases.iter().copied());
    let core = match sources.elaborate() {
        Ok(core) => core,
        Err(err) => return vec![format!("joined program was rejected: {err}")],
    };
    let mut failures = Vec::new();
    match LeanBackend.emit(&core) {
        Ok(out) if out.files.iter().all(|f| !f.contents.contains("sorry")) => {}
        Ok(_) => failures.push("Lean output contains `sorry`".to_owned()),
        Err(err) => failures.push(format!("Lean emission failed: {err}")),
    }
    let tests: Vec<_> = core.tests.iter().collect();
    for &leg in legs {
        let got = run(leg, &core, &tests);
        if got.len() != cases.len() {
            failures.push(format!("{leg:?} returned {} of {} outcomes", got.len(), cases.len()));
        }
        for (case, got) in cases.iter().zip(got) {
            if got != case.expected {
                failures.push(format!(
                    "{leg:?} {}: expected {:?}, got {got:?}\n{}{}",
                    case.name, case.expected, case.lib, case.decls
                ));
            }
        }
    }
    failures
}

/// Checks [`check_source_transforms`] on the root module of each case.
#[must_use]
pub fn check_transforms(cases: &[FrontendCase]) -> Vec<String> {
    let mut cache = EvaluationCache::default();
    let mut failures = Vec::new();
    for case in cases {
        let Sources { main, lib } = Sources::new([case]);
        let elaborate = |main: &str| {
            Sources {
                main: main.to_owned(),
                lib: lib.clone(),
            }
            .elaborate()
        };
        let eval = |core: &CoreProgram, test: &TestDecl| {
            let only = core.with_tests(vec![test.clone()]);
            match only {
                Ok(only) => {
                    let (outcome, rules, fns, _) =
                        eval_program_with_grammar_coverage(&only, &BTreeMap::new());
                    Evaluation {
                        outcome: eval_outcome_to_canonical(outcome),
                        coverage: (rules, fns),
                    }
                }
                Err(err) => Evaluation {
                    outcome: CanonicalOutcome::Error {
                        message: err.to_string(),
                    },
                    coverage: Default::default(),
                },
            }
        };
        match check_source_transforms(&main, &mut cache, elaborate, eval) {
            Ok(broken) => failures.extend(broken.iter().map(|f| format!("{}: {f}", case.name))),
            Err(err) => failures.push(format!("{}: {err}", case.name)),
        }
    }
    failures
}

/// Result of [`run_frontend_selftest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrontendReport {
    /// Generated feature programs.
    pub feature_cases: usize,
    /// Binder skeletons.
    pub binder_cases: usize,
    /// Type mutant counts and failures.
    pub type_mutations: TypeMutationReport,
    /// Legs that could not run, with the reason.
    pub not_run: Vec<(CompareLeg, NotRunReason)>,
    /// One message per failed check other than type mutations.
    pub failures: Vec<String>,
}

/// Runs every frontend check on `per_feature` programs per feature and on all binder skeletons.
///
/// The seed comes from `KAYO_FUZZ_SEED`, with [`SEED`] as the default.
#[must_use]
pub fn run_frontend_selftest(per_feature: usize) -> FrontendReport {
    let seed = kayo_process::env_config::fuzz_seed().unwrap_or(SEED);
    let features = feature_cases(seed, per_feature);
    let mut binders = fn_binder_cases();
    binders.extend(rule_binder_cases());

    let mut failures = check_cases(&features, run_case);
    failures.extend(check_cases(&binders, run_case));
    failures.extend(check_transforms(&features));

    let accepted: Vec<_> = features
        .iter()
        .chain(&binders)
        .filter(|c| matches!(c.expected, CanonicalOutcome::Finished { .. }))
        .collect();
    let mut not_run = Vec::new();
    let mut legs = Vec::new();
    for leg in RUST_LEGS.into_iter().chain([CompareLeg::Lean]) {
        match unavailable_reason(leg) {
            Some(reason) => not_run.push((leg, reason)),
            None => legs.push(leg),
        }
    }
    for chunk in accepted.chunks(200) {
        failures.extend(check_legs(chunk, &legs, &run_leg));
    }
    FrontendReport {
        feature_cases: features.len(),
        binder_cases: binders.len(),
        type_mutations: check_type_mutations(&features, Sources::elaborate),
        not_run,
        failures,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn show(failures: &[String]) -> String {
        let shown: Vec<_> = failures.iter().take(8).map(String::as_str).collect();
        format!("{} failures\n{}", failures.len(), shown.join("\n---\n"))
    }

    #[test]
    fn feature_programs_match_their_expected_outcomes() {
        let cases = feature_cases(SEED, 16);
        assert_eq!(cases.len(), 16 * Feature::GENERATED.len());
        let failures = check_cases(&cases, run_case);
        assert!(failures.is_empty(), "{}", show(&failures));
    }

    #[test]
    fn source_transforms_preserve_feature_programs() {
        let failures = check_transforms(&feature_cases(SEED, 4));
        assert!(failures.is_empty(), "{}", show(&failures));
    }

    #[test]
    fn private_items_cannot_be_imported() {
        let mut case = feature_cases(SEED, 1).remove(6);
        assert_eq!(case.feature, Feature::Modules);
        case.lib = case.lib.replace("pub fn", "fn");
        assert_eq!(
            run_case(&case),
            refused("private-import")
        );
    }

    #[test]
    fn typechecker_rejects_every_ill_typed_mutant() {
        let report = check_type_mutations(&feature_cases(SEED, 4), Sources::elaborate);
        assert!(report.failures.is_empty(), "{}", show(&report.failures));
        assert!(report.erased > 0 && report.overwritten > 100 && report.swapped > 0, "{report:?}");
    }

    #[test]
    fn skipped_type_check_is_caught() {
        let cases = feature_cases(SEED, 1);
        let valid = Sources::new([&cases[0]]).elaborate().expect("valid program");
        let report = check_type_mutations(&cases, |s| s.elaborate().or_else(|_| Ok(valid.clone())));
        assert_eq!(report.failures.len(), report.overwritten + report.swapped);
    }

    #[test]
    fn mutants_refused_by_the_parser_do_not_count_as_type_errors() {
        let cases = feature_cases(SEED, 1);
        let report = check_type_mutations(&cases, |_| super::super::elaborate_spec("fn ("));
        assert_eq!(
            report.failures.len(),
            report.erased + report.overwritten + report.swapped
        );
    }

    #[test]
    fn binder_skeletons_match_lexical_scope() {
        let cases = fn_binder_cases();
        assert_eq!(cases.len(), 715, "set partitions of 7 holes into at most 4 blocks");
        let refused = cases
            .iter()
            .filter(|c| matches!(c.expected, CanonicalOutcome::Refused { .. }))
            .count();
        assert!(refused > 100 && cases.len() - refused > 100, "{refused} refused");
        let failures = check_cases(&cases, run_case);
        assert!(failures.is_empty(), "{}", show(&failures));
    }

    #[test]
    fn rule_binder_skeletons_match_lexical_scope() {
        let cases = rule_binder_cases();
        assert_eq!(cases.len(), 60);
        let failures = check_cases(&cases, run_case);
        assert!(failures.is_empty(), "{}", show(&failures));
    }

    #[test]
    fn captured_state_binder_is_caught() {
        let capture = |case: &FrontendCase| {
            let mut captured = case.clone();
            captured.decls = case.decls.replace("__state", "__env");
            run_case(&captured)
        };
        assert!(!check_cases(&fn_binder_cases(), capture).is_empty());
        assert!(!check_cases(&rule_binder_cases(), capture).is_empty());
    }

    #[test]
    fn rust_and_lean_legs_agree_on_generated_programs() {
        let features = feature_cases(SEED, 3);
        let binders = fn_binder_cases();
        let rules = rule_binder_cases();
        let cases: Vec<_> = features
            .iter()
            .chain(binders.iter().step_by(13))
            .chain(rules.iter().step_by(5))
            .filter(|c| matches!(c.expected, CanonicalOutcome::Finished { .. }))
            .collect();
        let legs: Vec<_> = RUST_LEGS
            .into_iter()
            .chain([CompareLeg::Lean])
            .filter(|leg| unavailable_reason(*leg).is_none())
            .collect();
        let failures = check_legs(&cases, &legs, &run_leg);
        assert!(failures.is_empty(), "{}", show(&failures));
    }

    #[test]
    fn lean_divergence_and_missing_outcomes_are_caught() {
        let cases = feature_cases(SEED, 1);
        let refs: Vec<_> = cases.iter().collect();
        let legs = [CompareLeg::CoreEval, CompareLeg::Lean];
        let run = |wrong: bool| {
            move |leg, core: &CoreProgram, tests: &[&TestDecl]| {
                let mut out = run_leg(CompareLeg::CoreEval, core, tests);
                if leg == CompareLeg::Lean {
                    if wrong {
                        out[0] = finished("int(-1)");
                    } else {
                        out.pop();
                    }
                }
                out
            }
        };
        let diverged = check_legs(&refs, &legs, &run(true));
        assert_eq!(diverged.len(), 1);
        assert!(diverged[0].starts_with("Lean t0"), "{diverged:?}");
        assert_eq!(check_legs(&refs, &legs, &run(false)), ["Lean returned 7 of 8 outcomes"]);
    }
}

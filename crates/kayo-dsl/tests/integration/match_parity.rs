//! `check.rs` vs self-hosted `check.kayo` match exhaustiveness and usefulness parity tests.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use kayo_dsl::lang::ast::{Expr, Program, TopItem};
use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, evaluate_leg};
use kayo_dsl::lang::core_eval::{EvalOutcome, Val, eval_fn_with_coverage};
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::cst::parse_ast_with_spans;
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::project::load_project;
use kayo_dsl::lang::usefulness::{EnumSigs, analyze_match};

const DECLS: &str = "enum Color { Red, Green, Blue }
enum Op { Push(Color), Pop, Dup(Bool, Bool), Set { on: Bool, to: Color } }
struct Point { x: Bool, y: Option<Bool> }
";

#[derive(Debug, Clone, PartialEq, Eq)]
struct Coverage {
    exhaustive: bool,
    redundant: Vec<usize>,
}

struct Rust {
    coverage: Coverage,
    witness: Option<String>,
}

/// Coverage of the `match` that is the body of each `fn`, by the Rust checker.
fn rust_coverage(src: &str) -> Vec<Rust> {
    let program: Program = parse_program(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let mut sigs = EnumSigs::new();
    for item in &program.items {
        if let TopItem::Enum(e) = item {
            let variants = e.variants.iter().map(|v| v.name.clone()).collect();
            sigs.insert(e.name.clone(), variants);
        }
    }
    let mut out = Vec::new();
    for item in &program.items {
        if let TopItem::Fn(f) = item {
            let Expr::Match { arms, .. } = &f.body else {
                panic!("`{}` is not a match", f.name);
            };
            let cov = analyze_match(arms, &sigs);
            assert_eq!(cov.exhaustive, cov.witness.is_none(), "{src}");
            out.push(Rust {
                coverage: Coverage {
                    exhaustive: cov.exhaustive,
                    redundant: cov.redundant_arms,
                },
                witness: cov.witness,
            });
        }
    }
    out
}

struct SelfHosted {
    core: CoreProgram,
}

impl SelfHosted {
    fn load() -> Self {
        let toml = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/spec/kayo.toml");
        Self {
            core: load_project(&toml).expect("load the self-hosted spec").core,
        }
    }

    fn call(&self, name: &str, args: Vec<Val>) -> Val {
        let suffix = format!("::{name}");
        let f = self
            .core
            .fns
            .iter()
            .map(|f| f.name.as_str())
            .find(|n| *n == name || n.ends_with(&suffix))
            .unwrap_or(name);
        match eval_fn_with_coverage(&self.core, f, args, &BTreeMap::new()).0 {
            EvalOutcome::Finished(v) => v,
            other => panic!("{name}: {other:?}"),
        }
    }

    /// Coverage of the `match` that is the body of each `fn`, by `usefulness.kayo`.
    fn coverage(&self, src: &str) -> Vec<Coverage> {
        let program = parse_ast_with_spans(&self.core.grammars[0], src)
            .unwrap_or_else(|| panic!("the self-hosted parser refused:\n{src}"))
            .ast;
        let items = &fields(&program, "Program")[0];
        let env = self.call("verify_env", vec![items.clone()]);
        let Val::List(items) = items else {
            panic!("items: {items:?}");
        };
        items
            .iter()
            .filter_map(|item| match item {
                Val::Ctor(cv) if cv.variant == "Fn" => Some(&cv.args[0]),
                _ => None,
            })
            .map(|decl| {
                let body = &fields(&fields(decl, "Fn")[6], "Tail")[0];
                self.match_coverage(&fields(body, "Match")[1], &env)
            })
            .collect()
    }

    /// An arm is redundant when none of its rows is useful after the unguarded rows before it.
    fn match_coverage(&self, arms: &Val, env: &Val) -> Coverage {
        let arms: Vec<Val> = list(arms)
            .iter()
            .map(|arm| {
                let [pat, guard, _] = fields(arm, "Arm") else {
                    panic!("arm: {arm:?}");
                };
                pair(pat.clone(), Val::Bool(*guard != Val::None))
            })
            .collect();
        let mut unguarded = Vec::new();
        let mut redundant = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            let rows = self.call("arms_rows", vec![Val::List(vec![arm.clone()].into())]);
            let prior = Val::List(unguarded.clone().into());
            let mut useful = false;
            for row in list(&rows) {
                let Val::Tuple(pats, guarded) = row else {
                    panic!("row: {row:?}");
                };
                let args = vec![prior.clone(), (**pats).clone(), env.clone()];
                useful |= boolean(&self.call("match_useful", args));
                if !boolean(guarded) {
                    unguarded.push(row.clone());
                }
            }
            if !useful {
                redundant.push(i);
            }
        }
        let exhaustive = self.call("covers", vec![env.clone(), Val::List(arms.into())]);
        Coverage {
            exhaustive: boolean(&exhaustive),
            redundant,
        }
    }

    /// `ok` or the static refusal code of a whole program.
    fn check(&self, src: &str) -> String {
        match self.call("check_kayo_source", vec![Val::str(src)]) {
            Val::Ok(v) | Val::Err(v) => match *v {
                Val::Str(s) => s.to_string(),
                other => panic!("{other:?}"),
            },
            other => panic!("{other:?}"),
        }
    }
}

fn fields<'v>(v: &'v Val, variant: &str) -> &'v [Val] {
    match v {
        Val::Ctor(cv) if cv.variant == variant => &cv.args,
        other => panic!("expected {variant}, got {other:?}"),
    }
}

fn list(v: &Val) -> &[Val] {
    match v {
        Val::List(items) => items,
        other => panic!("list: {other:?}"),
    }
}

fn boolean(v: &Val) -> bool {
    match v {
        Val::Bool(b) => *b,
        other => panic!("bool: {other:?}"),
    }
}

fn pair(a: Val, b: Val) -> Val {
    Val::Tuple(Box::new(a), Box::new(b))
}

/// `ok` or the static refusal code of a whole program, by the Rust checker.
fn rust_check(src: &str) -> String {
    match elaborate_spec(src) {
        Ok(_) => "ok".to_owned(),
        Err(e) => e.refusal_code().unwrap_or("parse-error").to_owned(),
    }
}

/// A subject type and the arm patterns that match it.
#[derive(Debug, Clone)]
struct Case {
    ty: String,
    pats: Vec<String>,
}

impl Case {
    fn new(ty: &str, pats: &[&str]) -> Self {
        Self {
            ty: ty.to_owned(),
            pats: pats.iter().map(|p| (*p).to_owned()).collect(),
        }
    }
}

fn source(cases: &[Case]) -> String {
    let mut src = DECLS.to_owned();
    for (i, c) in cases.iter().enumerate() {
        let _ = write!(src, "fn f{i}(v: {}) -> U8 {{ match v {{ ", c.ty);
        for (k, p) in c.pats.iter().enumerate() {
            let _ = write!(src, "{p} => {}, ", k % 200);
        }
        src.push_str("} }\n");
    }
    src
}

/// Descriptions of the cases on which the two results differ.
fn disagreements(cases: &[Case], rust: &[Rust], hosted: &[Coverage]) -> Vec<String> {
    assert_eq!((rust.len(), hosted.len()), (cases.len(), cases.len()));
    cases
        .iter()
        .zip(rust.iter().zip(hosted))
        .filter(|(_, (r, h))| r.coverage != **h)
        .map(|(c, (r, h))| format!("{c:?}: check.rs {:?}, check.kayo {h:?}", r.coverage))
        .collect()
}

/// Requires equal coverage, then adds each missing witness as a new last arm and repeats.
///
/// Both checkers must find the added arm useful, so a witness that is already covered fails.
/// Returns the number of witnesses added.
fn assert_parity_until_exhaustive(spec: &SelfHosted, cases: &[Case]) -> usize {
    let mut open = cases.to_vec();
    let mut added = 0;
    for _ in 0..64 {
        let src = source(&open);
        let (rust, hosted) = (rust_coverage(&src), spec.coverage(&src));
        let diff = disagreements(&open, &rust, &hosted);
        assert!(diff.is_empty(), "{}", diff.join("\n"));
        open = open
            .into_iter()
            .zip(rust)
            .filter_map(|(mut c, r)| {
                c.pats.push(r.witness?);
                Some(c)
            })
            .collect();
        if open.is_empty() {
            return added;
        }
        added += open.len();
        let src = source(&open);
        for (c, r) in open.iter().zip(rust_coverage(&src)) {
            let last = c.pats.len() - 1;
            assert!(!r.coverage.redundant.contains(&last), "covered witness: {c:?}");
        }
    }
    panic!("witnesses did not make every match exhaustive: {open:?}");
}

fn assert_program_parity(spec: &SelfHosted, cases: &[Case]) -> BTreeMap<String, usize> {
    let mut seen = BTreeMap::new();
    let codes: Vec<(String, String, String)> = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for chunk in cases.chunks(cases.len().div_ceil(4).max(1)) {
            workers.push(scope.spawn(move || {
                chunk
                    .iter()
                    .map(|c| {
                        let src = source(std::slice::from_ref(c));
                        (rust_check(&src), spec.check(&src), src)
                    })
                    .collect::<Vec<_>>()
            }));
        }
        workers
            .into_iter()
            .flat_map(|w| w.join().expect("checker worker"))
            .collect()
    });
    for (rust, hosted, src) in codes {
        assert_eq!(rust, hosted, "{src}");
        *seen.entry(rust).or_default() += 1;
    }
    seen
}

/// `(subject type, arms, exhaustive, redundant arms)`.
type Pinned = (&'static str, &'static [&'static str], bool, &'static [usize]);

const PINNED: [Pinned; 34] = [
    ("Color", &["Color::Red", "Color::Green", "Color::Blue"], true, &[]),
    ("Color", &["Color::Red", "Color::Blue"], false, &[]),
    ("Color", &["Color::Red", "Color::Red", "_"], true, &[1]),
    ("Color", &["_", "Color::Red"], true, &[1]),
    ("Color", &["Color::Red | Color::Green", "Color::Green", "Color::Blue"], true, &[1]),
    ("Color", &["Color::Red | Color::Green", "Color::Green | Color::Blue"], true, &[]),
    ("Op", &["Op::Push(Color::Red)", "Op::Pop", "Op::Dup(_, _)", "Op::Set { .. }"], false, &[]),
    ("Op", &["Op::Push(_)", "Op::Pop", "Op::Dup(true, _)", "Op::Dup(_, false)", "Op::Set { .. }"], false, &[]),
    ("Op", &["Op::Set { on: true, .. }", "Op::Set { to: Color::Red, .. }", "Op::Push(_) | Op::Pop | Op::Dup(_, _)"], false, &[]),
    ("Op", &["Op::Set { on: true, .. }", "Op::Set { on: false, .. }", "Op::Set { to: Color::Red, .. }", "_"], true, &[2]),
    ("Option<Op>", &["Option::None", "Option::Some(Op::Pop)", "Option::Some(Op::Push(c))"], false, &[]),
    ("Option<Option<Bool>>", &["Option::Some(Option::Some(_))", "Option::None", "Option::Some(Option::None)"], true, &[]),
    ("Result<Color, Bool>", &["Result::Ok(Color::Red)", "Result::Err(true)", "Result::Ok(_)"], false, &[]),
    ("Result<Color, Bool>", &["Result::Ok(x)", "Result::Ok(Color::Red)", "Result::Err(_)"], true, &[1]),
    ("(Bool, Bool)", &["(true, _)", "(_, true)", "(false, false)"], true, &[]),
    ("(Bool, Bool)", &["(true, _)", "(_, true)", "(true, true)"], false, &[2]),
    ("(Bool, Bool, Color)", &["(true, _, _)", "(_, true, _)", "(_, _, Color::Red)"], false, &[]),
    ("(Bool, (Color, Bool))", &["(true, _)", "(false, (_, true))", "(false, (Color::Red | Color::Green, _))"], false, &[]),
    ("Point", &["Point { x: true, .. }", "Point { y: Option::None, .. }", "Point { x: false, y: Option::Some(_) }"], true, &[]),
    ("Point", &["Point { x: true, .. }", "Point { y: Option::None, .. }"], false, &[]),
    ("List<Bool>", &["[]", "[_]", "[_, _, ..]"], true, &[]),
    ("List<Bool>", &["[]", "[true, ..]", "[_, true, ..]"], false, &[]),
    ("List<Bool>", &["_", "[]"], true, &[1]),
    ("U8", &["0", "1", "0"], false, &[2]),
    ("U8", &["255", "0xff", "_"], true, &[1]),
    ("I64", &["-1", "_"], true, &[]),
    ("I64", &["-0x10", "-16", "0", "-0", "_"], true, &[1, 3]),
    ("F64", &["-1.5", "1.5", "-1.5", "_"], true, &[2]),
    ("Str", &["\"a\"", "\"b\"", "\"a\"", "_"], true, &[2]),
    ("Color", &["c @ Color::Red", "Color::Red", "c @ _"], true, &[1]),
    ("(Bool, Bool)", &["(x, x)"], false, &[]),
    ("(Bool, Bool)", &["(x, x)", "(x, x)", "(x, y)", "(true, true)"], true, &[3]),
    ("U8", &["bits![a:4, b:4]"], false, &[]),
    ("U8", &["bits![a:4, b:4]", "0", "_", "bits![1:4, b:4]"], true, &[3]),
];

#[test]
fn pinned_matches_have_equal_coverage_and_refusals() {
    let spec = SelfHosted::load();
    let cases: Vec<Case> = PINNED.iter().map(|(ty, pats, ..)| Case::new(ty, pats)).collect();
    let src = source(&cases);
    let (rust, hosted) = (rust_coverage(&src), spec.coverage(&src));
    for (((_, _, exhaustive, redundant), c), (r, h)) in
        PINNED.iter().zip(&cases).zip(rust.iter().zip(&hosted))
    {
        let want = Coverage {
            exhaustive: *exhaustive,
            redundant: redundant.to_vec(),
        };
        assert_eq!(r.coverage, want, "check.rs: {c:?}");
        assert_eq!(*h, want, "check.kayo: {c:?}");
    }
    assert!(assert_parity_until_exhaustive(&spec, &cases) > 0);
    let open = PINNED.iter().filter(|p| !p.2).count();
    assert_eq!(
        assert_program_parity(&spec, &cases),
        BTreeMap::from([
            ("non-exhaustive-match".to_owned(), open),
            ("ok".to_owned(), cases.len() - open),
        ])
    );
}

const SEED: u64 = 0x5eed_0015_000a;
const GENERATED: usize = 320;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((self.0 >> 33) % n as u64).expect("small")
    }
}

#[derive(Clone, Copy)]
enum Ty {
    Bool,
    Color,
    Op,
    Point,
    OptionBool,
    ResultColorBool,
    ListBool,
    Pair,
    Nested,
}

impl Ty {
    const ALL: [Self; 9] = [
        Self::Bool,
        Self::Color,
        Self::Op,
        Self::Point,
        Self::OptionBool,
        Self::ResultColorBool,
        Self::ListBool,
        Self::Pair,
        Self::Nested,
    ];

    const fn name(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Color => "Color",
            Self::Op => "Op",
            Self::Point => "Point",
            Self::OptionBool => "Option<Bool>",
            Self::ResultColorBool => "Result<Color, Bool>",
            Self::ListBool => "List<Bool>",
            Self::Pair => "(Bool, Bool)",
            Self::Nested => "(Op, Option<Bool>, Color)",
        }
    }

    fn pattern(self, rng: &mut Rng) -> String {
        match rng.below(8) {
            0 => return "_".to_owned(),
            1 => return format!("({} | {})", self.shape(rng), self.shape(rng)),
            _ => {}
        }
        self.shape(rng)
    }

    fn shape(self, rng: &mut Rng) -> String {
        let bool_ = |rng: &mut Rng| Self::Bool.pattern(rng);
        match self {
            Self::Bool => ["true", "false"][rng.below(2)].to_owned(),
            Self::Color => ["Color::Red", "Color::Green", "Color::Blue"][rng.below(3)].to_owned(),
            Self::Op => match rng.below(4) {
                0 => format!("Op::Push({})", Self::Color.pattern(rng)),
                1 => "Op::Pop".to_owned(),
                2 => format!("Op::Dup({}, {})", bool_(rng), bool_(rng)),
                _ => format!("Op::Set {{ to: {}, .. }}", Self::Color.pattern(rng)),
            },
            Self::Point => match rng.below(2) {
                0 => format!("Point {{ x: {}, .. }}", bool_(rng)),
                _ => format!(
                    "Point {{ y: {}, x: {} }}",
                    Self::OptionBool.pattern(rng),
                    bool_(rng)
                ),
            },
            Self::OptionBool => match rng.below(3) {
                0 => "Option::None".to_owned(),
                _ => format!("Option::Some({})", bool_(rng)),
            },
            Self::ResultColorBool => match rng.below(2) {
                0 => format!("Result::Ok({})", Self::Color.pattern(rng)),
                _ => format!("Result::Err({})", bool_(rng)),
            },
            Self::ListBool => match rng.below(4) {
                0 => "[]".to_owned(),
                1 => format!("[{}]", bool_(rng)),
                2 => format!("[{}, ..]", bool_(rng)),
                _ => format!("[{}, {}, ..]", bool_(rng), bool_(rng)),
            },
            Self::Pair => format!("({}, {})", bool_(rng), bool_(rng)),
            Self::Nested => format!(
                "({}, {}, {})",
                Self::Op.pattern(rng),
                Self::OptionBool.pattern(rng),
                Self::Color.pattern(rng)
            ),
        }
    }
}

fn generated() -> Vec<Case> {
    let mut rng = Rng(SEED);
    (0..GENERATED)
        .map(|i| {
            let ty = Ty::ALL[i % Ty::ALL.len()];
            let pats = (0..=rng.below(6))
                .map(|_| {
                    if matches!(ty, Ty::Pair) && rng.below(4) == 0 {
                        "(x, x)".to_owned()
                    } else {
                        ty.pattern(&mut rng)
                    }
                })
                .collect();
            Case {
                ty: ty.name().to_owned(),
                pats,
            }
        })
        .collect()
}

#[test]
fn generated_matches_have_equal_coverage() {
    let spec = SelfHosted::load();
    let cases = generated();
    let src = source(&cases);
    let rust = rust_coverage(&src);
    let open = rust.iter().filter(|r| !r.coverage.exhaustive).count();
    let redundant = rust.iter().filter(|r| !r.coverage.redundant.is_empty()).count();
    assert!(
        open >= 40 && cases.len() - open >= 40 && redundant >= 40,
        "seed {SEED}: {open} open, {redundant} with a redundant arm"
    );
    assert!(assert_parity_until_exhaustive(&spec, &cases) >= open);
}

#[test]
fn generated_programs_have_equal_refusals() {
    let seen = assert_program_parity(&SelfHosted::load(), &generated());
    assert_eq!(seen.keys().collect::<Vec<_>>(), ["non-exhaustive-match", "ok"]);
}

#[test]
fn a_changed_arm_is_a_disagreement() {
    let spec = SelfHosted::load();
    let full = [Case::new("Color", &["Color::Red", "Color::Green", "Color::Blue"])];
    let rust = rust_coverage(&source(&full));
    let unchanged = spec.coverage(&source(&full));
    assert!(disagreements(&full, &rust, &unchanged).is_empty());
    for pats in [
        ["Color::Red", "Color::Green", "Color::Green"],
        ["Color::Red", "_", "Color::Blue"],
        ["Color::Red", "Color::Green", "Color::Red"],
    ] {
        let hosted = spec.coverage(&source(&[Case::new("Color", &pats)]));
        assert_eq!(disagreements(&full, &rust, &hosted).len(), 1, "{pats:?}");
    }
}

#[test]
fn a_where_guard_never_covers_a_value_in_the_self_hosted_checker() {
    let spec = SelfHosted::load();
    for (pats, exhaustive, redundant) in [
        (vec!["true where { true }", "false"], false, vec![]),
        (vec!["true where { true }", "true", "false"], true, vec![]),
        (vec!["_ where { true }", "_"], true, vec![]),
        (vec!["true", "true where { true }", "false"], true, vec![1]),
    ] {
        let src = source(&[Case::new("Bool", &pats)]);
        let want = Coverage {
            exhaustive,
            redundant,
        };
        assert_eq!(spec.coverage(&src), [want], "{src}");
    }
}

/// Patterns that one parser accepts and the other refuses, so match parity cannot hold.
///
/// `syntax.kayo` parses `where` guards on match arms and `..` at any position of a list pattern.
/// The Rust parser has no match guards, and accepts `..` only after at least one element and last.
///
/// Remove an entry when the parsers agree on it.
#[test]
fn known_parser_differences_are_unchanged() {
    let spec = SelfHosted::load();
    for (ty, pats, rust, hosted) in [
        ("Bool", ["true where { true }", "_"], "parse-error", "ok"),
        ("List<Bool>", ["[a, .., b]", "_"], "parse-error", "ok"),
        ("List<Bool>", ["[..]", "[]"], "parse-error", "ok"),
    ] {
        let src = source(&[Case::new(ty, &pats)]);
        assert_eq!((rust_check(&src).as_str(), spec.check(&src).as_str()), (rust, hosted), "{src}");
    }
}

/// `(where block, expression written to `n`, result of both checkers, final `n`)`.
type RuleWhere = (&'static str, &'static str, &'static str, &'static str);

const RULE_WHERE: [RuleWhere; 24] = [
    ("x", "x", "ok", "int(3)"),
    ("x;", "x", "ok", "int(3)"),
    ("x; requires x > 0;", "x", "ok", "int(3)"),
    ("requires x > 0; x", "x", "ok", "int(3)"),
    ("x requires x > 0;", "x", "parse-error", ""),
    ("x let y = x;", "x", "parse-error", ""),
    ("x discard(x);", "x", "parse-error", ""),
    ("x; x", "x", "parse-error", ""),
    ("assert(x > 0); x", "x", "parse-error", ""),
    ("assert(x > 0); assert(x > 1); x", "x", "parse-error", ""),
    ("assert(x > 0); let y = x; y", "x", "parse-error", ""),
    ("assert(x > 0) x", "x", "parse-error", ""),
    ("requires x > 0; assert(x > 0); x", "x", "parse-error", ""),
    ("{ assert(x > 0); x }", "x", "ok", "int(3)"),
    ("assert(x > 0);", "x", "type-mismatch", ""),
    ("assert(x > 0)", "x", "type-mismatch", ""),
    ("let y: U8 = x; y", "y", "ok", "int(3)"),
    ("let y: U8 = 7; y", "y", "ok", "int(7)"),
    ("let y: Int = 7; x", "if y == 7 { 7 } else { 0 }", "ok", "int(7)"),
    ("let (a, b): (U8, Int) = (x, 300); requires b > 299; a", "a", "ok", "int(3)"),
    ("let y: Option<U8> = Option::None; x", "match y { Option::Some(v) => v, Option::None => 9 }", "ok", "int(9)"),
    ("let x: U8 = x + 1; x", "x", "ok", "int(4)"),
    ("let y: Bool = x; x", "x", "type-mismatch", ""),
    ("let y: U8 = 300; x", "x", "type-mismatch", ""),
];

#[test]
fn rule_where_blocks_parse_check_and_evaluate_equally() {
    let spec = SelfHosted::load();
    let mut diff = Vec::new();
    for (block, out, code, value) in RULE_WHERE {
        let src = format!(
            "machine M {{ tapes {{ n: U8 }} rule go() -> U8 {{ n: x => {out} }} where {{ {block} }} }} \
             test t {{ M::init({{ n: 3 }}).go().last.tapes.n }}"
        );
        let (rust, hosted) = (rust_check(&src), spec.check(&src));
        if (rust.as_str(), hosted.as_str()) != (code, code) {
            diff.push(format!("{block}: want {code}, check.rs {rust}, check.kayo {hosted}"));
            continue;
        }
        if code == "ok" {
            let want = Val::Ok(Box::new(Val::str(value)));
            let hosted = spec.call("eval_kayo_source", vec![Val::str(src.clone())]);
            let core = evaluate_leg(CompareLeg::CoreEval, &src);
            let finished = CanonicalOutcome::Finished {
                value: value.to_owned(),
            };
            if core != finished || hosted != want {
                diff.push(format!("{block}: want {value}, core_eval {core:?}, eval.kayo {hosted:?}"));
            }
        }
    }
    assert!(diff.is_empty(), "{}", diff.join("\n"));
}

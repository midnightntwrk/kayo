#![forbid(unsafe_code)]
//! Regression cases for symbolic lowering, static checking and arithmetic proofs.

use kayo_dsl::lang::{
    LangError,
    backend::symbolic::{
        KoreProfile,
        decode::{Decoded, decode_final},
        emit_kore,
    },
    check::check_and_elaborate,
    compare::{CanonicalOutcome, CompareLeg, RefusalPhase, evaluate_leg, resolve_kore_lean_binary},
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage},
    core_ir::CoreProgram,
    elaborate_spec, eval_spec, load_program_with_overrides,
    project::load_project,
    prove::{LawProofStatus, prove_core_laws_with_z3, z3_available},
};
use std::{collections::BTreeMap, path::Path, sync::OnceLock};

fn spec() -> &'static CoreProgram {
    static SPEC: OnceLock<CoreProgram> = OnceLock::new();
    SPEC.get_or_init(|| {
        load_project(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-lang/spec/kayo.toml"),
        )
        .expect("load spec")
        .core
    })
}

fn self_check(name: &str, arg: Val) -> Option<String> {
    match eval_fn_with_coverage(spec(), name, vec![arg], &BTreeMap::new()).0 {
        EvalOutcome::Finished(Val::Ok(_)) => None,
        EvalOutcome::Finished(Val::Err(v)) => match *v {
            Val::Str(code) => Some(code),
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

fn refusal(result: Result<CoreProgram, LangError>) -> Option<&'static str> {
    match result {
        Ok(_) => None,
        Err(LangError::Refusal { code, .. }) => Some(code),
        Err(e) => panic!("{e}"),
    }
}

fn both_check(src: &str, expected: Option<&str>) {
    let got = self_check("check_kayo_source", Val::Str(src.into()));
    assert_eq!(
        (refusal(elaborate_spec(src)), got.as_deref()),
        (expected, expected),
        "{src}"
    );
}

fn both_run(src: &str, expected: &CanonicalOutcome) {
    assert_eq!(&evaluate_leg(CompareLeg::CoreEval, src), expected);
    let sym = evaluate_leg(CompareLeg::Symbolic, src);
    if resolve_kore_lean_binary().is_some() {
        assert_eq!(&evaluate_leg(CompareLeg::KoreLean, src), expected);
    }
    assert_eq!(&sym, expected);
}

#[test]
fn false_identity_cannot_rewrite_calls() {
    let src = "fn identity(x: Int) -> Int { x } law false_identity: forall x: Int. identity(x) == 0; test witness { identity(7) }";
    both_run(
        src,
        &CanonicalOutcome::Finished {
            value: "int(7)".into(),
        },
    );
    let core = elaborate_spec(src).expect("elaborate fixture");
    for profile in [KoreProfile::Default, KoreProfile::StrictExpression] {
        assert!(
            !emit_kore(&core, profile)
                .expect("emit KORE")
                .contains("simplification{}()")
        );
    }
}

#[test]
fn duplicate_record_pattern() {
    both_check(
        "struct S { b: Bool } fn f(s: S) -> Int { match s { S { b: _, b: true } => 1 } }",
        Some("duplicate-pattern-field"),
    );
}

#[test]
fn duplicate_variant_pattern() {
    both_check(
        "enum E { A { b: Bool } } fn f(e: E) -> Int { match e { E::A { b, b: true } => 1 } }",
        Some("duplicate-pattern-field"),
    );
}

#[test]
fn nested_or_binders() {
    both_check(
        "test t { match (true, false) { (x | _, x) => 1 } }",
        Some("or-pat-binder-mismatch"),
    );
}

#[test]
fn mixed_record_heads() {
    both_check(
        "struct S { b: Bool } fn f(s: S) -> Int { match s { S { b: true } => 1, { b: false } => 2 } }",
        None,
    );
}

#[test]
fn duplicate_enum_variant() {
    both_check("enum E { A, A(Bool) }", Some("duplicate-enum-variant"));
}

fn refuted(src: &str) {
    if z3_available() {
        let report = prove_core_laws_with_z3(&elaborate_spec(src).expect("elaborate fixture"))
            .expect("run Z3");
        assert_eq!(report.laws[0].status, LawProofStatus::Refuted, "{src}");
    }
}

#[test]
fn rem_zero() {
    refuted("law rem_zero: forall b: U8. (b == 0) ==> ((0 - 1) % b == 0 - 1);");
}

#[test]
fn i64_div_min() {
    refuted(
        "law i64_div_min: forall a: I64, b: I64. (a == -9223372036854775808 && b == -1) ==> (a / b > 0);",
    );
}

#[test]
fn bounded_and_widened_arithmetic_is_provable() {
    if !z3_available() {
        return;
    }
    let src = "
        fn sum_int(a: Int, b: Int) -> Int { a + b }
        fn euclid_mod(n: Int, m: Int) -> Int { if m == 0 { n } else { n % m } }
        law wide_sum: forall a: U64, b: U64. euclid_mod(sum_int(U64::to_int(a), U64::to_int(b)), 18446744073709551616) == U64::to_int(U64::wrapping_add(a, b));
        law safe_inc: forall x: U8. x < 255 ==> x + 1 > x;
        law rem_bound: forall a: U8, b: U8. b > 0 ==> (a % b < b);
        law safe_div: forall n: I64. n >= 0 ==> (n / -1 <= 0);
        test witness { wide_sum(18446744073709551615, 1) }";
    let report =
        prove_core_laws_with_z3(&elaborate_spec(src).expect("elaborate laws")).expect("run Z3");
    assert_eq!(report.proved, 4, "{:?}", report.laws);
    assert_eq!(
        eval_spec(src).expect("evaluate sum"),
        EvalOutcome::Finished(Val::Bool(true))
    );
}

#[test]
fn addition_is_total_beyond_host_range() {
    let src = format!(
        "law comm: forall x: Int, y: Int. x + y == y + x; test t {{ comm({},1) }}",
        i128::MAX
    );
    assert_eq!(
        eval_spec(&src).expect("evaluate addition"),
        EvalOutcome::Finished(Val::Bool(true))
    );
    if z3_available() {
        assert_eq!(
            prove_core_laws_with_z3(&elaborate_spec(&src).expect("addition"))
                .expect("Z3")
                .proved,
            1
        );
    }
}

fn wide_call(kind: &str) {
    let params = (0..12)
        .map(|i| format!("x{i}: Int"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        "fn inc(x: U8) -> U8 {{ x + 1 }} {kind} wide({params}) -> Int {{ 42 }} test t {{ wide(1,2,3,4,5,6,7,8,9,10,11,U8::to_int(inc(255))) }}"
    );
    both_run(
        &src,
        &CanonicalOutcome::Refused {
            phase: RefusalPhase::Runtime,
            code: "int-overflow".into(),
        },
    );
}

#[test]
fn wide_fn() {
    wide_call("fn");
}
#[test]
fn wide_query() {
    wide_call("query");
}

#[test]
fn wide_machine_call() {
    let params = (0..12)
        .map(|i| format!("x{i}: Int"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        "fn inc(x: U8) -> U8 {{ x + 1 }} machine M {{ tapes {{ x: U8 }} rule wide({params}) {{ x: _ => 42, }} }} test t {{ M::init({{ x: 1 }}).wide(1,2,3,4,5,6,7,8,9,10,11,U8::to_int(inc(255))).last.tapes.x }}"
    );
    both_run(
        &src,
        &CanonicalOutcome::Refused {
            phase: RefusalPhase::Runtime,
            code: "int-overflow".into(),
        },
    );
}

#[test]
fn round2_duplicate_diff() {
    let src = "machine M { tapes { x: U8 } rule r { x: _ => 1, x: _ => 2, } }";
    both_check(src, Some("duplicate-tape-diff"));
}

#[test]
fn invalid_sealed_diff() {
    let mut core = elaborate_spec("machine M { tapes { x: U8 } rule r { x: _ => 1, } }")
        .expect("seal machine");
    let diffs = &mut core.machines[0].rules[0].diffs;
    diffs.push(diffs[0].clone());
    assert!(emit_kore(&core, KoreProfile::Default).is_err());
}

fn check_modules(lib: &str, main: &str, expected: Option<&str>) {
    let files = BTreeMap::from([
        ("main.kayo".into(), main.into()),
        ("lib.kayo".into(), lib.into()),
    ]);
    let rust = refusal(
        load_program_with_overrides(Path::new("main.kayo"), &files)
            .and_then(|p| check_and_elaborate(&p)),
    );
    let modules = [("lib", lib), ("main", main)]
        .into_iter()
        .map(|(name, src)| {
            Val::Tuple(
                Box::new(Val::Str(name.into())),
                Box::new(Val::Str(src.into())),
            )
        })
        .collect();
    let kayo = self_check("check_kayo_modules", Val::List(modules));
    assert_eq!((rust, kayo.as_deref()), (expected, expected), "{main}");
}

#[test]
fn private_references() {
    let lib = "pub fn visible() -> Int { hidden() } fn hidden() -> Int { 2 } const SECRET: Int = 3; struct S { b: Bool } enum E { A }";
    check_modules(lib, "import lib::{visible}; test t { visible() }", None);
    for body in ["hidden()", "SECRET", "new S { b: true }", "E::A"] {
        check_modules(
            lib,
            &format!("import lib::{{visible}}; test t {{ {body} }}"),
            Some("private-import"),
        );
    }
    check_modules(
        lib,
        "import lib::{visible}; fn f(s: S) -> Int { 1 }",
        Some("private-import"),
    );
    check_modules(
        lib,
        "import lib::{visible}; fn f(SECRET: Int) -> Int { SECRET }",
        None,
    );
    check_modules(
        lib,
        "import lib::{visible}; fn f() -> Int { hidden() }",
        Some("private-import"),
    );
    check_modules(
        "fn visible() -> Int { hidden() } fn hidden() -> Int { 2 }",
        "import lib::{visible}; test t { hidden() }",
        None,
    );
}

#[test]
fn neg_min() {
    let src = format!("test t {{ -(0 - {} - 1) }}", i128::MAX);
    all_evaluators(&src, Ok("int(170141183460469231731687303715884105728)"));
}

#[test]
fn invalid_sorts() {
    for term in [
        r#"LblVBool{}(\dv{SortString{}}("true"))"#,
        r#"LblVStr{}(\dv{SortInt{}}("1"))"#,
        r#"LblVInt{}(\dv{SortString{}}("0"),\dv{SortInt{}}("1"))"#,
        r#"LblVU256{}(\dv{SortString{}}("1"))"#,
        r#"LblAbr{}(LblRefused{}(\dv{SortBool{}}("true")))"#,
    ] {
        assert!(
            matches!(
                decode_final(&kayo_kore::parse_pattern(term).expect("parse KORE")),
                Decoded::Malformed(_)
            ),
            "{term}"
        );
    }
}

#[test]
fn invalid_ranges() {
    for (w, n) in [
        (0, 256_i128),
        (1, -1),
        (2, 1 << 32),
        (3, 1 << 64),
        (4, 1 << 63),
        (4, -(1 << 63) - 1),
    ] {
        let term = format!(r#"LblVInt{{}}(\dv{{SortInt{{}}}}("{w}"),\dv{{SortInt{{}}}}("{n}"))"#);
        assert!(
            matches!(
                decode_final(&kayo_kore::parse_pattern(&term).expect("parse KORE")),
                Decoded::Malformed(_)
            ),
            "{term}"
        );
    }
}

#[test]
fn spec_wrapping_witness() {
    let src = "fn euclid_mod(n: Int, m: Int) -> Int { if m == 0 { n } else { ((n % m) + m) % m } }
    law kayo_mask_matches_wrapping_u64: forall a: U64, b: U64 . euclid_mod(U64::to_int(a + b), 18446744073709551616) == U64::to_int(U64::wrapping_add(a, b));
    test witness { kayo_mask_matches_wrapping_u64(18446744073709551615,1) }";
    assert_eq!(
        eval_spec(src).expect("evaluate law"),
        EvalOutcome::Refused("int-overflow".into())
    );
    refuted(src);
}

#[test]
fn round2_step_law_scopes() {
    if !z3_available() {
        return;
    }
    for (binding, predicate) in [
        (
            "let v = { let y: U8 = U64::to_u8(256); U8::to_int(y) };",
            "t.tapes.x == 256",
        ),
        ("let v = 2;", "t.tapes.x == v"),
        ("let v = old;", "t.tapes.x == old"),
    ] {
        let src = format!(
            "const v: Int = 5; const old: Int = 6;
            machine M {{ tapes {{ x: Int }} rule set() {{ x: old => v }} where {{ {binding} }} }}
            law bad: forall [s, t] in M::steps. {predicate};
            test witness {{ bad(M::init({{x: 1}}).set()) }}"
        );
        assert_eq!(
            eval_spec(&src).expect("witness"),
            EvalOutcome::Finished(Val::Bool(false))
        );
        let rep = prove_core_laws_with_z3(&elaborate_spec(&src).expect("step")).expect("Z3");
        assert_ne!(rep.laws[0].status, LawProofStatus::Proved, "{src}");
    }
}

#[test]
fn round2_constructor_shapes() {
    for (variant, pat, code) in [
        ("A(Bool)", "E::A", "ctor-arity-mismatch"),
        ("A(Bool)", "E::A(x, y)", "ctor-arity-mismatch"),
        ("A(Bool)", "E::A { x }", "invalid-ctor-pattern"),
        ("A { x: Bool }", "E::A(x)", "invalid-ctor-pattern"),
        ("A { x: Bool }", "E::A { nope: _ }", "unknown-struct-field"),
    ] {
        both_check(
            &format!("enum E {{ {variant} }} fn f(e: E) -> Int {{ match e {{ {pat} => 1 }} }}"),
            Some(code),
        );
    }
    both_check(
        "enum E { A(Bool) } test t { match E::A(true) { E::A => 1 } }",
        Some("ctor-arity-mismatch"),
    );
}

#[test]
fn round2_record_shapes() {
    for (pat, code) in [
        ("S { nope: _ }", "unknown-struct-field"),
        ("{ nope: _ }", "unknown-struct-field"),
        ("Unknown { x }", "unknown-struct-pattern"),
        ("Other { x }", "unknown-struct-pattern"),
    ] {
        both_check(
            &format!(
                "struct S {{ x: Bool }} struct Other {{ x: Bool }} fn f(s: S) -> Int {{ match s {{ {pat} => 1 }} }}"
            ),
            Some(code),
        );
    }
}

#[test]
fn round2_private_machines() {
    check_modules(
        "pub fn visible() -> Int { 1 } machine Hidden { tapes { x: Int } rule r { x: _ => 1 } }",
        "import lib::{visible}; test t { Hidden::init({x: 1}) }",
        Some("private-import"),
    );
}

#[test]
fn round2_private_generated_functions() {
    let lib = r#"pub fn visible() -> Int { 1 }
        enum Op { Stop }
        mapping wire : U8 <-> Op { 0 <-> Op::Stop, }
        grammar Hidden : Str <-> Op { "stop" <-> Op::Stop; }"#;
    for body in ["wire_decode(0)", "Hidden_parse_str(\"stop\")"] {
        check_modules(
            lib,
            &format!("import lib::{{visible}}; test t {{ {body} }}"),
            Some("private-import"),
        );
    }
}

#[test]
fn round3_mutable_tape_precedes_constant() {
    if !z3_available() {
        return;
    }
    for (rhs, clause) in [
        ("x", ""),
        ("v", "where { let v = x; }"),
        ("{ let y: Int = x; let z: Int = y; z }", ""),
        ("if x == 1 { x } else { 5 }", ""),
        ("identity(x)", ""),
    ] {
        let src = format!(
            "const x: Int = 5; fn identity(n: Int) -> Int {{ n }}
            machine M {{ tapes {{ x: Int }} rule set() {{ x: _ => {rhs} }} {clause} }}
            law bad: forall [s,t] in M::steps. t.tapes.x == 5;
            test witness {{ bad(M::init({{x: 1}}).set()) }}"
        );
        assert_eq!(
            eval_spec(&src).expect("run"),
            EvalOutcome::Finished(Val::Bool(false))
        );
        let rep = prove_core_laws_with_z3(&elaborate_spec(&src).expect("machine")).expect("prove");
        assert_eq!(rep.laws[0].status, LawProofStatus::Refuted, "{src}");
    }
}

#[test]
fn round3_recursive_pattern_shapes() {
    both_check(
        "fn f(t: (Int, (Int, Int))) -> Int { match t { (a, (b, c)) => a } }",
        None,
    );
    both_check(
        "fn f(t: (Int, Int, Int)) -> Int { match t { (a, b) => a } }",
        Some("tuple-arity-mismatch"),
    );
    for (expr, pat, code) in [
        (
            "if true { Option::None } else { Option::Some(make()) }",
            "Option::Some(R { x })",
            "unknown-struct-pattern",
        ),
        ("1", "Option::Some(x)", "invalid-ctor-pattern"),
        ("1", "[x]", "invalid-ctor-pattern"),
        ("(1, 2)", "(a, b, c)", "tuple-arity-mismatch"),
        ("(1, 2, 3)", "(a, b)", "tuple-arity-mismatch"),
        ("(1, (2, 3))", "(a, b, c)", "tuple-arity-mismatch"),
        ("(1, 2, 3)", "(a, (b, c))", "tuple-arity-mismatch"),
        ("1", "(a, b)", "tuple-arity-mismatch"),
        (
            "(new S { x: true }, 1)",
            "(R { x }, _)",
            "unknown-struct-pattern",
        ),
        (
            "(new S { x: true }, 1)",
            "({ nope: _ }, _)",
            "unknown-struct-field",
        ),
        (
            "Option::Some(new S { x: true })",
            "Option::Some(R { x })",
            "unknown-struct-pattern",
        ),
        (
            "Result::Ok(make())",
            "Result::Ok(R { x })",
            "unknown-struct-pattern",
        ),
        (
            "Result::Err(make())",
            "Result::Err(R { x })",
            "unknown-struct-pattern",
        ),
        ("E::A(make())", "E::A(R { x })", "unknown-struct-pattern"),
        (
            "new B { child: make() }",
            "B { child: R { x } }",
            "unknown-struct-pattern",
        ),
        ("[make()]", "[R { x }, ..]", "unknown-struct-pattern"),
        ("(make(), 1).0", "R { x }", "unknown-struct-pattern"),
        (
            "{ let (s, _) = (make(), 1); s }",
            "R { x }",
            "unknown-struct-pattern",
        ),
        (
            "if true { make() } else { make() }",
            "R { x }",
            "unknown-struct-pattern",
        ),
        (
            "match E::A(make()) { E::A(s) => s }",
            "R { x }",
            "unknown-struct-pattern",
        ),
        (
            "(new B { child: make() }).child",
            "R { x }",
            "unknown-struct-pattern",
        ),
    ] {
        both_check(&format!("struct S {{ x: Bool }} struct R {{ x: Bool }} struct B {{ child: S }} enum E {{ A(S) }}
            fn make() -> S {{ new S {{ x: true }} }}
            test t {{ match ({expr}) {{ {pat} => 1, _ => 0 }} }}"), Some(code));
    }
}

#[test]
fn round3_query_and_law_visibility() {
    let machine = "machine Hidden { tapes { x: Int } rule r() { x: _ => 2 } }";
    let query = "query make() -> Trace<Hidden> { Hidden::init({x: 1}) }";
    for use_site in [
        "test t { make().r().last.tapes.x }",
        "law bad: forall [s,t] in Hidden::steps. t.tapes.x == 2;",
    ] {
        let main = format!("import lib::{{visible}}; {use_site}");
        check_modules(
            &format!("pub fn visible() -> Int {{ 1 }} {machine} {query}"),
            &main,
            Some("private-import"),
        );
        check_modules(
            &format!("pub fn visible() -> Int {{ 1 }} pub {machine} pub {query}"),
            &main,
            None,
        );
    }
}

#[test]
fn round4_smt_rebinding() {
    if !z3_available() {
        return;
    }
    for (rhs, clause) in [
        (
            "{ let x: U8 = U64::to_u8(Int::to_u64(x)); U8::to_int(x + 1) }",
            "",
        ),
        (
            "U8::to_int(x + 1)",
            "where { let x = U8::wrapping_add(U64::to_u8(Int::to_u64(x)), 0); }",
        ),
        (
            "U8::to_int(x + 1)",
            "where { let (x, y) = (U8::wrapping_add(U64::to_u8(Int::to_u64(x)), 0), 1); }",
        ),
    ] {
        let src = format!(
            "machine M {{ tapes {{ x: Int }} rule set() {{ x: _ => {rhs} }} {clause} }}
          law bad: forall [s,t] in M::steps. t.tapes.x <= 255;
          test w {{ bad(M::init({{x: 255}}).set()) }}"
        );
        let report =
            prove_core_laws_with_z3(&elaborate_spec(&src).expect("machine")).expect("prove");
        assert_ne!(report.laws[0].status, LawProofStatus::Proved, "{src}");
        assert_eq!(
            eval_spec(&src).expect("run"),
            EvalOutcome::Refused("int-overflow".into())
        );
    }
    for (prefix, body, status) in [
        ("", "let x: Int = 1; x == 1", LawProofStatus::Proved),
        ("", "let z = x; let z = 1; z == 1", LawProofStatus::Proved),
        (
            "const c: Int = 2;",
            "let c = 1; c == 1",
            LawProofStatus::Proved,
        ),
    ] {
        let src = format!("{prefix} law l: forall x: Int. {{ {body} }}; test t {{ l(2) }}");
        let report = prove_core_laws_with_z3(&elaborate_spec(&src).expect("law")).expect("prove");
        assert_eq!(report.laws[0].status, status, "{src}");
        if status == LawProofStatus::Proved {
            assert_eq!(
                eval_spec(&src).expect("shadow"),
                EvalOutcome::Finished(Val::Bool(true))
            );
        }
    }
}

#[test]
fn round4_resource_bindings() {
    for kind in ["linear", "affine"] {
        let fixture = |body: &str| {
            format!(
                "{kind} struct Ticket {{ id: Int }}
            enum E {{ A(Ticket) }} struct Boxed {{ item: Ticket }}
            fn pass(x: Ticket) -> Ticket {{ x }}
            machine Tickets emits Ticket {{ tapes {{ a: Ticket, b: Ticket }}
            rule change() {{ a: a => a2, b: b => b2 }} where {{ {body} }} }}"
            )
        };
        for (pat, value) in [
            ("E::A(whole @ t)", "E::A(a)"),
            ("[whole @ t]", "List::concat([a], [])"),
            ("[whole @ t]", "List::concat([], [a])"),
            ("[whole @ t]", "List::reverse([a])"),
            ("[whole @ t]", "List::push([], a)"),
            ("[whole @ t]", "List::map([a], |v| v)"),
            ("Option::Some(whole @ t)", "List::get([a], 0)"),
            ("Option::Some(whole @ t)", "List::first([a])"),
            ("Option::Some(whole @ t)", "List::last([a])"),
            (
                "Option::Some(whole @ t)",
                "Map::get(Map::insert(Map::empty(), 1, a), 1)",
            ),
            ("Result::Ok(whole @ t)", "Result::Ok(a)"),
            ("{ item: whole @ t }", "new Boxed { item: a }"),
            ("Boxed { item: whole @ t }", "new Boxed { item: a }"),
            ("(whole @ t, _)", "(a, 1)"),
            ("whole @ t", "pass(a)"),
            ("whole @ t", "List::unresolved([a])"),
        ] {
            both_check(
                &fixture(&format!(
                    "emit b; let {pat} = {value}; let a2 = whole; let b2 = t;"
                )),
                Some("linear-at-alias"),
            );
        }
        for (expr, arms) in [
            (
                "List::get([a], 0)",
                "Option::Some(whole @ t) => (whole, t), Option::None => (new Ticket { id: 0 }, new Ticket { id: 0 })",
            ),
            (
                "List::concat([a], [])",
                "[whole @ t] => (whole, t), _ => (new Ticket { id: 0 }, new Ticket { id: 0 })",
            ),
            ("E::A(a)", "E::A(whole @ t) | E::A(whole @ t) => (whole, t)"),
        ] {
            both_check(
                &fixture(&format!(
                    "emit b; let (a2, b2) = match ({expr}) {{ {arms} }};"
                )),
                Some("linear-at-alias"),
            );
        }
        both_check(
            &fixture("let [(a2, b2)] = List::map([a], |v| (v, v));"),
            Some("linear-already-consumed"),
        );
        both_check(
            &format!(
                "{kind} struct T {{ id: Int }} test t {{ let [a @ b] = List::concat([new T {{id: 1}}], []); (a,b) }}"
            ),
            Some("linear-at-alias"),
        );
        both_check(
            &fixture("emit b; let [t] = List::concat([a], []); let a2 = t; let b2 = t;"),
            Some("linear-already-consumed"),
        );
        both_check(
            &fixture("let [t] = List::concat([a], []); let a2 = b; let b2 = t;"),
            None,
        );
    }
}

#[test]
fn round4_scrutinee_types() {
    both_check(
        "test t { match 1 { true => 1, false => 0 } }",
        Some("invalid-ctor-pattern"),
    );
    for (expr, pat) in [
        ("true", "1"),
        ("1", r#""s""#),
        (r#""s""#, "false"),
        ("(1,2)", "true"),
        ("U8::wrapping_add(1, 2)", "true"),
        ("[1]", "false"),
        ("Option::Some(1)", "true"),
        ("Result::Err(1)", "true"),
        ("1 == 1", "0"),
        ("Option::None", "Result::Ok(_)"),
        ("List::get([true], 0)", "Option::Some(1)"),
    ] {
        both_check(
            &format!("test t {{ match ({expr}) {{ {pat} => 1, _ => 0 }} }}"),
            Some("invalid-ctor-pattern"),
        );
    }
    for (expr, pat) in [
        ("List::get([(1, 2)], 0)", "Option::Some((a, b, c))"),
        ("List::get_or([(1, 2)], 0, (3,4))", "(a, b, c)"),
        ("List::concat([(1, 2)], [])", "[(a, b, c)]"),
        ("List::concat([], [(1, 2)])", "[(a, b, c)]"),
        ("List::map([1], |n| (n,n))", "[(a, b, c)]"),
        (
            "Map::get(Map::insert(Map::empty(), 1, (1, 2)), 1)",
            "Option::Some((a, b, c))",
        ),
    ] {
        both_check(
            &format!("test t {{ match ({expr}) {{ {pat} => 1, _ => 0 }} }}"),
            Some("tuple-arity-mismatch"),
        );
    }
    let decls = "struct S { x: Int } struct R { x: Int } enum G<T> { A(T) }";
    for (expr, pat) in [
        ("List::get([new S {x: 1}], 0)", "Option::Some(R { x })"),
        ("G::A(new S {x: 1})", "G::A(R { x })"),
        ("G::A([new S {x: 1}])", "G::A([R { x }])"),
    ] {
        both_check(
            &format!("{decls} test t {{ match ({expr}) {{ {pat} => 1, _ => 0 }} }}"),
            Some("unknown-struct-pattern"),
        );
    }
    both_check(
        &format!("{decls} fn f(g: G<S>) -> Int {{ match g {{ G::A(R {{ x }}) => x }} }}"),
        Some("unknown-struct-pattern"),
    );
}

#[test]
fn round4_private_namespaces() {
    let lib = "pub fn visible() -> Int { 1 } query make() -> Int { 11 } fn hidden() -> Int { 2 }
               machine Hidden { tapes { x: Int } rule r() { x: _ => 2 } } struct Secret { x: Int }";
    for body in [
        "const make: Int = 3; test t { make() }",
        "pub const hidden: Int = 3; test t { hidden() }",
        "const Hidden: Int = 3; test t { Hidden::init({x: 0}) }",
        "const Hidden: Int = 3; law l: forall [s,t] in Hidden::steps. t.tapes.x == 2;",
        "tapes Group { x: List<Secret> }",
        r#"tokens Lex { Num : Secret = "[0-9]+", }"#,
        "machine M { tapes { x: Secret } }",
    ] {
        check_modules(
            lib,
            &format!("import lib::{{visible}}; {body}"),
            Some("private-import"),
        );
    }
}

#[test]
fn round4_signed_products() {
    let min = format!("(0 - {} - 1)", i128::MAX);
    for (a, b, width, result) in [
        (
            i128::MAX.to_string(),
            -2,
            "Int",
            "-340282366920938463463374607431768211454",
        ),
        (
            i128::MAX.to_string(),
            -2,
            "I64",
            "-340282366920938463463374607431768211454",
        ),
        (
            (1_i128 << 126).to_string(),
            -2,
            "Int",
            "-170141183460469231731687303715884105728",
        ),
        (
            min.clone(),
            1,
            "Int",
            "-170141183460469231731687303715884105728",
        ),
        (
            min.clone(),
            -1,
            "Int",
            "170141183460469231731687303715884105728",
        ),
        (
            min.clone(),
            2,
            "Int",
            "-340282366920938463463374607431768211456",
        ),
        (min, 0, "Int", "0"),
        (
            i128::MAX.to_string(),
            2,
            "Int",
            "340282366920938463463374607431768211454",
        ),
        (
            (-(1_i128 << 126)).to_string(),
            2,
            "Int",
            "-170141183460469231731687303715884105728",
        ),
    ] {
        let operand = if width == "Int" {
            "y"
        } else {
            "I64::to_int(y)"
        };
        let src =
            format!("fn f(x: Int, y: {width}) -> Int {{ x * {operand} }} test t {{ f({a}, {b}) }}");
        all_evaluators(&src, Ok(&format!("int({result})")));
    }
}

fn round5_run(src: &str, value: &str) {
    both_check(src, None);
    let expected = CanonicalOutcome::Finished {
        value: value.into(),
    };
    for leg in [CompareLeg::CoreEval, CompareLeg::Symbolic] {
        assert_eq!(evaluate_leg(leg, src), expected, "{leg:?}: {src}");
    }
    let hosted = eval_fn_with_coverage(
        spec(),
        "eval_kayo_source",
        vec![Val::Str(src.into())],
        &BTreeMap::new(),
    )
    .0;
    assert_eq!(
        hosted,
        EvalOutcome::Finished(Val::Ok(Box::new(Val::Str(value.into())))),
        "{src}"
    );
}

#[test]
fn round5_state_binders() {
    if !z3_available() {
        return;
    }
    for (prefix, rhs, clause, relation) in [
        ("", "{ let v: U8 = 255; U8::to_int(v + 1) }", "", "<= 255"),
        (
            "",
            "U8::to_int(v + 1)",
            "where { let v = U8::wrapping_add(255, 0); }",
            "<= 255",
        ),
        ("const v: Int = 5;", "v", "", "== 5"),
    ] {
        for (decl, start, pat) in [
            ("Ready {v: Int}", "Ready {v: 255}", "Ready {v}"),
            ("Ready(Int)", "Ready(255)", "Ready(v)"),
            ("Ready(Int)", "Ready(255)", "Ready(v @ _)"),
        ] {
            let src = format!(
                "{prefix} machine M {{ tapes {{x: Int}} states {{Start, {decl}, terminal Done}}
                rule begin() : Start -> {start} {{ x: _ => 5 }}
                rule set() : {pat} -> Done {{ x: _ => {rhs} }} {clause} }}
                law bad: forall [s,t] in M::steps. t.tapes.x {relation};
                test w {{ bad(M::init({{x: 0}}).begin().set()) }}"
            );
            let report =
                prove_core_laws_with_z3(&elaborate_spec(&src).expect("state")).expect("prove");
            assert_ne!(report.laws[0].status, LawProofStatus::Proved, "{src}");
            for leg in [CompareLeg::CoreEval, CompareLeg::Symbolic] {
                assert_eq!(
                    evaluate_leg(leg, &src),
                    if prefix.is_empty() {
                        CanonicalOutcome::Refused {
                            phase: RefusalPhase::Runtime,
                            code: "int-overflow".into(),
                        }
                    } else {
                        CanonicalOutcome::Finished {
                            value: "bool(false)".into(),
                        }
                    },
                    "{src}"
                );
            }
        }
    }
}

#[test]
fn round6_state_payload_width() {
    if !z3_available() {
        return;
    }
    let src = "machine M {
        tapes { x: Int }
        states { Start, Ready { v: U8 }, terminal Done }
        rule begin() : Start -> Ready { v: 255 } { x: _ => 0 }
        rule set() : Ready { v } -> Done { x: _ => U8::to_int(v + 1) }
    }
    law bad: forall [s,t] in M::steps. t.tapes.x <= 255;
    test w {
        let tr = M::init({x: 0}).begin().set();
        (bad(tr), tr.last.tapes.x)
    }";
    both_run(
        src,
        &CanonicalOutcome::Refused {
            phase: RefusalPhase::Runtime,
            code: "int-overflow".into(),
        },
    );
    for (ty, expected) in [
        ("U8", LawProofStatus::Unknown),
        ("Int", LawProofStatus::Refuted),
    ] {
        let core = elaborate_spec(&src.replace("U8", ty).replace("Int::to_int(v + 1)", "v + 1"))
            .expect("state payload");
        let report = prove_core_laws_with_z3(&core).expect("prove");
        assert_eq!(report.laws[0].status, expected, "{ty}");
    }
}

#[test]
fn round5_callbacks() {
    for kind in ["linear", "affine"] {
        let decl = format!("{kind} struct Ticket {{id:Int}}");
        for (init, body, pat) in [
            ("[]", "List::concat(acc,[t,t])", "[x,y]"),
            ("[]", "List::push(List::push(acc,t),t)", "[x,y]"),
            ("[]", "[t,t]", "[x,y]"),
            ("Option::None", "Option::Some((t,t))", "Option::Some((x,y))"),
            ("([],[])", "([t],[t])", "([x],[y])"),
        ] {
            both_check(
                &format!(
                    "{decl} machine Tickets emits Ticket {{
                tapes {{ a: Ticket, b: Ticket }} rule change() {{ a: a => x, b: b => y }} where {{ emit b;
                let {pat} = List::fold([a], {init}, |acc,t| {body}); }} }}"
                ),
                Some("linear-already-consumed"),
            );
        }
        for expr in [
            "List::fold([1],[a],|acc,t| List::concat(acc,acc))",
            "List::fold([1],[],|acc,t| List::push(acc,a))",
            "List::fold([a],[],|acc,t| List::concat(List::concat(acc,acc),[t]))",
            "List::map([a], |t| (t,t))",
            "List::filter_map([a], |t| Option::Some((t,t)))",
            "List::flat_map([a], |t| [t,t])",
            "List::filter([a], |t| t == t)",
            "List::any([a], |t| t == t)",
            "List::all([a], |t| t == t)",
            "List::find([a], |t| t == t)",
            "List::sort_by([a], |t,u| t == t)",
            "Option::map(Option::Some(a), |t| (t,t))",
            "Option::and_then(Option::Some(a), |t| Option::Some((t,t)))",
            "Result::map(Result::Ok(a), |t| (t,t))",
            "Result::and_then(Result::Ok(a), |t| Result::Ok((t,t)))",
            "Map::map_step(Map::insert(Map::empty(), 1, a), |k,t| (t,t))",
            "List::map([1], |i| a.id)",
        ] {
            both_check(
                &format!("{decl} test t {{ let a = new Ticket {{id:1}}; {expr} }}"),
                Some("linear-already-consumed"),
            );
        }
        both_check(
            &format!("{decl} fn f(a:Ticket) -> Int {{ List::fold([a],0,|acc,t| acc) }}"),
            Some(&format!("{kind}-unconsumed")),
        );
        both_check(
            &format!("{decl} fn f(a:Ticket) -> List<Ticket> {{ List::fold([a],[],|acc,t| [t]) }}"),
            Some(&format!("{kind}-unconsumed")),
        );
        both_check(
            &format!(
                "{decl} fn f(a:Ticket) -> List<Ticket> {{ List::fold([a],[],|acc,t| {{let w @ x = t; [w,x]}}) }}"
            ),
            Some("linear-at-alias"),
        );
        round5_run(&format!("{decl} machine Tickets {{ tapes {{ a:Ticket, b:Ticket }}
            rule swap() {{ a: a => b, b: b => t }} where {{ let [t] = List::fold([a], [], |acc,t| List::concat(acc,[t])); }} }}
            test t {{let tr=Tickets::init({{a:new Ticket {{id:1}}, b:new Ticket {{id:2}}}}).swap();
            (tr.last.tapes.a.id, tr.last.tapes.b.id)}}"),"tuple(int(2), int(1))");
    }
}

#[test]
fn round5_declarations() {
    for kind in ["linear", "affine"] {
        for body in [
            "query dup(t: Ticket) -> (Ticket, Ticket) { (t,t) }",
            "fn dup(t: Ticket) -> (Ticket, Ticket) { (t,t) }",
            "const bad: (Ticket, Ticket) = { let t = new Ticket {id:1}; (t,t) };",
            "test w { let t = new Ticket {id:1}; (t,t) }",
            "law bad: forall t: Ticket. t == t;",
            "machine M { tapes {x:Int} rule dup(t:Ticket) -> (Ticket,Ticket) {x:_ => 1} where {(t,t)} }",
        ] {
            both_check(
                &format!("{kind} struct Ticket {{id: Int}} {body}"),
                Some("linear-already-consumed"),
            );
        }
    }
}

#[test]
fn round5_patterns() {
    for subject in [
        "List::unresolved([1])",
        "List::get_or([],0,List::unresolved([1]))",
    ] {
        both_check(
            &format!("test t {{ match ({subject}) {{true=>1,false=>0}} }}"),
            Some("non-exhaustive-match"),
        );
    }
    both_check(
        "test t { match List::get([],0) { Option::Some(true)=>1,Option::Some(false)=>2,Option::None=>0 } }",
        Some("non-exhaustive-match"),
    );
    both_check(
        "test t { match List::get([],0) { Option::Some(_)=>1,Option::None=>0 } }",
        None,
    );
    both_check(
        "test t { match List::fold([1],Option::None,|acc,t|Option::Some((t,t))) { Option::Some((a,b,c))=>1,Option::None=>0 } }",
        Some("tuple-arity-mismatch"),
    );
    both_check(
        "test t { match List::fold([1],Option::None,|acc,t|Option::Some(t)) { Option::Some(true)=>1,Option::Some(false)=>2,Option::None=>0 } }",
        Some("invalid-ctor-pattern"),
    );
    for (expr, pat, code) in [
        (
            "List::fold([1], Option::None, |acc,t| Option::Some((t,t)))",
            "Option::Some((a,b,c))",
            "tuple-arity-mismatch",
        ),
        (
            "List::get(List::fold([1], [], |acc,t| List::push(acc,(t,t))),0)",
            "Option::Some((a,b,c))",
            "tuple-arity-mismatch",
        ),
        (
            "List::fold([1], Option::None, |acc,t| Option::Some(t))",
            "Option::Some(true)",
            "invalid-ctor-pattern",
        ),
        (
            "List::fold([new S {x:1}], Option::None, |acc,t| Option::Some(t))",
            "Option::Some(R {x})",
            "unknown-struct-pattern",
        ),
        (
            "List::get([true,1],0)",
            "Option::Some(true)",
            "invalid-ctor-pattern",
        ),
        (
            "List::get([1,true,false],0)",
            "Option::Some(false)",
            "invalid-ctor-pattern",
        ),
        (
            "Option::and_then(Option::Some(1),|x| Option::Some((x,x)))",
            "Option::Some((a,b,c))",
            "tuple-arity-mismatch",
        ),
        (
            "Result::map(Result::Ok(1),|x| (x,x))",
            "Result::Ok((a,b,c))",
            "tuple-arity-mismatch",
        ),
        (
            "List::flat_map([1], |x| [(x,x)])",
            "[(a,b,c)]",
            "tuple-arity-mismatch",
        ),
        (
            "List::filter_map([1], |x| Option::Some((x,x)))",
            "[(a,b,c)]",
            "tuple-arity-mismatch",
        ),
    ] {
        both_check(
            &format!(
                "struct S {{x:Int}} struct R {{x:Int}} test t {{ match ({expr}) {{ {pat} => 1, _ => 0 }} }}"
            ),
            Some(code),
        );
    }
    for e in [
        "if false { true } else { 1 }",
        "match true { true => 1, false => false }",
        "List::get_or([true,1],1,false)",
    ] {
        both_check(
            &format!("test t {{ match ({e}) {{ true => 1, false => 0 }} }}"),
            Some("invalid-ctor-pattern"),
        );
        both_check(&format!("test t {{ match ({e}) {{ _ => 0 }} }}"), None);
    }
}

#[test]
fn round5_trace_and_numeric_folds() {
    for prefix in [
        "let Option::Some(a)=List::fold([init],Option::None,|acc,t|Option::Some(t));",
        "let [a]=List::fold([init],[],|acc,t|List::concat(acc,[t]));",
        "let [a]=List::map([init],|t|t);",
        "let [a]=List::filter_map([init],|t|Option::Some(t));",
    ] {
        let prefix = prefix.replace("init", "Events::init({x:0})");
        round5_run(
            &format!(
                "machine Events emits Int {{ tapes {{ x: U64 }}
            rule send(flag: Bool) {{ x: v => v + 1 }} }}
            test t {{ {prefix} let b = a.send(false); (b.last.event,b.last.tapes.x) }}"
            ),
            "tuple(none, int(1))",
        );
    }
}

#[test]
fn round5_private_namespaces() {
    for (name, decl, call) in [
        ("make", "query make() -> Int {11}", "make()"),
        ("make", "fn make() -> Int {11}", "make()"),
        (
            "Hidden",
            "machine Hidden {tapes {x:Int} rule r() {x:_=>2}}",
            "Hidden::init({x:0})",
        ),
    ] {
        let constant = format!("const {name}: Int = 3;");
        for items in [format!("{constant} {decl}"), format!("{decl} {constant}")] {
            check_modules(
                &format!("pub fn visible()->Int {{1}} {items}"),
                &format!("import lib::{{visible}}; test t {{let {name}=3; {call} }}"),
                Some("private-import"),
            );
        }
    }
}

#[test]
fn round6_trace_visibility() {
    for decl in ["machine Hidden { tapes { x: Int } rule r() { x: _ => 2 } }"] {
        for item in [
            "fn f(t: Trace<Hidden>) -> Int { 1 }",
            "query q(t: Trace<Hidden>) -> Int { 1 }",
            "tapes Group { t: Trace<Hidden> }",
            "fn f(t: Option<Trace<Hidden>>) -> Int { 1 }",
            "tapes Group { t: Pool<Hidden> }",
        ] {
            let main = format!("import lib::{{visible}}; {item}");
            for (visibility, expected) in [("", Some("private-import")), ("pub ", None)] {
                let lib = format!("pub fn visible() -> Int {{ 1 }} {visibility}{decl}");
                check_modules(&lib, &main, expected);
            }
        }
    }
}

#[test]
fn round5_compose_queries() {
    round5_run(
        "fn f() -> Int {3} machine C { tapes {x:Int} rule go() { x: _ => f() } } test t {C::init({x:0}).go().last.tapes.x}",
        "int(3)",
    );
    for body in [
        "x: _ => f()",
        "x: _ => y } where { let y = f();",
        "x: _ => if true { f() } else { 0 }",
        "x: _ => match true { true => f(), false => 0 }",
        "x: _ => List::fold([1], 0, |acc, t| f())",
    ] {
        let src =
            format!("query f() -> Int {{3}} machine C {{tapes {{x:Int}} rule go() {{{body}}} }}");
        both_check(&src, Some("query-in-where"));
        both_check(&src.replace("query", "fn"), None);
    }
}

fn all_evaluators(src: &str, expected: Result<&str, &str>) {
    let (canonical, hosted) = match expected {
        Ok(value) => (
            CanonicalOutcome::Finished {
                value: value.into(),
            },
            Val::Ok(Box::new(Val::Str(value.into()))),
        ),
        Err(code) => (
            CanonicalOutcome::Refused {
                phase: RefusalPhase::Runtime,
                code: code.into(),
            },
            Val::Err(Box::new(Val::Str(code.into()))),
        ),
    };
    for leg in CompareLeg::CANONICAL {
        if leg == CompareLeg::KoreLean && resolve_kore_lean_binary().is_none() {
            continue;
        }
        assert_eq!(evaluate_leg(leg, src), canonical, "{leg:?}: {src}");
    }
    assert_eq!(
        eval_fn_with_coverage(
            spec(),
            "eval_kayo_source",
            vec![Val::Str(src.into())],
            &BTreeMap::new()
        )
        .0,
        EvalOutcome::Finished(hosted),
        "{src}"
    );
}

#[test]
fn lexical_let_all_evaluators() {
    all_evaluators("test t { let x = 2; let x = 1; x }", Ok("int(1)"));
    all_evaluators("test t { let x = 2; let (x, x) = (1, 1); x }", Ok("int(1)"));
    all_evaluators(
        "test t { let (x, x) = (1, 2); x }",
        Err("let-pattern-mismatch"),
    );
    all_evaluators(
        "test t { let Option::Some(x) = Option::None; 1 }",
        Err("let-pattern-mismatch"),
    );
}

#[test]
fn payload_width_all_evaluators() {
    let machine = "machine M {
        tapes { x: Int }
        states { Start, Ready { v: U8 }, terminal Done }
        rule begin() : Start -> Ready { v: 255 } { x: _ => 0 }
        rule set() : Ready { v } -> Done { x: _ => U8::to_int(v + 1) }
    }";
    let src = format!("{machine} test t {{ M::init({{x: 0}}).begin() }}");
    let EvalOutcome::Finished(Val::List(trace)) = eval_spec(&src).expect("trace") else {
        panic!("expected trace")
    };
    let Some(Val::Step { state, .. }) = trace.last() else {
        panic!("expected step")
    };
    let Val::CtorStruct(_, name, fields) = state.as_ref() else {
        panic!("expected Ready")
    };
    assert_eq!(name, "Ready");
    assert_eq!(
        fields["v"],
        Val::Int(kayo_dsl::lang::core_ir::IntWidth::U8, 255)
    );
    let src = format!("{machine} test t {{ M::init({{x: 0}}).begin().set().last.tapes.x }}");
    all_evaluators(&src, Err("int-overflow"));
    all_evaluators(&src.replace("v + 1", "v"), Ok("int(255)"));
}

#[test]
fn typed_table_tracks_callback_width_and_shadowed_tuple() {
    use kayo_dsl::lang::{
        ast::Expr, core_ir::IntWidth, parser::parse_program, typecheck, typed_ir::Ty,
    };
    let source = "test t { let x = true; let x: List<(U8, Bool, Str)> = List::map([1], |i| (i, x, \"a\")); x }";
    let program = parse_program(source).expect("parse");
    let checked = typecheck::check(&program).expect("type check");
    let types = checked.types();
    let Expr::Let {
        pat: first, body, ..
    } = &program.tests[0].body
    else {
        panic!("outer let")
    };
    let Expr::Let {
        pat: second,
        value,
        body,
        ..
    } = body.as_ref()
    else {
        panic!("inner let")
    };
    assert_eq!(types.binding(first, "x"), Some(&Ty::Bool));
    let width = Ty::Int(IntWidth::U8);
    let result = Ty::List(Box::new(Ty::Tuple(vec![width.clone(), Ty::Bool, Ty::Str])));
    assert_eq!(types.binding(second, "x"), Some(&result));
    assert_eq!(types.expr(body), Some(&result));
    let Expr::QualCall {
        args: Some(args), ..
    } = value.as_ref()
    else {
        panic!("map call")
    };
    let Expr::Lambda { params, .. } = &args[1] else {
        panic!("callback")
    };
    assert_eq!(types.pat(&params[0]), Some(&width));
}

#[test]
fn concrete_branch_types() {
    for src in [
        "fn f() -> Int { if true { 1 } else { false } }",
        "fn f() -> Bool { match true { true => true, false => 1 } }",
        "fn f() -> List<Int> { [1, false] }",
        "test t { let n: Bool = 1; n }",
    ] {
        both_check(src, Some("type-mismatch"));
    }
    assert_eq!(
        refusal(elaborate_spec(
            "test t { match (if 1 { true } else { false }) { _ => 0 } }"
        )),
        Some("type-mismatch")
    );
}

#[test]
fn visibility_of_groups_and_effects() {
    for (decl, use_site) in [
        ("tapes Private { x: Int }", "tapes Nested { ..Private }"),
        (
            "tokens Private { Word = \"abc\" }",
            "tokens Nested { ..Private }",
        ),
        (
            "effect Private { fn read() -> Int; }",
            "machine Client[Private] { tapes { x: Int } rule read() { x: _ => Private::read() } }",
        ),
    ] {
        for (vis, expected) in [("", Some("private-import")), ("pub ", None)] {
            check_modules(
                &format!("pub fn visible() -> Int {{ 0 }} {vis}{decl}"),
                &format!("import lib::{{visible}}; {use_site}"),
                expected,
            );
        }
    }
}

#[test]
fn rule_binding_precedence_across_evaluators() {
    all_evaluators(
        "const x: Int = 7; machine M { tapes { x: Int } rule keep() { x: _ => x } }
         test t { M::init({x: 3}).keep().last.tapes.x }",
        Ok("int(3)"),
    );
    all_evaluators(
        "machine M { tapes { x: Int } rule write(v: Int) { x: v => v } }
         test t { M::init({x: 3}).write(7).last.tapes.x }",
        Ok("int(7)"),
    );
}

#[test]
fn public_constant_does_not_export_private_function() {
    check_modules(
        "pub const x: Int = 7; fn x() -> Int { 3 }",
        "import lib::{x}; test t { x() }",
        Some("private-import"),
    );
    check_modules(
        "pub const x: Int = 7; fn x() -> Int { 3 }",
        "import lib::{x}; test t { x }",
        None,
    );
}

#[test]
fn reject_unknown_expression_names() {
    for expr in ["missing", "List::bogus(1)", "missing()"] {
        assert!(elaborate_spec(&format!("fn f() -> Bool {{ {expr} }}")).is_err());
    }
}

#[test]
fn exact_int_across_evaluators() {
    for source in [
        "law bad: forall x: Int. x <= 170141183460469231731687303715884105727;
         test t { bad(170141183460469231731687303715884105728) }",
        "machine M { tapes { x: Int } rule put(n: Int) { x: _ => n } }
         test t { M::init({x: 0}).put(170141183460469231731687303715884105728).last.tapes.x <= 170141183460469231731687303715884105727 }",
    ] {
        all_evaluators(source, Ok("bool(false)"));
    }
    all_evaluators(
        "test t { U256::to_int(U256::from_int(0 - 1)) }",
        Ok("int(115792089237316195423570985008687907853269984665640564039457584007913129639935)"),
    );
}

#[test]
fn audit_r2_declarations_and_methods() {
    both_check(
        "fn f() -> Bool { base(1) } law base: forall x: Int. false;",
        Some("query-in-where"),
    );
    check_modules(
        "pub fn x() -> Bool { true } query x() -> Bool { false }",
        "import lib::{x}; test t { x() }",
        Some("duplicate-declaration"),
    );
    for (ty, expr) in [
        ("U16", "U8::to_u16(1)"),
        ("U8", "U8::from_int(1)"),
        ("List<Int>", "List::empty()"),
        ("Str", "U8::to_hex(1)"),
        ("Bool", "1.bogus()"),
        ("Bool", "Str::contains(\"foo\",\"o\")"),
    ] {
        assert!(
            elaborate_spec(&format!("fn f() -> {ty} {{ {expr} }}")).is_err(),
            "{expr}"
        );
    }
    assert!(
        elaborate_spec("machine M { tapes { x: Int } } test t { M::init({x: 1}).bogus() }")
            .is_err()
    );
}

#[test]
fn audit_r2_hygienic_input() {
    all_evaluators(
        "machine M { tapes { x: Int } rule go(v: Int) { x: __kayo_arg_v => v } }
        test t { M::init({x: 3}).go(7).last.tapes.x }",
        Ok("int(7)"),
    );
}

#[test]
fn audit_r2_wide_positive() {
    all_evaluators(
        "test t { 170141183460469231731687303715884105728 > 0 }",
        Ok("bool(true)"),
    );
}

#[test]
fn audit_r2_wide_negative() {
    all_evaluators(
        "test t { let x: Int = -170141183460469231731687303715884105729; x }",
        Ok("int(-170141183460469231731687303715884105729)"),
    );
}

#[test]
fn audit_r2_numeric_keys() {
    both_check(
        "test t { let ten: U8 = 10; let big: Int = 266;
         let m = Map::insert(Map::empty(), ten, 1);
         (Map::contains(m, big), Map::get_or(Map::remove(m, big), ten, 0)) }",
        Some("type-mismatch"),
    );
    both_check(
        "test t { let ten: U8 = 10; let big: Int = 266;
         let m = Map::insert(Map::empty(), ten, 1);
         Map::entries(Map::insert(m, big, 2)) }",
        Some("type-mismatch"),
    );
    both_check(
        "test t {
        let ten: U8 = 10; let two: Int = 2; let wide: U256 = 2;
        let m = Map::insert(Map::empty(), ten, 1);
        let n = Map::insert(m, two, 2);
        let a = Map::insert(Map::empty(), wide, 3);
        let b = Map::insert(a, two, 4);
        (Map::entries(n), Map::entries(b))
    }",
        Some("type-mismatch"),
    );
}

#[test]
fn audit_r2_source_width() {
    both_check(
        "test t { (U8::to_int(258), I64::to_int(18446744073709551615)) }",
        Some("type-mismatch"),
    );
}

const GENERIC_U8: &str = "
    fn ident<T>(v: T) -> T { v }
    machine M {
        tapes { x: U8 }
        rule a { x: _ => 2 } where { requires 256 % U8::to_int(ident(x)) == 256; }
        rule b { x: _ => 1 } where { requires x == 0; }
    }
    test t { M::run({x: 0}).last.tapes.x }";

#[test]
fn audit_r3_generic_u8() {
    use kayo_dsl::lang::prove::OverlapZ3Status;
    let core = elaborate_spec(GENERIC_U8).expect("typed guards");
    if z3_available() {
        let report = prove_core_laws_with_z3(&core).expect("Z3");
        assert_eq!(report.overlaps[0].status, OverlapZ3Status::Disjoint);
    }
    let guarded = GENERIC_U8.replace("requires 256", "requires ident(x) != 0 && 256");
    for leg in [
        CompareLeg::CoreEval,
        CompareLeg::Symbolic,
        CompareLeg::Native,
        CompareLeg::Lean,
    ] {
        assert_eq!(
            evaluate_leg(leg, GENERIC_U8),
            CanonicalOutcome::Refused {
                phase: RefusalPhase::Runtime,
                code: "div-by-zero".into()
            },
            "{leg:?}"
        );
        assert_eq!(
            evaluate_leg(leg, &guarded),
            CanonicalOutcome::Finished {
                value: "int(1)".into()
            },
            "{leg:?}"
        );
    }
}

#[test]
fn audit_r3_comparison_bounds() {
    for (ty, bound) in [("U8", "256"), ("I64", "9223372036854775808")] {
        let src = format!("law bound: forall x: {ty}. x < {bound}; test t {{ bound(0) }}");
        both_check(&src, Some("type-mismatch"));
        let src = src.replace("x <", &format!("{ty}::to_int(x) <"));
        if z3_available() {
            let core = elaborate_spec(&src).expect("bound");
            assert_eq!(prove_core_laws_with_z3(&core).expect("Z3").proved, 1);
        }
        all_evaluators(&src, Ok("bool(true)"));
    }
}

const LARGE_PATTERN: &str = "test t {
    match 170141183460469231731687303715884105728 {
        170141183460469231731687303715884105728 => true,
        _ => false
    }
}";

#[test]
fn audit_r3_decimal_pattern() {
    all_evaluators(LARGE_PATTERN, Ok("bool(true)"));
}

fn numeric_maps(width: &str) -> String {
    format!(
        "test t {{ let x: {width} = 2;
        Map::insert(Map::empty(), x, 1) == Map::insert(Map::empty(), 2, 1) }}"
    )
}

#[test]
fn audit_r3_numeric_containers() {
    for width in ["U256", "U8"] {
        all_evaluators(&numeric_maps(width), Ok("bool(true)"));
    }
    all_evaluators(
        "test t { let x: U8 = 2;
         Map::insert(Map::empty(), x, [Set::insert(Set::empty(), x)]) ==
         Map::insert(Map::empty(), 2, [Set::insert(Set::empty(), 2)]) }",
        Ok("bool(true)"),
    );
}

#[test]
fn audit_r3_mixed_comparison_operators() {
    all_evaluators(
        "test t {
            let b: U8 = 0; let h: U16 = 0; let w: U32 = 0; let d: U64 = 0; let i: I64 = 0;
            let b = U8::to_int(b); let h = U16::to_int(h); let w = U32::to_int(w);
            let d = U64::to_int(d); let i = I64::to_int(i);
            b != 256 && !(256 == b) && h < 65536 && !(65536 <= h) &&
            4294967296 > w && !(w >= 4294967296) && d < 18446744073709551616 &&
            b > -1 && i > -9223372036854775809
        }",
        Ok("bool(true)"),
    );
}

#[test]
fn audit_r3_lean_rechecks_world2_order() {
    use kayo_dsl::lang::backend::{Backend, lean::LeanBackend};
    let mut core = elaborate_spec("query q() -> Bool { base() } law base: true;").expect("acyclic");
    let cyclic = kayo_dsl::lang::parser::parse_program("law base: q();").expect("call");
    let kayo_dsl::lang::ast::TopItem::Law(law) = &cyclic.items[0] else {
        panic!("expected law");
    };
    core.laws[0].clone_from(law);
    assert_eq!(
        LeanBackend.emit(&core).expect_err("cycle").refusal_code(),
        Some("world2-cycle")
    );
}

#[test]
fn audit_r3_conversion_sources() {
    for (namespace, source, operations) in [
        ("U8", "U8", "to_u32 to_u64 to_int to_u256"),
        ("U16", "U16", "to_u64 to_int"),
        ("U32", "U32", "to_u64 to_u8 to_int"),
        ("U64", "U64", "to_u32 to_u8 to_i64 to_int to_u256"),
        ("I64", "I64", "to_u64 to_int"),
        ("U256", "U256", "to_u64 to_u8 to_int"),
        ("Int", "Int", "to_u64 to_u256"),
        ("U256", "Int", "from_int"),
        ("U256", "U64", "from_u64"),
    ] {
        let other = if source == "U256" { "U8" } else { "U256" };
        for op in operations.split_whitespace() {
            for (ty, error) in [(source, None), (other, Some("type-mismatch"))] {
                both_check(
                    &format!("test t {{ let x: {ty} = 1; {namespace}::{op}(x) }}"),
                    error,
                );
            }
        }
    }
}

#[test]
fn strict_numbers_and_homogeneous_collections() {
    for op in ["&", "|", "^", "<<", ">>"] {
        both_check(
            &format!("fn f(n: Int) -> Int {{ n {op} 1 }}"),
            Some("type-mismatch"),
        );
    }
    for source in [
        "fn g(m: Map<U64, Bool>) -> Bool { true } fn f(m: Map<U8, Bool>) -> Bool { g(m) }",
        "fn f() -> Set<U8> { Set::insert(Set::empty(), 256) }",
        "fn f() -> List<U8> { [256] }",
        "fn f() -> U8 { if true { 256 } else { 0 } }",
        "fn f() -> U8 { let x = 256; x }",
        "fn f(x: U64, y: I64) -> Bool { x == y }",
        "fn g(x: Int) -> Int { x } fn f(x: U8) -> Int { g(x) }",
        "fn f(x: U8) -> U8 { x + (256 + 1) }",
        "fn f(x: U8) -> Bool { match x { 256 => true, _ => false } }",
        "fn f() -> U8 { 256 }",
        "fn f(i: Int) -> U8 { List::get_or([1], i, 0) }",
        "fn f(i: U64) -> Bytes { Bytes::from_u8(i) }",
        "fn f(i: Int) -> Bool { let s: Set<U8> = Set::empty(); Set::contains(s, i) }",
        "fn f(i: U64) -> Bool { let m: Map<U8, Bool> = Map::empty(); Map::contains(m, i) }",
    ] {
        both_check(source, Some("type-mismatch"));
    }
    both_check("fn f(x: U8) -> U8 { x + 1 }", None);
    all_evaluators(
        "test t { let n: U64 = 1; let i: I64 = -8; (n << 128, (n << 64, i >> 2)) }",
        Ok("tuple(int(0), tuple(int(0), int(-2)))"),
    );
}

#[test]
fn exact_division_and_constants_beyond_u256() {
    let spec = "const huge: Int = 115792089237316195423570985008687907853269984665640564039457584007913129639936;
      test t { let n = 0 - huge - 1; (n % huge, (n / huge, (Int::trunc_rem(n, huge), Int::trunc_div(n, huge)))) }";
    all_evaluators(
        spec,
        Ok(
            "tuple(int(115792089237316195423570985008687907853269984665640564039457584007913129639935), tuple(int(-2), tuple(int(-1), int(-1))))",
        ),
    );
}

#[test]
fn contextual_literal_arithmetic_uses_the_declared_width() {
    let body = "test t { let x: U8 = 1 << 8; x }";
    both_check(body, None);
    all_evaluators(body, Ok("int(0)"));
    all_evaluators(
        "fn f() -> U8 { 255 + 1 } test t { f() }",
        Err("int-overflow"),
    );
}

#[test]
fn smt_accepts_integers_above_u256() {
    if !z3_available() {
        return;
    }
    let source = "
        law large: forall x: U256. U256::to_int(x) < 115792089237316195423570985008687907853269984665640564039457584007913129639936;
        law exact: 115792089237316195423570985008687907853269984665640564039457584007913129639936 / 2 == 57896044618658097711785492504343953926634992332820282019728792003956564819968;
        law unbounded: forall x: Int. x <= 115792089237316195423570985008687907853269984665640564039457584007913129639936;";
    let report = prove_core_laws_with_z3(&elaborate_spec(source).expect("large laws")).expect("Z3");
    assert_eq!((report.proved, report.refuted), (2, 1));
}

#[test]
fn map_projections_keep_fixed_width_arithmetic() {
    for src in [
        "test t { let x: U8 = 255; let m = Map::insert(Map::empty(), x, 1);
         match Map::entries(m) { [(k, v)] => k + 1, _ => 0 } }",
        "test t { let x: U8 = 200; let m: Map<U8, U8> = Map::insert(Map::empty(), 200, 255);
         Map::get_or(m, x, 0) + 1 }",
    ] {
        all_evaluators(src, Err("int-overflow"));
    }
}

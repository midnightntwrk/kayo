//! Regression cases for compose lowering and Lean arithmetic.
#![forbid(unsafe_code)]
use kayo_dsl::lang::{
    backend::{
        Backend,
        lean::{LeanBackend, MetaConfig, MetaKind, emit_meta},
    },
    compare::{CanonicalOutcome, CompareLeg, evaluate_leg},
    elaborate_spec,
};
use std::{
    io::Write as _,
    path::Path,
    process::{Command, Stdio},
};

fn check(src: &str, expected: &str, legs: &[CompareLeg]) {
    elaborate_spec(src).expect("valid test case");
    for &leg in legs {
        assert_eq!(
            evaluate_leg(leg, src),
            CanonicalOutcome::Finished {
                value: expected.into()
            },
            "{leg:?}"
        );
    }
}

const FOUR: &[CompareLeg] = &[
    CompareLeg::CoreEval,
    CompareLeg::Native,
    CompareLeg::Symbolic,
    CompareLeg::Lean,
];
const ARITH: &[CompareLeg] = &[CompareLeg::CoreEval, CompareLeg::Lean];

#[test]
fn linear_tapes() {
    let spec = |body: &str| {
        format!(
            "linear struct Ticket {{ id: U64, }}
        machine Tickets {{ tapes {{ a: Ticket, b: Ticket, }} {body} }}"
        )
    };
    for (body, code) in [
        ("rule duplicate() { a: a => a, b: _ => a, }", "linear-already-consumed"),
        ("rule overwrite() { a: a => a, b: _ => new Ticket { id: 0 }, }", "linear-unconsumed"),
        ("rule duplicate() { a: a => a, b: b => b, } where { discard(a); }", "linear-cannot-discard"),
        ("rule duplicate() { a: a => a, b: b => tmp, } where { let tmp = a; }", "linear-already-consumed"),
        (
            "rule duplicate() { a: a => a2, b: b => b, } where { let a2 = if true { a } else { new Ticket { id: 0 } }; }",
            "linear-unconsumed",
        ),
    ] {
        let err = elaborate_spec(&spec(body)).expect_err(body);
        assert_eq!(err.refusal_code(), Some(code), "{body}: {err}");
    }
    let swap = "rule duplicate() { a: a => b, b: b => a, }";
    let _core = elaborate_spec(&spec(swap)).expect("swap");
    let src = spec(swap)
        + " test swap { let tr = Tickets::init({a: new Ticket { id: 1 }, b: new Ticket { id: 2 }}).duplicate(); (tr.last.tapes.a.id, tr.last.tapes.b.id) }";
    check(&src, "tuple(int(2), int(1))", FOUR);
}

#[test]
fn checked_predicates() {
    let core =
        elaborate_spec("machine Byte { tapes { x: U8, } rule stay { x: v => v, } }").expect("byte");
    let cfg = MetaConfig {
        invariant: Some("x + 1 == 0".into()),
        final_predicate: Some("x + 1 == 0".into()),
        ..MetaConfig::default()
    };
    let meta = emit_meta(&core, "Byte", MetaKind::InvariantProgress, &cfg).expect("predicate");
    check_meta(
        &core,
        &meta,
        "example : ¬ I ⟨⟨255⟩, ()⟩ := by unfold I; decide
example : ¬ Final __KayoHooks.empty ⟨⟨255⟩, ()⟩ := by unfold Final; decide",
    );
}

#[test]
fn round2_int_predicates() {
    let core = elaborate_spec("machine Byte { tapes { x: Int } rule stay { x: v => v } }")
        .expect("integer");
    let cfg = MetaConfig {
        invariant: Some(format!("x + 1 <= {}", i128::MAX)),
        final_predicate: Some(format!("-x <= {}", i128::MAX)),
        ..MetaConfig::default()
    };
    let meta = emit_meta(&core, "Byte", MetaKind::InvariantProgress, &cfg).expect("predicate");
    check_meta(
        &core,
        &meta,
        &format!(
            "example : ¬ I ⟨⟨{}⟩, ()⟩ := by unfold I; decide
example : ¬ Final __KayoHooks.empty ⟨⟨{}⟩, ()⟩ := by unfold Final; decide
example : I ⟨⟨1⟩, ()⟩ := by unfold I; decide",
            i128::MAX,
            i128::MIN
        ),
    );
}

fn check_meta(core: &kayo_dsl::lang::core_ir::CoreProgram, meta: &str, examples: &str) {
    let output = LeanBackend.emit(core).expect("spec");
    let spec = &output
        .files
        .iter()
        .find(|f| f.path == "Spec.lean")
        .expect("Lean")
        .contents;
    let mut child = Command::new("lean")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude"))
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Lean");
    writeln!(
        child.stdin.take().expect("stdin"),
        "{spec}\n{}\nopen ByteMetaInvariantProgress
{examples}",
        meta.lines().skip(2).collect::<Vec<_>>().join("\n")
    )
    .expect("write");
    let result = child.wait_with_output().expect("check");
    assert!(
        result.status.success(),
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn sub_and_mul_i64() {
    check(
        "test limits {
        let min: I64 = 0 - 9223372036854775807 - 1;
        ((I64::checked_sub(min, 1), I64::saturating_sub(min, 1)),
        (I64::checked_mul(min, -1), I64::saturating_mul(min, -1)))
    }",
        "tuple(tuple(none, int(-9223372036854775808)), tuple(none, int(9223372036854775807)))",
        ARITH,
    );
}

#[test]
fn unknown_width_operation_is_refused() {
    let src = "test bad { I64::unknown(4, 5) }";
    for &leg in ARITH {
        let result = evaluate_leg(leg, src);
        assert!(
            matches!(&result, CanonicalOutcome::Refused {code, ..} if code == "unknown-width-op"),
            "{leg:?}: {result:?}"
        );
    }
}

#[test]
fn round2_int_boundaries() {
    for body in ["x + 1", "-(0 - x - 1)"] {
        let src = format!(
            "fn f(x: Int) -> Int {{ {body} }} test t {{ f({}) }}",
            i128::MAX
        );
        for leg in CompareLeg::CANONICAL {
            if leg == CompareLeg::KoreLean
                && kayo_dsl::lang::compare::resolve_kore_lean_binary().is_none()
            {
                continue;
            }
            assert_eq!(
                evaluate_leg(leg, &src),
                CanonicalOutcome::Finished {
                    value: "int(170141183460469231731687303715884105728)".into()
                },
                "{leg:?} {body}"
            );
        }
    }
}

const EXEC: &[CompareLeg] = &[CompareLeg::CoreEval, CompareLeg::Symbolic];

#[test]
fn round3_nested_resource_aliases() {
    for kind in ["linear", "affine"] {
        for (pat, value) in [
            ("E::A(whole @ t)", "E::A(a)"),
            ("whole @ E::A(t)", "E::A(a)"),
            ("G::A(whole @ t)", "G::A(a)"),
            ("G::A(Option::Some(whole @ t))", "G::A(Option::Some(a))"),
            ("Boxed { item: whole @ t }", "new Boxed { item: a }"),
            ("F::B { item: whole @ t }", "F::B { item: a }"),
            ("Option::Some(whole @ t)", "Option::Some(a)"),
            ("Result::Ok(whole @ t)", "Result::Ok(a)"),
            ("Result::Err(whole @ t)", "Result::Err(a)"),
            ("[whole @ t]", "[a]"),
            ("(E::A(whole @ t), _)", "(E::A(a), 1)"),
            ("E::A(t) | E::A(whole @ t)", "E::A(a)"),
        ] {
            for body in [
                format!("let {pat} = {value}; (whole, t)"),
                format!("match ({value}) {{ {pat} => (whole, t) }}"),
            ] {
                let src = format!(
                    "{kind} struct Ticket {{ id: Int }} enum E {{ A(Ticket) }} enum F {{ B {{ item: Ticket }} }} enum G<T> {{ A(T) }} struct Boxed<T> {{ item: T }}
                    machine Tickets emits Ticket {{ tapes {{ a: Ticket, b: Ticket }}
                    rule change() {{ a: a => w2, b: b => t2 }} where {{ emit b; let (w2, t2) = {{ {body} }}; }} }}"
                );
                let err = elaborate_spec(&src).expect_err("resource alias");
                assert_eq!(err.refusal_code(), Some("linear-at-alias"), "{err}: {src}");
            }
        }
        check(&format!("{kind} struct Ticket {{ id: Int }} enum E {{ A(Ticket) }}
            machine Tickets {{ tapes {{ a: Ticket, b: Ticket }}
            rule change() {{ a: a => b, b: b => t }} where {{ let E::A(t) = E::A(a); }} }}
            test t {{ let tr = Tickets::init({{a: new Ticket {{id: 1}}, b: new Ticket {{id: 2}}}}).change();
                (tr.last.tapes.a.id, tr.last.tapes.b.id) }}"),"tuple(int(2), int(1))",EXEC);
    }
}

#[test]
fn round3_directional_arithmetic() {
    for (width, expr, y, code) in [
        ("I64", "x - y", "-1", "int-overflow"),
        ("Int", "x - y", "-1", "int-overflow"),
        ("Int", "(-x - 1) + y", "-1", "int-underflow"),
        ("Int", "x * y", "-2", "int-underflow"),
        ("U8", "y - x", "1", "int-underflow"),
        ("I64", "x * y", "-2", "int-underflow"),
        ("U16", "x + y", "1", "int-overflow"),
        ("U32", "y - x", "1", "int-underflow"),
        ("U64", "y * x", "2", "int-overflow"),
        ("I64", "(-x - 1) / y", "-1", "int-overflow"),
        ("Int", "-(-x - 1)", "0", "int-overflow"),
    ] {
        let max = match width {
            "I64" => i128::from(i64::MAX),
            "U64" => i128::from(u64::MAX),
            "U32" => i128::from(u32::MAX),
            "U16" => i128::from(u16::MAX),
            "U8" => i128::from(u8::MAX),
            _ => i128::MAX,
        };
        let src = format!(
            "fn f(x: {width}, y: {width}) -> {width} {{ {expr} }} test t {{ f({max}, {y}) }}"
        );
        let expected = if width == "Int" {
            let n = match expr {
                "x * y" => "-340282366920938463463374607431768211454",
                "(-x - 1) + y" => "-170141183460469231731687303715884105729",
                _ => "170141183460469231731687303715884105728",
            };
            CanonicalOutcome::Finished {
                value: format!("int({n})"),
            }
        } else {
            CanonicalOutcome::Refused {
                phase: kayo_dsl::lang::compare::RefusalPhase::Runtime,
                code: code.into(),
            }
        };
        for leg in CompareLeg::CANONICAL {
            if leg == CompareLeg::KoreLean
                && kayo_dsl::lang::compare::resolve_kore_lean_binary().is_none()
            {
                continue;
            }
            assert_eq!(evaluate_leg(leg, &src), expected, "{leg:?} {src}");
        }
    }
}

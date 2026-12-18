//! Regression cases for compose lowering and Lean arithmetic.
#![forbid(unsafe_code)]
use kayo_dsl::lang::{
    ast::Linearity,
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
        compose Tickets {{ tapes {{ a: Ticket, b: Ticket, }} step duplicate() {{ {body} }} }}"
        )
    };
    for (body, code) in [
        ("b = a;", "linear-unconsumed"),
        ("discard(a);", "linear-cannot-discard"),
        ("let tmp = a; a = a; b = tmp;", "linear-already-consumed"),
        ("if true { b = a; };", "linear-unconsumed"),
        (
            "match (true) { true => { b = a; }, false => {}, };",
            "linear-unconsumed",
        ),
        (
            "let tmp = a; if true { a = tmp; } else { discard(tmp); };",
            "linear-cannot-discard",
        ),
    ] {
        let err = elaborate_spec(&spec(body)).expect_err(body);
        assert_eq!(err.refusal_code(), Some(code), "{body}: {err}");
    }
    let swap = "let tmp = a; a = b; b = tmp;";
    let core = elaborate_spec(&spec(swap)).expect("swap");
    assert_eq!(
        core.structs.last().expect("frame").linearity,
        Linearity::Linear
    );
    let src = spec(&format!("if true {{ {swap} }};"))
        + " test swap { let tr = Tickets::init({a: new Ticket { id: 1 }, b: new Ticket { id: 2 }}).duplicate(); (tr.last.tapes.a.id, tr.last.tapes.b.id) }";
    check(&src, "tuple(int(2), int(1))", FOUR);
}

#[test]
fn affine_tapes() {
    let spec = |body: &str| {
        format!(
            "affine struct Pass {{ id: Int, }}
        compose Passes {{ tapes {{ a: Pass, b: Pass, }} step change(p: Pass) {{ {body} }} }}"
        )
    };
    for body in [
        "b = a; a = p;",
        "discard(a); b = p;",
        "discard(a); discard(b); b = p;",
    ] {
        assert!(elaborate_spec(&spec(body)).is_err(), "{body}");
    }
    let core = elaborate_spec(&spec("discard(a); a = p;")).expect("replace");
    assert_eq!(
        core.structs.last().expect("frame").linearity,
        Linearity::Affine
    );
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
        invariant: Some("x + 1 > 0".into()),
        final_predicate: Some("-x > 0".into()),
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
fn signed_bits_and_shifts() {
    check(
        "fn bits(x: Int, u: U8) -> (Int, U8) { (x & 1, u << 8) } test bitops { bits(-1, 1) }",
        "tuple(int(1), int(0))",
        ARITH,
    );
}

#[test]
fn wrapping_int_operands() {
    check(
        "fn wrap(a: Int, b: Int) -> U64 { U64::wrapping_add(a, b) }
         test t { (wrap(18446744073709551615, 1), wrap(-2, 1)) }",
        "tuple(int(0), int(18446744073709551615))",
        ARITH,
    );
}

#[test]
fn checked_i64() {
    check(
        "test limits { (I64::checked_add(9223372036854775807, 1), I64::saturating_add(9223372036854775807, 1)) }",
        "tuple(none, int(9223372036854775807))",
        ARITH,
    );
}

#[test]
fn nested_emit() {
    check(
        "compose Events emits Int {
        tapes { x: U64, }
        step send(flag: Bool) { if flag { emit 1; }; x = x + 1; }
        step choose(flag: Bool) { match (flag) { true => { if flag { emit 2; }; }, false => {}, }; }
    }
    test events {
        let a = Events::init({x: 0}).send(true);
        let b = a.send(false);
        let c = b.choose(true);
        ((a.last.event, b.last.event), (c.last.event, c.last.tapes.x))
    }",
        "tuple(tuple(some(int(1)), none), tuple(some(int(2)), int(2)))",
        FOUR,
    );
}

#[test]
fn while_captures() {
    check("compose Counter {
        tapes { x: U64, }
        step advance(limit: U64) { while (x < limit) { x = x + 1; }; }
        step more(n: U64) { let end = x + n; while (x < end) { x = x + 1; }; }
    }
    test count { let t = Counter::init({x: 0}).advance(3); (t.last.tapes.x, t.more(2).last.tapes.x) }",
    "tuple(int(3), int(5))", FOUR);
}

#[test]
fn while_captures_inferred_width_call() {
    check(
        "compose Counter {
            tapes { x: U64, }
            step advance(n: U64) {
                let end = U64::wrapping_add(x, n);
                while (x < end) { x = x + 1; };
            }
        }
        test count { Counter::init({x: 1}).advance(3).last.tapes.x }",
        "int(4)",
        FOUR,
    );
}

#[test]
fn resource_joins_and_loop_back_edges() {
    let spec = |body: &str| {
        format!(
            "linear struct Ticket {{ id: Int, }}
        compose Store {{ tapes {{ a: Ticket, b: Ticket, }} step change(flag: Bool) {{ {body} }} }}"
        )
    };
    for body in [
        "let t = a; if flag { a = t; };",
        "let t = a; match (flag) { true => { a = t; }, false => {}, };",
        "let t = a; while (flag) { a = t; }; a = t;",
        "let a = b; b = new Ticket { id: 1 };",
    ] {
        let err = elaborate_spec(&spec(body)).expect_err(body);
        assert!(
            err.refusal_code().is_some_and(|s| s.starts_with("linear-")),
            "{body}: {err}"
        );
    }
    for body in [
        "let t = a; if flag { a = t; } else { a = t; };",
        "match (flag) { true => { let t = a; a = b; b = t; }, false => {}, };",
        "while (flag) { let t = a; a = b; b = t; };",
    ] {
        elaborate_spec(&spec(body)).unwrap_or_else(|err| panic!("{body}: {err}"));
    }
}

#[test]
fn optional_event_run_and_loop() {
    check(
        "compose Batch emits U64 {
        tapes { x: U64, }
        run { if x == 0 { emit x; }; x = x + 1; }
    }
    compose Count emits U64 {
        tapes { x: U64, }
        step advance(n: U64) {
            let limit = x + n;
            while (x < limit) { x = x + 1; if x == 2 { emit x; }; };
        }
    }
    test events {
        let a = Batch::run({x: 0});
        let b = Batch::run({x: 3});
        let c = Count::init({x: 0}).advance(3);
        ((a.last.event, b.last.event), (c.last.event, c.last.tapes.x))
    }",
        "tuple(tuple(some(int(0)), none), tuple(some(int(2)), int(3)))",
        FOUR,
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
fn round2_at_alias() {
    for kind in ["linear", "affine"] {
        let src = format!(
            "{kind} struct Ticket {{ id: Int }}
            compose Tickets emits Ticket {{ tapes {{ a: Ticket, b: Ticket }}
            step change() {{ emit b; let whole @ t = a; a = whole; b = t; }} }}"
        );
        let err = elaborate_spec(&src).expect_err(kind);
        assert_eq!(err.refusal_code(), Some("linear-at-alias"), "{err}");
    }
}

#[test]
fn round2_tuple_receiver() {
    check(
        "compose Events emits Int {
        tapes { x: U64 }
        step send(flag: Bool) { if flag { emit 1; }; x = x + 1; }
    }
    test t { let (a, k) = (Events::init({x: 0}), 1);
        let b = a.send(false); (b.last.event, b.last.tapes.x) }",
        "tuple(none, int(1))",
        FOUR,
    );
}

#[test]
fn round2_arm_capture() {
    check(
        "compose Counter {
        tapes { x: U64 }
        step advance(n: Option<U64>) {
            match (n) {
                Option::Some(limit) => { while (x < limit) { x = x + 1; }; },
                Option::None => {},
            };
        }
    }
    test t { Counter::init({x: 0}).advance(Option::Some(3)).last.tapes.x }",
        "int(3)",
        FOUR,
    );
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
                CanonicalOutcome::Refused {
                    phase: kayo_dsl::lang::compare::RefusalPhase::Runtime,
                    code: "int-overflow".into()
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
                format!("let {pat} = {value}; a = whole; b = t;"),
                format!("match ({value}) {{ {pat} => {{ a = whole; b = t; }}, }};"),
            ] {
                let src=format!("{kind} struct Ticket {{ id: Int }} enum E {{ A(Ticket) }} enum F {{ B {{ item: Ticket }} }} enum G<T> {{ A(T) }} struct Boxed<T> {{ item: T }}
                    compose Tickets emits Ticket {{ tapes {{ a: Ticket, b: Ticket }}
                    step change() {{ emit b; {body} }} }}");
                let err = elaborate_spec(&src).expect_err("resource alias");
                assert_eq!(err.refusal_code(), Some("linear-at-alias"), "{err}: {src}");
            }
        }
        check(&format!("{kind} struct Ticket {{ id: Int }} enum E {{ A(Ticket) }}
            compose Tickets {{ tapes {{ a: Ticket, b: Ticket }}
            step change() {{ let E::A(t) = E::A(a); a = b; b = t; }} }}
            test t {{ let tr = Tickets::init({{a: new Ticket {{id: 1}}, b: new Ticket {{id: 2}}}}).change();
                (tr.last.tapes.a.id, tr.last.tapes.b.id) }}"),"tuple(int(2), int(1))",EXEC);
    }
}

#[test]
fn round3_aggregate_receivers() {
    for prefix in [
        "let pair = (init, 1); let (a, k) = pair;",
        "let pair = (init, 1); let a = pair.0;",
        "let rec = new R { trace: init }; let R { trace: a } = rec;",
        "let rec = new R { trace: init }; let { trace: a } = rec;",
        "let pair = (new R { trace: init }, 1); let ({trace: a}, _) = pair;",
        "let pair = if true { (init, 1) } else { (init, 2) }; let (a, _) = pair;",
        "let rec = match (init, 1) { (tr, _) => new R { trace: tr } }; let a = rec.trace;",
        "let a = { let pair = (init, 1); pair.0 };",
    ] {
        let prefix = prefix.replace("init", "Events::init({x: 0})");
        check(
            &format!(
                "compose Events emits Int {{ tapes {{ x: U64 }}
            step send(flag: Bool) {{ if flag {{ emit 1; }}; x = x + 1; }} }}
            struct R {{ trace: Trace<Events> }}
            test t {{ {prefix} let b = a.send(false); (b.last.event, b.last.tapes.x) }}"
            ),
            "tuple(none, int(1))",
            EXEC,
        );
    }
}

#[test]
fn round3_loop_captures() {
    for (ty, arg, pat, limit) in [
        ("E", "E::A(3)", "E::A(limit)", "limit"),
        ("E", "E::A(3)", "E::A(limit @ y)", "limit"),
        ("R", "new R {limit: 3}", "all @ R { limit }", "limit"),
        ("R", "new R {limit: 3}", "all @ R { limit }", "all.limit"),
    ] {
        check(
            &format!(
                "enum E {{ A(U64) }} struct R {{ limit: U64 }}
            compose Counter {{ tapes {{ x: U64 }}
                step advance(n: {ty}) {{ match (n) {{
                    {pat} => {{ while (x < {limit}) {{ x = x + 1; }}; }},
                }}; }}
            }}
            test t {{ Counter::init({{x: 0}}).advance({arg}).last.tapes.x }}"
            ),
            "int(3)",
            EXEC,
        );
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
        ("U32", "(-x - 1) - y", "1", "int-underflow"),
        ("U64", "y * x", "2", "int-overflow"),
        ("I64", "(-x - 1) / y", "-1", "int-overflow"),
        ("Int", "-(-x - 1)", "0", "int-overflow"),
    ] {
        let src = format!(
            "fn f(x: Int, y: {width}) -> Int {{ {expr} }} test t {{ f({}, {y}) }}",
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
                CanonicalOutcome::Refused {
                    phase: kayo_dsl::lang::compare::RefusalPhase::Runtime,
                    code: code.into(),
                },
                "{leg:?} {src}"
            );
        }
    }
}

#[test]
fn round4_trace_sources() {
    for prefix in [
        "let [a] = [init];",
        "let [a, ..] = List::concat([], [init]);",
        "let xs = [init]; let a = xs.first;",
        "let a = [init].last;",
        "let Option::Some(a) = List::get([init], 0);",
        "let Option::Some(a) = List::first([init]);",
        "let Option::Some(a) = List::last([init]);",
        "let a = List::get_or([init], 0, init);",
        "let E::A(a) = E::A(init);",
        "let a = match E::A(init) { E::A(t) => t, E::B { trace } => trace };",
        "let a = match (if true { E::B { trace: init } } else { E::A(init) }) { E::A(t) | E::B { trace: t } => t };",
        "let Option::Some(a) = if true { Option::Some(init) } else { Option::None };",
        "let Result::Err(a) = if false { Result::Ok(1) } else { Result::Err(init) };",
        "let r = make(); let a = r.trace;",
        "let {trace: a} = make();",
        "let [E::A(a)] = many();",
        "let a = match many() { [E::A(t)] => t, _ => init };",
    ] {
        let prefix = prefix.replace("init", "Events::init({x: 0})");
        let src = format!(
            "compose Events emits Int {{ tapes {{ x: U64 }}
            step send(flag: Bool) {{ if flag {{ emit 1; }}; x = x + 1; }} }}
            struct R {{ trace: Trace<Events> }}
            enum E {{ A(Trace<Events>), B {{trace: Trace<Events>}} }}
            query make() -> R {{ new R {{ trace: Events::init({{x: 0}}) }} }}
            query many() -> List<E> {{ [E::A(make().trace)] }}
            test t {{ {prefix} let b = a.send(false); (b.last.event, b.last.tapes.x) }}"
        );
        check(&src, "tuple(none, int(1))", EXEC);
    }
}

#[test]
fn round4_loop_captures() {
    for body in [
        "match (List::get([n], 0)) { Option::Some(limit) => { LOOP }, Option::None => {} };",
        "let limit = List::get_or([n], 0, n); LOOP",
        "let Option::Some(limit) = List::first([n, 1]); LOOP",
        "let Option::Some(limit) = List::last([1, n]); LOOP",
        "match (List::concat([n], [])) { [limit] => { LOOP }, _ => {} };",
        "let [(limit, _)] = List::concat([], [(n, 1)]); LOOP",
        "match (Map::get(Map::insert(Map::empty(), 0, n), 0)) { Option::Some(limit) => { LOOP }, Option::None => {} };",
    ] {
        let body = body.replace("LOOP", "while (x < limit) { x = x + 1; };");
        check(
            &format!(
                "compose Counter {{ tapes {{ x: U64 }}
            step advance(n: U64) {{ {body} }} }}
            test t {{ Counter::init({{x: 0}}).advance(3).last.tapes.x }}"
            ),
            "int(3)",
            EXEC,
        );
    }
}

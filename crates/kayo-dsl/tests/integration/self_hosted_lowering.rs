//! End-to-end differential parity between self-hosted `lower_kayo_to_core` + `eval_core_dump`
//! and `eval_kayo_source`.

use kayo_dsl::lang::{
    compile_project_or_path,
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage, eval_program_all_tests},
    core_ir::CoreProgram,
};
use std::collections::BTreeMap;
use std::path::Path;

fn call_str_fn(core: &CoreProgram, fn_name: &str, arg: &str) -> Result<String, String> {
    let hooks = BTreeMap::new();
    match eval_fn_with_coverage(core, fn_name, vec![Val::Str(arg.to_owned())], &hooks).0 {
        EvalOutcome::Finished(Val::Ok(inner)) => match *inner {
            Val::Str(s) => Ok(s),
            other => panic!("expected Str inside Ok, got {other:?}"),
        },
        EvalOutcome::Finished(Val::Err(inner)) => match *inner {
            Val::Str(s) => Err(s),
            other => panic!("expected Str inside Err, got {other:?}"),
        },
        other => panic!("unexpected eval outcome for {fn_name}: {other:?}"),
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end differential lowering parity matrix across all surface constructs and IR self-tests"
)]
fn self_hosted_lower_to_core_matches_eval_kayo_source() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lang_core =
        compile_project_or_path(&root.join("semantics/kayo-lang/spec/kayo.toml"))
            .expect("compile kayo-lang")
            .core;
    let ir_core =
        compile_project_or_path(&root.join("semantics/kayo-lang-ir/kayo.toml"))
            .expect("compile kayo-lang-ir")
            .core;

    let cases = [
        (
            "arith_and_fn",
            "fn add(a: U8, b: U8) -> U8 { a + b } test t { add(20, 22) }",
        ),
        (
            "adt_and_struct_update",
            "struct Pair { x: Int, y: Int } enum Msg { Inc(Int), Zero } fn step(p: Pair, m: Msg) -> Pair { match m { Msg::Inc(d) => new Pair { ..p, x: p.x + d }, Msg::Zero => new Pair { x: 0, y: 0 } } } test t { step(new Pair { x: 10, y: 20 }, Msg::Inc(5)).x }",
        ),
        (
            "consts_and_patterns",
            "const BASE: Int = 100; fn f(p: (Int, Int)) -> Int { match p { (x, x) => BASE + x, (a, b) => a + b } } test t { (f((7, 7)), f((3, 4))) }",
        ),
        (
            "requires_and_decreases",
            "#[decreases(n)] fn fact(n: Int) -> Int requires n >= 0 { if n == 0 { 1 } else { n * fact(n - 1) } } test t { fact(5) }",
        ),
        (
            "wrapping_u8",
            "test t { U8::wrapping_add(250, 10) }",
        ),
        (
            "div_by_zero_refusal",
            "fn d(a: Int, b: Int) -> Int { a / b } test t { d(10, 0) }",
        ),
        (
            "requires_refusal",
            "fn pos(x: Int) -> Int requires x > 0 { x } test t { pos(0) }",
        ),
        (
            "mixed_width_bool_fn",
            "fn f(a: U8, b: U16) -> Bool { a + 1 == 0 && b + 1 == 0 } test t { f(255, 0) }",
        ),
        (
            "mixed_width_bool_fn_ok",
            "fn f(a: U8, b: U16) -> Bool { a + 1 == 0 || b + 1 == 256 } test t { f(7, 255) }",
        ),
        (
            "or_pattern_shared_binder",
            "fn f(b: Bool) -> Int { match (b, 7) { (true, x) | (false, x) => x } } test t { f(false) }",
        ),
        (
            "outer_param_shadowed_by_arm",
            "fn f(x: U8) -> U8 { match 3 { x => x } } test t { f(5) }",
        ),
        (
            "let_shadowing",
            "test t { let x = 1; let x = x + 1; x }",
        ),
        (
            "guarded_match",
            "fn g(n: Int) -> Int { match n { k where { requires k > 2; } => k * 10, k where { requires k > 0; } => k, _ => 0 } } test t { (g(5), (g(1), g(0))) }",
        ),
        (
            "generic_id_preserves_tag",
            "fn id<T>(x: T) -> T { x } test t { let a: U8 = 7; id(a) == a }",
        ),
        (
            "triple_index",
            "fn f(p: (Int, Bool, Int)) -> Int { if p.1 { p.2 } else { p.0 } } test t { f((1, true, 3)) }",
        ),
        (
            "list_spread",
            "fn f(xs: List<U8>) -> List<U8> { [1, xs @ .., 9] } test t { f([2, 3]) }",
        ),
        (
            "option_try",
            "fn f(o: Option<Int>) -> Option<Int> { let v = o?; Option::Some(v + 1) } test t { (f(Option::Some(1)), f(Option::None)) }",
        ),
    ];

    let parity = |name: &str, src: &str| -> Result<String, String> {
        let direct = call_str_fn(&lang_core, "eval_kayo_source", src);
        let lowered = call_str_fn(&lang_core, "lower_kayo_to_core", src)
            .unwrap_or_else(|e| panic!("lower_kayo_to_core failed on {name}: {e}"));
        let via_core = call_str_fn(&ir_core, "eval_core_dump", &lowered);
        assert_eq!(
            via_core, direct,
            "parity mismatch on `{name}`:\nlowered={lowered}\ndirect={direct:?}\nvia_core={via_core:?}"
        );
        direct
    };

    for (name, src) in cases {
        let _ = parity(name, src);
    }

    let pinned: [(&str, &str, Result<&str, &str>); 4] = [
        (
            "sext_amount_is_u32",
            "test t { U8::sext(1, 256) }",
            Ok("int(1)"),
        ),
        (
            "generic_call_literal_width",
            "fn same<T>(a: T, b: T) -> Bool { a == b } test t { let a: U8 = 1; same(a, 1) }",
            Ok("bool(true)"),
        ),
        (
            "bits_binder_width",
            "test t { let x: U8 = 1; match x { bits![hi: 4, lo: 4] => lo == 1, _ => false } }",
            Ok("bool(true)"),
        ),
        (
            "guard_runtime_refusal",
            "fn g(n: Int) -> Int { match n { k where { requires 10 / k > 1; } => 1, _ => 0 } } test t { g(0) }",
            Err("div-by-zero"),
        ),
    ];

    for (name, src, expected) in pinned {
        let got = parity(name, src);
        assert_eq!(
            got.as_deref().map_err(String::as_str),
            expected,
            "unexpected result on `{name}`"
        );
    }

    let ir_tests = eval_program_all_tests(&ir_core);
    for required in [
        "machine_try_none_rolls_back_rule",
        "full_program_installs_test_hook_binds",
        "generic_param_keeps_width_tag",
        "saturating_int_is_unbounded",
        "non_bool_conditions_refuse",
    ] {
        let outcome = ir_tests
            .iter()
            .find(|(n, _)| n == required)
            .map_or_else(
                || panic!("kayo-lang-ir self-test `{required}` missing"),
                |(_, o)| o,
            );
        assert!(
            matches!(outcome, EvalOutcome::Finished(_)),
            "kayo-lang-ir self-test `{required}` failed: {outcome:?}"
        );
    }
}

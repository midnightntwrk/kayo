//! End-to-end differential parity between self-hosted `lower_kayo_to_core` + `eval_core_dump`
//! and `eval_kayo_source`.

use kayo_dsl::lang::{
    compile_project_or_path,
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage},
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
    ];

    for (name, src) in cases {
        let direct = call_str_fn(&lang_core, "eval_kayo_source", src);
        let lowered = call_str_fn(&lang_core, "lower_kayo_to_core", src)
            .unwrap_or_else(|e| panic!("lower_kayo_to_core failed on {name}: {e}"));
        let via_core = call_str_fn(&ir_core, "eval_core_dump", &lowered);
        assert_eq!(
            via_core, direct,
            "parity mismatch on `{name}`:\nlowered={lowered}\ndirect={direct:?}\nvia_core={via_core:?}"
        );
    }
}

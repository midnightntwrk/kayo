//! End-to-end differential parity between self-hosted `lower_kayo_to_core` + `eval_core_dump`
//! and `eval_kayo_source`.

use kayo_dsl::lang::{
    core_eval::{EvalOutcome, Val, eval_fn_with_coverage, eval_program_all_tests},
    core_ir::CoreProgram,
    elaborate_project_or_path,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

fn call_str_fn(core: &CoreProgram, fn_name: &str, arg: &str) -> Result<String, String> {
    let hooks = BTreeMap::new();
    match eval_fn_with_coverage(core, fn_name, vec![Val::str(arg)], &hooks).0 {
        EvalOutcome::Finished(Val::Ok(inner)) => match *inner {
            Val::Str(s) => Ok(s.to_string()),
            other => panic!("expected Str inside Ok, got {other:?}"),
        },
        EvalOutcome::Finished(Val::Err(inner)) => match *inner {
            Val::Str(s) => Err(s.to_string()),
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
        elaborate_project_or_path(&root.join("semantics/kayo-lang/spec/kayo.toml"))
            .expect("elaborate kayo-lang");
    let ir_core =
        elaborate_project_or_path(&root.join("semantics/kayo-lang-ir/kayo.toml"))
            .expect("elaborate kayo-lang-ir");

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
        "keys_follow_declaration_order",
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

fn try_str_fn(core: &CoreProgram, fn_name: &str, arg: &str) -> Result<String, String> {
    let hooks = BTreeMap::new();
    match eval_fn_with_coverage(core, fn_name, vec![Val::str(arg)], &hooks).0 {
        EvalOutcome::Finished(Val::Ok(inner)) => match *inner {
            Val::Str(s) => Ok(s.to_string()),
            other => Err(format!("non-Str payload {other:?}")),
        },
        EvalOutcome::Finished(Val::Err(inner)) => Err(format!("{inner:?}")),
        other => Err(format!("{other:?}")),
    }
}

fn eval_dump(ir_core: &CoreProgram, dump: &str) -> EvalOutcome {
    let hooks = BTreeMap::new();
    eval_fn_with_coverage(ir_core, "eval_core_dump", vec![Val::str(dump)], &hooks).0
}

fn mirror_source(root: &Path, stem: &str) -> Option<PathBuf> {
    [
        root.join("semantics/kayo-lang/corpus"),
        root.join("semantics/kayo-lang-ir/examples"),
    ]
    .into_iter()
    .map(|dir| dir.join(format!("{stem}.kayo")))
    .find(|path| path.is_file())
}

#[test]
fn self_hosted_lowering_matches_pinned_core_mirrors() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lang_core =
        elaborate_project_or_path(&root.join("semantics/kayo-lang/spec/kayo.toml"))
            .expect("elaborate kayo-lang");
    let ir_core =
        elaborate_project_or_path(&root.join("semantics/kayo-lang-ir/kayo.toml"))
            .expect("elaborate kayo-lang-ir");
    let mut pinned: Vec<PathBuf> = fs::read_dir(root.join("semantics/kayo-lang-ir/corpus"))
        .expect("read kayo-lang-ir corpus")
        .map(|entry| entry.expect("corpus entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "core"))
        .collect();
    pinned.sort();

    // Ratcheted strictly: every pinned pure .core mirror that lowers must agree with self-hosted lowering.
    let known_hm_inference_gaps: &[&str] = &[];

    let mut compared = 0_usize;
    let mut identical = 0_usize;
    let mut unlowered = Vec::new();
    let mut drift = Vec::new();
    let mut fixed_gaps = Vec::new();
    for path in &pinned {
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .expect("utf-8 corpus name");
        let Some(source) = mirror_source(&root, stem) else {
            continue;
        };
        let src = fs::read_to_string(&source).expect("mirror source");
        let dump = fs::read_to_string(path).expect("pinned dump");
        let lowered = match try_str_fn(&lang_core, "lower_kayo_to_core", &src) {
            Ok(lowered) => lowered,
            Err(reason) => {
                unlowered.push(format!("{stem}: {reason}"));
                continue;
            }
        };
        compared += 1;
        if lowered.split_whitespace().eq(dump.split_whitespace()) {
            identical += 1;
        }
        let want = eval_dump(&ir_core, &dump);
        let got = eval_dump(&ir_core, &lowered);
        let is_known_gap = known_hm_inference_gaps.contains(&stem);
        if want != got {
            if !is_known_gap {
                drift.push(format!(
                    "{stem}:\n  pinned={want:?}\n  relowered={got:?}\n  lowered={lowered}"
                ));
            }
        } else if is_known_gap {
            fixed_gaps.push(stem.to_owned());
        }
    }

    eprintln!(
        "self-hosted lowering vs pinned .core mirrors: {compared} compared, {identical} token-identical, {} known HM gaps, {} not lowered",
        known_hm_inference_gaps.len(),
        unlowered.len()
    );
    for reason in &unlowered {
        eprintln!("  not lowered: {reason}");
    }
    assert!(
        compared > 0,
        "no pinned .core mirror could be re-lowered: {unlowered:#?}"
    );
    assert!(
        drift.is_empty(),
        "self-hosted lowering drifted from {} pinned .core mirror(s):\n{}",
        drift.len(),
        drift.join("\n")
    );
    assert!(
        fixed_gaps.is_empty(),
        "remove newly fixed cases from KNOWN_HM_INFERENCE_GAPS: {fixed_gaps:?}"
    );
}

#[test]
fn self_hosted_hm_inference_matches_rust_on_conversions_builtins_and_binders() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lang_core =
        elaborate_project_or_path(&root.join("semantics/kayo-lang/spec/kayo.toml"))
            .expect("elaborate kayo-lang");
    let ir_core =
        elaborate_project_or_path(&root.join("semantics/kayo-lang-ir/kayo.toml"))
            .expect("elaborate kayo-lang-ir");

    let cases: &[(&str, &str)] = &[
        (
            "conv_u64_to_u8_list",
            "fn f(a: U64) -> Bool { [U64::to_u8(a), 7] == [5, 7] }\ntest t { f(5) }\n",
        ),
        (
            "conv_u64_to_u8_option",
            "fn f(a: U64) -> Bool { Option::Some(U64::to_u8(a)) == Option::Some(5) }\ntest t { f(5) }\n",
        ),
        (
            "conv_u64_to_u8_tuple",
            "fn f(a: U64) -> Bool { (U64::to_u8(a), 1) == (5, 1) }\ntest t { f(5) }\n",
        ),
        (
            "conv_u8_to_u32_list",
            "fn f(a: U8) -> Bool { [U8::to_u32(a), 300] == [5, 300] }\ntest t { f(5) }\n",
        ),
        (
            "conv_u8_to_u32_set",
            "fn f(a: U8) -> Bool { Set::contains(Set::insert(Set::empty(), U8::to_u32(a)), 5) }\ntest t { f(5) }\n",
        ),
        (
            "conv_u64_to_u8_let_lit",
            "fn f(a: U64) -> Bool { let i = 5; U64::to_u8(a) == i }\ntest t { f(5) }\n",
        ),
        (
            "conv_u64_to_u8_map_key",
            "fn f(a: U64) -> Bool { Map::get_or(Map::insert(Map::empty(), U64::to_u8(a), true), 5, false) }\ntest t { f(5) }\n",
        ),
        (
            "str_len_let_lit",
            "fn f(s: Str) -> Bool { let n = 3; Str::len(s) == n }\ntest t { f(\"abc\") }\n",
        ),
        (
            "bytes_len_let_lit",
            "fn f(b: Bytes) -> Bool { let n = 2; Bytes::len(b) == n }\ntest t { f(Bytes::zeros(2)) }\n",
        ),
        (
            "checked_add_option_let_lit",
            "fn f(a: U8) -> Bool { let x = 11; U8::checked_add(a, 10) == Option::Some(x) }\ntest t { f(1) }\n",
        ),
        (
            "repeated_pattern_binder",
            "fn f(a: U8) -> Bool { match (a, 7) { (x, x) => true, _ => false } }\ntest t { f(7) }\n",
        ),
        (
            "outer_let_shadowing_no_false_unify",
            "fn f(a: U32) -> U32 { let x: U8 = 1; let x = 2; x + a }\ntest t { f(300) == 302 }\n",
        ),
        (
            "signed_cmp_and_bits",
            "fn f(a: U32) -> Bool { let b = 5; U32::lt_s(a, b) }\ntest t { f(3) }\n",
        ),
        (
            "anon_struct_let_pat",
            "struct P { y: U8 }\nfn f(p: P) -> Bool { let k = 5; let { y } = p; y == k }\ntest t { f(new P { y: 5 }) }\n",
        ),
        (
            "anon_struct_match_pat",
            "struct P { y: U8 }\nfn f(p: P) -> Bool { match p { { y } => y == 5 } }\ntest t { f(new P { y: 5 }) }\n",
        ),
        (
            "anon_struct_nested_option",
            "struct P { y: U8, z: U32 }\nfn f(o: Option<P>) -> Bool { match o { Option::Some({ y, z }) => y == 5 && z == 300, Option::None => false } }\ntest t { f(Option::Some(new P { y: 5, z: 300 })) }\n",
        ),
    ];

    for (name, src) in cases {
        let rust_core = kayo_dsl::lang::elaborate_spec(src)
            .unwrap_or_else(|e| panic!("{name}: rust elaborate failed: {e:?}"));
        let rust_outcomes = kayo_dsl::lang::core_eval::eval_program_all_tests(&rust_core);
        assert_eq!(
            rust_outcomes,
            vec![("t".to_owned(), EvalOutcome::Finished(Val::Bool(true)))],
            "{name}: expected Rust to evaluate test `t` to true"
        );
        let lowered = try_str_fn(&lang_core, "lower_kayo_to_core", src)
            .unwrap_or_else(|e| panic!("{name}: self-hosted lowering failed: {e}"));
        let got = eval_dump(&ir_core, &lowered);
        assert_eq!(
            got,
            EvalOutcome::Finished(Val::Ok(Box::new(Val::str("bool(true)")))),
            "{name}: self-hosted lowered core did not evaluate to Ok(\"bool(true)\"); got={got:?}\nlowered={lowered}"
        );
    }
}

#![forbid(unsafe_code)]
//! Differential 4-leg verification (`core-eval == native == symbolic == lean`) for production
//! `kayo-lang` features: 256-bit `U256`, `Bytes`, extended `List`/`Map`/casts, multi-head list
//! patterns, N-tuples, `else if`, field shorthand, multi-arg hooks, and `kayo.toml` multi-file
//! projects.

use kayo_dsl::lang::build_spec_component_bytes;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, compare_core_all_tests, evaluate_core_leg_with_hooks,
    lean_toolchain_available,
};
use kayo_dsl::lang::project::load_project;
use kayo_hooks::{ComponentVal, GuestPoolConfig, WasmComponentDispatcher};
use std::fs;
use std::sync::Arc;

fn active_legs() -> Vec<CompareLeg> {
    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    if lean_toolchain_available() {
        legs.push(CompareLeg::Lean);
    }
    legs
}

#[test]
fn multifile_kayo_toml_diamond_imports_and_private_helpers_agree_across_all_legs() {
    let dir = std::env::temp_dir().join(format!("kayo-proj-test-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp project dir");

    fs::write(
        dir.join("kayo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
    )
    .expect("write kayo.toml");

    // `base.kayo` has a private helper `double_u64` used by `quad_u64` AND a test that must be ignored on import!
    fs::write(
        dir.join("base.kayo"),
        r"
        fn double_u64(x: U64) -> U64 { x + x }
        fn quad_u64(x: U64) -> U64 { double_u64(double_u64(x)) }
        test ignored_dep_test { 999 }
        ",
    )
    .expect("write base.kayo");

    fs::write(
        dir.join("mid.kayo"),
        r"
        import base::{quad_u64};
        fn quad_plus_one(x: U64) -> U64 { quad_u64(x) + 1 }
        ",
    )
    .expect("write mid.kayo");

    fs::write(
        dir.join("main.kayo"),
        r"
        import base::{quad_u64};
        import mid::{quad_plus_one};
        test t_one { quad_plus_one(10) }
        test t_two { quad_u64(5) + quad_plus_one(5) }
        ",
    )
    .expect("write main.kayo");

    let proj = load_project(&dir).expect("load_project");
    assert_eq!(proj.manifest.name, "demo");
    assert_eq!(proj.core.tests.len(), 2, "imported tests must be excluded");

    let legs = active_legs();
    let results = compare_core_all_tests(&proj.core, &legs);
    assert_eq!(results.len(), 2);
    for (tname, expected) in [("t_one", "int(41)"), ("t_two", "int(41)")] {
        let (_, outcomes) = results
            .iter()
            .find(|(n, _)| n == tname)
            .expect("test result present");
        for (&leg, out) in outcomes {
            assert_eq!(
                out,
                &CanonicalOutcome::Finished {
                    value: expected.to_owned(),
                },
                "multifile test `{tname}` disagreed on leg `{leg:?}`"
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

fn external_semantics_dir(name: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .join("semantics")
        .join(name)
}

fn verify_live_wasm_component_across_exec_legs(
    proj: &kayo_dsl::lang::project::LoadedProject,
    hook_ns: &str,
    test_name: &str,
    expected_canonical: &str,
) {
    let wasm_hooks = proj
        .load_wasm_hooks()
        .unwrap_or_else(|e| panic!("load wasm component hooks for {}: {e}", proj.manifest.name));
    let runtime = wasm_hooks
        .get(hook_ns)
        .unwrap_or_else(|| panic!("expected compiled component hook `{hook_ns}`"));
    assert!(
        runtime.is_component(),
        "expected `{hook_ns}` in `{}` to be a WebAssembly Component Model binary",
        proj.manifest.name
    );

    // Strip inline test mocks so EVERY leg MUST invoke the real compiled `.component.wasm`!
    let mut t = proj
        .core
        .tests
        .iter()
        .find(|t| t.name == test_name)
        .unwrap_or_else(|| panic!("missing test `{test_name}`"))
        .clone();
    t.hook_binds.clear();
    let single = proj.core.with_tests(vec![t]).expect("reseal single test");

    for leg in [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic] {
        let out = evaluate_core_leg_with_hooks(leg, &single, &wasm_hooks);
        assert_eq!(
            out,
            CanonicalOutcome::Finished {
                value: expected_canonical.to_owned(),
            },
            "[{}] live Wasm Component `{hook_ns}` test `{test_name}` disagreed on leg `{leg:?}`",
            proj.manifest.name
        );
    }
    eprintln!(
        "  [LIVE COMPONENT] {} `{test_name}` via `{hook_ns}` -> {expected_canonical} (agreed across CoreEval, Native, Symbolic)",
        proj.manifest.name
    );
}

#[test]
fn external_evm_spec_verifies_across_all_legs_and_real_wasm_keccak() {
    let evm_dir = external_semantics_dir("evm");
    if !evm_dir.join("kayo.toml").is_file() {
        eprintln!("skipping external evm test (dir not visible in sandbox): {}", evm_dir.display());
        return;
    }

    let proj = load_project(&evm_dir).expect("load external evm project");
    assert_eq!(proj.manifest.name, "evm");
    assert_eq!(proj.core.tests.len(), 8);

    // 1. Verify REAL compiled `evm_crypto_wasm.component.wasm` computes Ethereum Keccak-256("")
    //    AND Keccak-256("abc") across CoreEval, Native, AND Symbolic with ZERO inline mocks!
    verify_live_wasm_component_across_exec_legs(
        &proj,
        "EvmCrypto",
        "evm_keccak256_empty",
        "int(89477152217924674838424037953991966239322087453347756267410168184682657981552)",
    );
    verify_live_wasm_component_across_exec_legs(
        &proj,
        "EvmCrypto",
        "evm_keccak256_abc",
        "int(35286403120855365962805127237049809881669876751651884979611909062921250761797)",
    );

    // 2. Verify compiling the full multi-file EVM spec itself into a WebAssembly Component
    //    and dynamically linking it against `evm_crypto_wasm.component.wasm` inside `wasmtime`!
    let spec_component_bytes = build_spec_component_bytes(
        &proj.core,
        Some(&proj.manifest.name),
        Some("evm_keccak256_abc"),
        true,
    )
    .expect("compile EVM spec into Wasm Component");
    let crypto_component_bytes = std::fs::read(
        evm_dir.join("hooks/evm-crypto-wasm/evm_crypto_wasm.component.wasm"),
    )
    .expect("read evm_crypto_wasm.component.wasm");
    let crypto_provider = Arc::new(
        WasmComponentDispatcher::from_wasm_bytes(
            &crypto_component_bytes,
            GuestPoolConfig::default(),
        )
        .expect("load crypto provider component"),
    );
    let linked = WasmComponentDispatcher::from_linked_components(
        &spec_component_bytes,
        &[crypto_provider],
        GuestPoolConfig {
            fuel_per_call: 1_000_000_000,
            ..GuestPoolConfig::default()
        },
    )
    .expect("link EVM spec component with crypto provider component");
    let linked_out = linked
        .invoke_typed(Some("runner"), "run-test", &[])
        .expect("run linked EVM component");
    assert_eq!(
        linked_out,
        ComponentVal::String(
            "finished:int(35286403120855365962805127237049809881669876751651884979611909062921250761797)".to_owned()
        )
    );
    eprintln!("  [LINKED SPEC COMPONENT] evm_keccak256_abc -> {linked_out:?}");

    // 3. Verify all 8 EVM tests agree across CoreEval == Native == Symbolic == Lean!
    let legs = active_legs();
    let results = compare_core_all_tests(&proj.core, &legs);
    for (tname, outcomes) in &results {
        let baseline = outcomes.get(&CompareLeg::CoreEval).expect("core_eval");
        assert!(
            matches!(baseline, CanonicalOutcome::Finished { .. }),
            "EVM test `{tname}` did not finish on CoreEval: {baseline:?}"
        );
        for (&leg, out) in outcomes {
            assert_eq!(
                out, baseline,
                "EVM test `{tname}` disagreed on leg `{leg:?}`"
            );
        }
        eprintln!("  EVM `{tname}` -> {baseline:?} (agreed across {legs:?})");
    }
}

fn verify_external_spec_all_legs(
    spec_name: &str,
    expected_tests: usize,
    live_component: Option<(&str, &str, &str)>,
) {
    let dir = external_semantics_dir(spec_name);
    if !dir.join("kayo.toml").is_file() {
        eprintln!(
            "skipping external {spec_name} test (dir not visible in sandbox): {}",
            dir.display()
        );
        return;
    }

    let proj = load_project(&dir).unwrap_or_else(|e| panic!("load external {spec_name} project: {e}"));
    assert_eq!(proj.manifest.name, spec_name);
    assert_eq!(
        proj.core.tests.len(),
        expected_tests,
        "expected {expected_tests} executable tests in {spec_name}"
    );

    if let Some((hook_ns, tname, expected)) = live_component {
        verify_live_wasm_component_across_exec_legs(&proj, hook_ns, tname, expected);
    }

    let legs = active_legs();
    let results = compare_core_all_tests(&proj.core, &legs);
    for (tname, outcomes) in &results {
        let baseline = outcomes.get(&CompareLeg::CoreEval).expect("core_eval");
        assert!(
            matches!(baseline, CanonicalOutcome::Finished { .. }),
            "{spec_name} test `{tname}` did not finish on CoreEval: {baseline:?}"
        );
        for (&leg, out) in outcomes {
            assert_eq!(
                out, baseline,
                "{spec_name} test `{tname}` disagreed on leg `{leg:?}`"
            );
        }
        eprintln!("  {spec_name} `{tname}` -> {baseline:?} (agreed across {legs:?})");
    }
}

#[test]
fn external_wasm_spec_verifies_across_all_legs() {
    verify_external_spec_all_legs(
        "wasm",
        6,
        Some((
            "WasmFloat",
            "wasm_float_hook_and_div_trap",
            "tuple(list([ctor(Val::F32(int(1077936128)))]), ctor(WasmStatus::Trapped(ctor(TrapReason::IntegerDivideByZero))))",
        )),
    );
}

#[test]
fn external_mir_spec_verifies_across_all_legs() {
    verify_external_spec_all_legs(
        "mir",
        7,
        Some((
            "MirFloat",
            "mir_float_f32_mul",
            "int(1092616192)",
        )),
    );
}

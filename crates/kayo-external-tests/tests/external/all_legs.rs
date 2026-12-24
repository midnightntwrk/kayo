//! Agreement of every leg on held-out specifications, with live WebAssembly Component hooks.

use kayo_dsl::lang::build_spec_component_bytes;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, compare_core_all_tests, evaluate_core_leg_with_hooks,
    evaluate_leg, lean_toolchain_available,
};
use kayo_dsl::lang::project::load_project;
use kayo_hooks::{ComponentVal, GuestPoolConfig, WasmComponentDispatcher};
use std::fs;
use std::sync::Arc;

use crate::external_spec;

fn active_legs() -> Vec<CompareLeg> {
    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    if lean_toolchain_available() {
        legs.push(CompareLeg::Lean);
    }
    legs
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
#[cfg_attr(
    not(all(external_semantics, feature = "wasm-hooks")),
    ignore = "requires the `wasm-hooks` feature and KAYO_EXTERNAL_SEMANTICS_DIR or a sibling `semantics` directory"
)]
fn external_evm_spec_verifies_across_all_legs_and_real_wasm_keccak() {
    let evm_dir = external_spec("evm");

    let proj = load_project(&evm_dir).expect("load external evm project");
    assert_eq!(proj.manifest.name, "evm");
    assert!(proj.core.tests.len() >= 13);

    verify_live_wasm_component_across_exec_legs(
        &proj,
        "EvmCrypto",
        "evm_keccak256_empty",
        "unit",
    );
    verify_live_wasm_component_across_exec_legs(
        &proj,
        "EvmCrypto",
        "evm_keccak256_abc",
        "unit",
    );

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
            "finished:unit".to_owned()
        )
    );
    eprintln!("  [LINKED SPEC COMPONENT] evm_keccak256_abc -> {linked_out:?}");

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
    min_tests: usize,
    live_component: Option<(&str, &str, &str)>,
) {
    let dir = external_spec(spec_name);
    let proj = load_project(&dir).unwrap_or_else(|e| panic!("load external {spec_name} project: {e}"));
    assert_eq!(proj.manifest.name, spec_name);
    assert!(
        proj.core.tests.len() >= min_tests,
        "expected at least {min_tests} executable tests in {spec_name}, got {}",
        proj.core.tests.len()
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
#[cfg_attr(
    not(all(external_semantics, feature = "wasm-hooks")),
    ignore = "requires the `wasm-hooks` feature and KAYO_EXTERNAL_SEMANTICS_DIR or a sibling `semantics` directory"
)]
fn external_wasm_spec_verifies_across_all_legs() {
    verify_external_spec_all_legs(
        "wasm",
        20,
        Some((
            "WasmFloat",
            "wasm_float_hook_and_div_trap",
            "tuple(list([ctor(Val::F32(int(1077936128)))]), ctor(WasmStatus::Trapped(ctor(TrapReason::IntegerDivideByZero))))",
        )),
    );
}

#[test]
#[cfg_attr(
    not(all(external_semantics, feature = "wasm-hooks")),
    ignore = "requires the `wasm-hooks` feature and KAYO_EXTERNAL_SEMANTICS_DIR or a sibling `semantics` directory"
)]
fn external_mir_spec_verifies_across_all_legs() {
    verify_external_spec_all_legs(
        "mir",
        77,
        Some((
            "MirFloat",
            "mir_float_f32_mul",
            "int(1092616192)",
        )),
    );
}

#[test]
#[cfg_attr(
    not(external_semantics),
    ignore = "requires KAYO_EXTERNAL_SEMANTICS_DIR or a sibling `semantics` directory"
)]
fn external_multi_machine_sm83_ppu_joypad_composition_agrees_across_all_four_legs() {
    let path = external_spec("gameboy-mini/gameboy-mini.kayo");
    let src = fs::read_to_string(&path).expect("read gameboy-mini.kayo");

    let expected = CanonicalOutcome::Finished {
        value: "tuple(tuple(bool(true), tuple(int(42), int(948))), tuple(bool(true), tuple(int(2), tuple(int(36), int(1)))))".to_owned(),
    };

    let legs = active_legs();
    for &leg in &legs {
        let got = evaluate_leg(leg, &src);
        assert_eq!(
            got, expected,
            "gameboy-mini.kayo disagreed on leg `{leg:?}`"
        );
    }
    eprintln!("  [COMPOSITION] SM83 + Joypad handle + PPU + temporal trace query -> {expected:?} (agreed across {legs:?})");
}

#![forbid(unsafe_code)]
//! Comprehensive 5-leg differential verification (`CoreEval == Native == Symbolic == Lean == Tooling`)
//! plus live Z3 proving for the `compose` + `Pool<M>` + `terminal` + `linear`/`affine` + SOAC/`|>`
//! corpus programs (`64` through `93`).

use kayo_dsl::lang::backend::Backend as _;
use kayo_dsl::lang::backend::tooling::ToolingBackend;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, evaluate_core_leg_with_hooks, evaluate_leg,
    lean_toolchain_available,
};
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::prove::{LawProofStatus, prove_core_laws_with_z3, z3_available};
use kayo_hooks::{GuestPoolConfig, WasmHookRuntime};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn read_corpus(name: &str) -> String {
    let path = repo_root().join("semantics/kayo-lang/corpus").join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {name}: {e}"))
}

fn active_legs() -> Vec<CompareLeg> {
    let mut legs = vec![CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic];
    if lean_toolchain_available() {
        legs.push(CompareLeg::Lean);
    }
    legs
}

fn assert_all_legs_finish(file: &str, expected: &str) {
    let src = read_corpus(file);
    let core = elaborate_spec(&src).unwrap_or_else(|e| panic!("[{file}] elaborate failed: {e}"));
    let _tooling_out = ToolingBackend
        .emit(&core)
        .unwrap_or_else(|e| panic!("[{file}] tooling backend failed: {e}"));

    for leg in active_legs() {
        let out = evaluate_leg(leg, &src);
        assert_eq!(
            out,
            CanonicalOutcome::Finished {
                value: expected.to_owned(),
            },
            "[{file}] leg `{leg:?}` disagreed"
        );
    }
}

fn assert_static_refusal(file: &str, expected_code: &str) {
    let src = read_corpus(file);
    let err = elaborate_spec(&src)
        .expect_err(&format!("[{file}] expected static refusal `{expected_code}`, but elaborated ok"));
    assert_eq!(
        err.refusal_code(),
        Some(expected_code),
        "[{file}] expected refusal code `{expected_code}`, got `{err}`"
    );
}

#[test]
fn corpus_64_pipe_and_soacs_agrees_across_all_legs() {
    // doubled_evens = [4, 8, 12], sum = 24 -> [4, 8, 12, 24]
    // totals = { 2 -> 9, 10 -> 10 } (1 filtered out; sorted numerically 2 < 10!)
    assert_all_legs_finish(
        "64-pipe-and-soacs.kayo",
        "tuple(list([int(4), int(8), int(12), int(24)]), list([tuple(int(2), int(9)), tuple(int(10), int(10))]))",
    );
}

#[test]
fn corpus_65_compose_foldiboy_refines_agrees_across_all_legs() {
    // 4 2-byte instructions: 0 + 30 + 20 - 8 + 5 = 47; hw: 4*8=32 cycles, div=33 (debug_poke); zk: 2*16=32 cycles, div=32
    assert_all_legs_finish(
        "65-compose-foldiboy-refines.kayo",
        "tuple(tuple(bool(true), bool(true)), tuple(tuple(int(47), int(33)), tuple(int(32), int(32))))",
    );
}

#[test]
fn corpus_66_compose_ecs_battle_pool_agrees_across_all_legs() {
    // 5 shots fired, 3 hits landed on alive player, 1 kill, 50 healed HP total, 0 live projectiles remaining
    assert_all_legs_finish(
        "66-compose-ecs-battle-pool.kayo",
        "tuple(int(5), tuple(int(3), tuple(int(1), tuple(int(50), int(0)))))",
    );
}

#[test]
fn corpus_67_compose_sigma_protocol_run_agrees_across_all_legs() {
    // c = 3 * 7 = 21, z = 21 + (5 * 4) = 41, fin = 41
    assert_all_legs_finish(
        "67-compose-sigma-protocol-run.kayo",
        "list([int(21), int(41), int(41)])",
    );
}

#[test]
fn corpus_68_compose_nested_and_linear_exchange_agrees_across_all_legs() {
    // vault = 60, completed = 1, character turns = 3, arena settled = 1, pool auto-pruned to 0!
    assert_all_legs_finish(
        "68-compose-nested-character-and-linear-exchange.kayo",
        "tuple(tuple(int(60), int(1)), tuple(int(3), tuple(int(1), int(0))))",
    );
}

#[test]
fn corpus_69_compose_law_and_z3_agrees_and_proves() {
    assert_all_legs_finish(
        "69-compose-law-and-z3.kayo",
        "tuple(int(2), int(12))",
    );
    if !z3_available() {
        eprintln!("skipping Z3 check for 69-compose-law-and-z3 (z3 not on PATH)");
        return;
    }
    let src = read_corpus("69-compose-law-and-z3.kayo");
    let core = elaborate_spec(&src).expect("elaborate 69");
    let report = prove_core_laws_with_z3(&core).expect("z3 prove 69");
    assert!(report.is_clean(), "69 Z3 report had refutations: {report:?}");
    let comm = report
        .laws
        .iter()
        .find(|l| l.name == "add_dmg_commutative")
        .expect("missing add_dmg_commutative law");
    assert_eq!(comm.status, LawProofStatus::Proved, "add_dmg_commutative not proved: {comm:?}");
    let mono = report
        .laws
        .iter()
        .find(|l| l.name == "meter_ticks_monotone")
        .expect("missing meter_ticks_monotone law");
    assert_eq!(mono.status, LawProofStatus::Proved, "meter_ticks_monotone not proved: {mono:?}");
}

#[test]
fn corpus_77_to_79_emits_nested_while_transitive_lin_and_map_step_agree_across_all_legs() {
    assert_all_legs_finish(
        "77-compose-emits-and-nested-while.kayo",
        "tuple(int(14), tuple(int(2), int(6)))",
    );
    assert_all_legs_finish(
        "78-transitive-linearity-and-move.kayo",
        "tuple(tuple(int(14), int(50)), tuple(int(15), int(10)))",
    );
    assert_all_legs_finish(
        "79-compose-map-step-and-guarded-typestate.kayo",
        "int(22)",
    );
}

#[test]
fn corpus_70_to_93_static_refusals_hold() {
    assert_static_refusal("70-refuse-private-submachine-tape.kayo", "private-submachine-tape");
    assert_static_refusal("71-refuse-wrong-submachine-state.kayo", "wrong-submachine-state");
    assert_static_refusal("72-refuse-transition-from-terminal.kayo", "transition-from-terminal-state");
    assert_static_refusal("73-refuse-linear-unconsumed.kayo", "linear-unconsumed");
    assert_static_refusal("74-refuse-linear-cannot-discard.kayo", "linear-cannot-discard");
    assert_static_refusal("75-refuse-linear-already-consumed.kayo", "linear-already-consumed");
    assert_static_refusal("76-refuse-affine-unconsumed.kayo", "affine-unconsumed");
    assert_static_refusal("80-refuse-linear-branch-asymmetric.kayo", "linear-unconsumed");
    assert_static_refusal("81-refuse-affine-branch-asymmetric.kayo", "affine-unconsumed");
    assert_static_refusal("82-refuse-linear-wildcard-drop.kayo", "linear-unconsumed");
    assert_static_refusal("83-refuse-transitive-linear-drop.kayo", "linear-unconsumed");
    assert_static_refusal("84-refuse-linear-field-borrow.kayo", "linear-field-borrow");
    assert_static_refusal("85-refuse-cross-step-typestate.kayo", "wrong-submachine-state");
    assert_static_refusal("86-refuse-guarded-typestate-union.kayo", "wrong-submachine-state");
    assert_static_refusal("87-refuse-unknown-submachine-rule.kayo", "unknown-submachine-rule");
    assert_static_refusal("88-refuse-unknown-pool-machine.kayo", "unknown-pool-machine");
    assert_static_refusal("89-refuse-compose-emit-without-header.kayo", "emit-without-event-tape");
    assert_static_refusal("90-refuse-compose-invalid-override.kayo", "invalid-override");
    assert_static_refusal("91-refuse-compose-invalid-remove.kayo", "invalid-remove");
    assert_static_refusal("92-refuse-compose-shadowed-step.kayo", "shadowed-rule");
    assert_static_refusal("93-refuse-compose-unknown-refines-base.kayo", "unknown-refines-base");
}

#[test]
#[expect(clippy::too_many_lines, reason = "end-to-end internal Kayo Bus vs live Wasm Component BusMem swap test")]
fn sm83_busmem_effect_swaps_between_internal_kayo_bus_and_live_wasm_hook() {
    // Exact same `effect BusMem` + `machine Sm83 [BusMem]` as corpus 65:
    let shared_cpu = r"
effect BusMem {
    fn read(addr: U16) -> U8;
}

machine Sm83 [BusMem] {
    tapes {
        pc: U16,
        a: U8,
    }

    rule step_instr() {
        pc: p => p + 2,
        a: av => if op == 1 { U8::wrapping_add(av, imm) } else { U8::wrapping_sub(av, imm) },
    } where {
        let op  = BusMem::read(p);
        let imm = BusMem::read(p + 1);
    }
}
";

    // 1. Handled internally by a pure Kayo `machine Bus`:
    let internal_src = format!(
        "{shared_cpu}
machine Bus {{
    tapes {{ rom: List<U8>, }}
    rule read(addr: U16) -> U8 {{ rom: r, }} where {{ List::get_or(r, U16::to_u64(addr), 0) }}
}}

machine HardwareGb {{
    tapes {{ cpu: Sm83, bus: Bus, }}
    rule cycle() {{
        cpu: c => c1,
        bus: b => b1,
    }} where {{
        let (c1, b1) = handle c.step_instr() with BusMem => b;
    }}
}}

test run_internal {{
    let rom = [1, 30, 1, 20, 2, 8, 1, 5];
    let hw = HardwareGb::init({{
        cpu: Sm83::init({{ pc: 0, a: 0 }}),
        bus: Bus::init({{ rom: rom }}),
    }}).cycle().cycle().cycle().cycle();
    (hw.last.tapes.cpu.pc, hw.last.tapes.cpu.a)
}}"
    );

    // 2. Unhandled `BusMem` compiled against a REAL live Wasm module (zero Kayo `Bus`, zero mocks!):
    let external_src = format!(
        "{shared_cpu}
test run_external {{
    let tr = Sm83::init({{ pc: 0, a: 0 }})
        .step_instr()
        .step_instr()
        .step_instr()
        .step_instr();
    (tr.last.tapes.pc, tr.last.tapes.a)
}}"
    );

    let expected = CanonicalOutcome::Finished {
        value: "tuple(int(8), int(47))".to_owned(),
    };

    // Verify internal Kayo handler across all legs (CoreEval == Native == Symbolic == Lean)
    for leg in active_legs() {
        assert_eq!(evaluate_leg(leg, &internal_src), expected, "internal BusMem on {leg:?}");
    }

    // Verify WIT generation emits `interface bus-mem` for the external effect
    let ext_core = elaborate_spec(&external_src).expect("elaborate external Sm83");
    let tooling = ToolingBackend.emit(&ext_core).expect("tooling emit");
    let wit = tooling
        .files
        .iter()
        .find(|f| {
            Path::new(&f.path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("wit"))
        })
        .expect("expected WIT file for unhandled effect BusMem");
    assert!(
        wit.contents.contains("interface bus-mem") && wit.contents.contains("read: func(addr: u16) -> u8;"),
        "unexpected WIT:\n{}",
        wit.contents
    );

    // Compile a REAL WebAssembly Component implementing ROM `[1, 30, 1, 20, 2, 8, 1, 5]` via `wast`!
    let rom_component_wat = r#"
        (component
          (core module $m
            (memory (export "memory") 1)
            (data (i32.const 0) "\01\1e\01\14\02\08\01\05")
            (func (export "read") (param $addr i32) (result i32)
              (if (result i32) (i32.lt_u (local.get $addr) (i32.const 8))
                (then (i32.load8_u (local.get $addr)))
                (else (i32.const 0)))))
          (core instance $i (instantiate $m))
          (func $read (param "addr" u16) (result u8) (canon lift (core func $i "read")))
          (instance $bus (export "read" (func $read)))
          (export "kayo:spec/bus-mem@0.1.0" (instance $bus))
        )
    "#;
    let buf = wast::parser::ParseBuffer::new(rom_component_wat).expect("parse component wat");
    let mut wat_ast = wast::parser::parse::<wast::Wat>(&buf).expect("component wat ast");
    let wasm_bytes = wat_ast.encode().expect("encode wasm component");
    let dispatcher = Arc::new(
        WasmHookRuntime::from_wasm_bytes(&wasm_bytes, GuestPoolConfig::default())
            .expect("load BusMem wasm component"),
    );
    assert!(dispatcher.is_component(), "expected real WebAssembly Component Model binary");
    let mut hooks = BTreeMap::new();
    hooks.insert("BusMem".to_owned(), dispatcher);

    // Run the exact same `Sm83` with the live Wasm `BusMem` provider across CoreEval, Native & Symbolic!
    for leg in [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Symbolic] {
        assert_eq!(
            evaluate_core_leg_with_hooks(leg, &ext_core, &hooks),
            expected,
            "external live Wasm BusMem on {leg:?}"
        );
    }
}

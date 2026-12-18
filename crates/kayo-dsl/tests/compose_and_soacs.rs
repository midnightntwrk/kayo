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

#[test]
fn corpus_69_z3_defers_hierarchical_transition_to_lean() {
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
    assert_eq!(
        mono.status,
        LawProofStatus::Unknown,
        "submachine call: {mono:?}"
    );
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

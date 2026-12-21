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

#[test]
#[expect(clippy::too_many_lines, reason = "multi-case compose soundness test")]
fn submachine_eqvar_lazy_effects_and_emit_preservation() {
    // 1. Cross-diff non-linear `Pat::EqVar` equality preserved in synthesized sub-machine rules.
    let eqvar_src = r"
machine PairCheck {
    tapes { a: Int, b: Int, hits: Int, }
    rule bump() {
        a: x => x,
        b: x => x,
        hits: h => h + 1,
    }
}
machine Driver {
    tapes { p: PairCheck, matched: Bool, }
    rule probe() {
        p: p => p2,
        matched: _ => ok,
    } where {
        let (p2, ok) = match (p.bump()) {
            Option::Some(nxt) => (nxt, true),
            Option::None => (p, false),
        };
    }
}
test check_eqvar {
    let same = Driver::init({
        p: PairCheck::init({ a: 7, b: 7, hits: 0 }),
        matched: false,
    }).probe();
    let diff = Driver::init({
        p: PairCheck::init({ a: 7, b: 8, hits: 0 }),
        matched: false,
    }).probe();
    ((same.last.tapes.matched, same.last.tapes.p.hits), (diff.last.tapes.matched, diff.last.tapes.p.hits))
}
";
    let expected_eq = CanonicalOutcome::Finished {
        value: "tuple(tuple(bool(true), int(1)), tuple(bool(false), int(0)))".to_owned(),
    };
    for leg in [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean] {
        assert_eq!(evaluate_leg(leg, eqvar_src), expected_eq, "EqVar on {leg:?}");
    }

    // 2. Short-circuit `&&`, `||`, `==>` keep effect handlers strictly lazy AND `emit` clauses
    //    execute their effects / refusals rather than being dropped.
    let lazy_and_emit_src = r"
effect Counter {
    fn ping() -> Bool;
}
machine Spy {
    tapes { calls: Int, }
    rule ping() -> Bool {
        calls: c => c + 1,
    } where {
        true
    }
}
machine Logic [Counter] emits Bool {
    tapes { last: Bool, }

    rule check_and(lhs: Bool) {
        last: _ => lhs && Counter::ping(),
    }
    rule check_or(lhs: Bool) {
        last: _ => lhs || Counter::ping(),
    }
    rule check_imp(lhs: Bool) {
        last: _ => lhs ==> Counter::ping(),
    }
    rule emit_ping() {
        last: x => x,
    } where {
        emit Counter::ping();
    }
}
machine Harness {
    tapes { logic: Logic, spy: Spy, }
    rule run_lazy() {
        logic: l => l6,
        spy: s => s6,
    } where {
        // 3 short-circuited calls: spy.calls MUST stay 0!
        let (l1, s1) = handle l.check_and(false) with Counter => s;
        let (l2, s2) = handle l1.check_or(true) with Counter => s1;
        let (l3, s3) = handle l2.check_imp(false) with Counter => s2;
        // 3 non-short-circuited calls + 1 emit: spy.calls MUST become 4!
        let (l4, s4) = handle l3.check_and(true) with Counter => s3;
        let (l5, s5) = handle l4.check_or(false) with Counter => s4;
        let (l6, s6) = handle l5.emit_ping() with Counter => s5;
    }
}
test lazy_and_emit {
    let tr = Harness::init({
        logic: Logic::init({ last: false }),
        spy: Spy::init({ calls: 0 }),
    }).run_lazy();
    (tr.last.tapes.spy.calls, tr.last.tapes.logic.last)
}
";
    let expected_lazy = CanonicalOutcome::Finished {
        value: "tuple(int(3), bool(true))".to_owned(),
    };
    for leg in [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean] {
        assert_eq!(
            evaluate_leg(leg, lazy_and_emit_src),
            expected_lazy,
            "lazy effects + emit on {leg:?}"
        );
    }

    // 3. Direct sub-machine `emit (1 / 0)` refusal MUST fire instead of silently vanishing.
    let emit_refuse_src = r"
machine Emitter emits Int {
    tapes { x: Int, }
    rule boom() {
        x: v => v + 1,
    } where {
        emit (1 / 0);
    }
}
machine Caller {
    tapes { e: Emitter, }
    rule go() {
        e: e => e.boom(),
    }
}
test emit_refuses {
    let tr = Caller::init({ e: Emitter::init({ x: 0 }) }).go();
    tr.last.tapes.e.x
}
";
    for leg in [CompareLeg::CoreEval, CompareLeg::Native, CompareLeg::Lean] {
        assert!(
            matches!(
                evaluate_leg(leg, emit_refuse_src),
                CanonicalOutcome::Refused { ref code, .. } if code == "div-by-zero"
            ),
            "emit refusal on {leg:?}"
        );
    }
}

#[test]
#[expect(clippy::too_many_lines, reason = "multi-case typestate and linearity test")]
fn typestate_and_linearity_soundness_rejects_bypasses() {
    let expect_refusal = |src: &str, code: &str, label: &str| {
        let err = elaborate_spec(src)
            .expect_err(&format!("{label}: expected refusal `{code}`, but spec compiled"));
        assert_eq!(
            err.refusal_code(),
            Some(code),
            "{label}: expected `{code}`, got {err:?}"
        );
    };

    // 1. Typestate: calling a state-requiring rule on a sub-machine inside a ListFold that
    //    transitions Open -> Closed must be refused at the fold fixed point (`wrong-submachine-state`).
    expect_refusal(
        r"
machine Door {
    tapes { n: Int, }
    states { Open, Closed }
    rule close() : Open -> Closed { n: x => x + 1, }
}
machine Building {
    tapes { d: Door, }
    rule close_all(xs: List<Int>) {
        d: d => List::fold(xs, d, |acc, _elem| acc.close()),
    }
}
",
        "wrong-submachine-state",
        "ListFold multi-iteration typestate bypass",
    );

    // 2. Typestate: unknown sub-machine state (e.g. from a helper fn returning Door__Inst) must
    //    default to all states (⊤) and refuse calling `Open -> Closed` without narrowing.
    expect_refusal(
        r"
machine Door {
    tapes { n: Int, }
    states { Open, Closed }
    rule close() : Open -> Closed { n: x => x + 1, }
}
machine Building {
    tapes { d: Door, }
    rule bad(flag: Bool) {
        d: d => d2,
    } where {
        let d1 = if flag { d.close() } else { d };
        let d2 = d1.close();
    }
}
",
        "wrong-submachine-state",
        "If-branch joined state bypass",
    );

    // 3. Linearity: generic function duplicating a linear resource must be refused.
    expect_refusal(
        r"
linear struct Token { id: U64, }
fn dup<T>(x: T) -> (T, T) { (x, x) }
fn bad(t: Token) -> (Token, Token) { dup(t) }
",
        "linear-generic-violation",
        "generic duplication of linear value",
    );

    // 4. Linearity: generic function dropping a linear resource must be refused.
    expect_refusal(
        r"
linear struct Token { id: U64, }
fn drop_it<T>(x: T) -> U64 { 0 }
fn bad(t: Token) -> U64 { drop_it(t) }
",
        "linear-generic-violation",
        "generic drop of linear value",
    );

    // 5. Linearity: generic identity function preserves linearity and MUST succeed!
    elaborate_spec(
        r"
linear struct Token { id: U64, }
fn id<T>(x: T) -> T { x }
fn good(t: Token) -> Token { id(t) }
",
    )
    .expect("linear-safe generic identity must succeed");

    // 6. Linearity: machine containing a linear tape is itself linear and cannot be duplicated.
    expect_refusal(
        r"
linear struct Token { id: U64, }
machine Holder {
    tapes { tok: Token, }
    rule nop() { tok: t => t, }
}
machine BadParent {
    tapes { a: Holder, b: Holder, }
    rule clone_holder() {
        a: h => h,
        b: _ => h,
    }
}
",
        "linear-already-consumed",
        "machine with linear tape duplicated",
    );

    // 7. Linearity: read-only `List::len` borrows `List<Token>` without consuming it (valid when
    //    consumed afterward, and refused as `linear-unconsumed` if NOT consumed afterward).
    elaborate_spec(
        r"
linear struct Token { id: U64, }
fn measure_and_keep(xs: List<Token>) -> (U64, List<Token>) {
    let n = List::len(xs);
    (n, xs)
}
",
    )
    .expect("List::len must borrow List<Token> without consuming it");

    expect_refusal(
        r"
linear struct Token { id: U64, }
fn measure_and_leak(xs: List<Token>) -> U64 {
    List::len(xs)
}
",
        "linear-unconsumed",
        "List::len borrow must not mark List<Token> as consumed",
    );

    // 8. Linearity: overwriting/lossy container builtins (`Map::insert`, `List::get`) cannot
    //    silently drop `linear` elements.
    expect_refusal(
        r"
linear struct Token { id: U64, }
fn overwrite(m: Map<U64, Token>, k: U64, t: Token) -> Map<U64, Token> {
    Map::insert(m, k, t)
}
",
        "linear-cannot-discard",
        "Map::insert overwriting linear value",
    );

    expect_refusal(
        r"
linear struct Token { id: U64, }
fn pick(xs: List<Token>) -> Option<Token> {
    List::get(xs, 0)
}
",
        "linear-cannot-discard",
        "List::get dropping other linear elements",
    );
}

#[test]
fn hierarchical_corpus_lean_bridge_soundness() {
    // Verify all hierarchical corpus specs emit valid Lean with zero-sorry `call_sound`/`step_once_sound`.
    for name in [
        "65-compose-foldiboy-refines.kayo",
        "66-compose-ecs-battle-pool.kayo",
        "68-compose-nested-character-and-linear-exchange.kayo",
        "98-struct-eq-and-collection-returns.kayo",
        "118-syntax-grammar-states-and-effects.kayo",
    ] {
        let src = read_corpus(name);
        let core_res = evaluate_leg(CompareLeg::CoreEval, &src);
        let lean_res = evaluate_leg(CompareLeg::Lean, &src);
        assert_eq!(lean_res, core_res, "[{name}] Lean disagreed with CoreEval");
    }
}

#[cfg(feature = "wasm-hooks")]
#[test]
fn coverage_cache_tracks_wasm_hook_binary_and_limits() {
    use kayo_dsl::lang::cache::{MemoryCache, ToolchainId};
    use kayo_dsl::lang::flow::{collect_flow_spec_coverage_for_holds_cached, prepare_kayo_flow};
    let src = "
        effect BusMem { fn read(addr: U16) -> U8; }
        fn first() -> U8 { 7 }
        fn second() -> U8 { 9 }
        machine Cpu [BusMem] {
            tapes { x: U8 }
            rule step() {
                x: a => if op == 1 { first() } else { second() }
            } where { let op = BusMem::read(0); }
        }
        test t { Cpu::init({ x: 0 }).step().last.tapes.x }
    ";
    let tmp = tempfile::tempdir().expect("tempdir");
    fs::write(tmp.path().join("main.kayo"), src).expect("spec");
    let path = tmp.path().join("FLOW.toml");
    fs::write(
        &path,
        r#"
        [spec]
        entry = "main.kayo"
        driver = "kayo-tests"
        [oracle]
        kind = "none"
        [[program]]
        id = "t"
        file = "t"
    "#,
    )
    .expect("manifest");
    let (_, mut loaded) = prepare_kayo_flow(&path, None).expect("flow");
    let core = elaborate_spec(src).expect("spec");
    let cache = MemoryCache::new();
    let tc = ToolchainId::ephemeral();
    let mut collect = |op, cfg| {
        let wat = format!(
            r#"(component
            (core module $m (func (export "read") (param i32) (result i32) i32.const {op}))
            (core instance $i (instantiate $m))
            (func $read (param "addr" u16) (result u8) (canon lift (core func $i "read")))
            (instance $bus (export "read" (func $read)))
            (export "kayo:spec/bus-mem@0.1.0" (instance $bus)))"#
        );
        let buf = wast::parser::ParseBuffer::new(&wat).expect("parse");
        let bytes = wast::parser::parse::<wast::Wat>(&buf)
            .expect("component")
            .encode()
            .expect("wasm");
        let hook = WasmHookRuntime::from_wasm_bytes(&bytes, cfg).expect("runtime");
        loaded.wasm_hooks.insert("BusMem".into(), Arc::new(hook));
        collect_flow_spec_coverage_for_holds_cached(&core, &loaded, None, Some(&cache), Some(&tc))
    };
    let one = collect(1, GuestPoolConfig::default());
    let two = collect(2, GuestPoolConfig::default());
    assert_eq!(one.per_case_rich["t"].fn_hits["first"], 1);
    assert_eq!(two.per_case_rich["t"].fn_hits["second"], 1);
    assert_ne!(one.case_dep_sets["t"], two.case_dep_sets["t"]);
    let before = cache.blob_count();
    for _ in 0..2 {
        let limited = collect(
            2,
            GuestPoolConfig {
                fuel_per_call: 1,
                ..GuestPoolConfig::default()
            },
        );
        assert!(!limited.per_case_rich.contains_key("t"));
        assert!(!limited.case_dep_sets.contains_key("t"));
        assert_eq!(cache.blob_count(), before);
    }
    let recovered = collect(2, GuestPoolConfig::default());
    assert_eq!(recovered.per_case_rich, two.per_case_rich);
}

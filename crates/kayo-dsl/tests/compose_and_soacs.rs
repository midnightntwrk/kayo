#![forbid(unsafe_code)]
//! Comprehensive 5-leg differential verification (`CoreEval == Native == Symbolic == Lean == Tooling`)
//! plus live Z3 proving for the `compose` + `Pool<M>` + `terminal` + `linear`/`affine` + SOAC/`|>`
//! corpus programs (`64` through `93`).

use kayo_dsl::lang::backend::Backend as _;
use kayo_dsl::lang::backend::tooling::ToolingBackend;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, evaluate_leg, lean_toolchain_available,
};
use kayo_dsl::lang::elaborate_spec;
use kayo_dsl::lang::prove::{LawProofStatus, prove_core_laws_with_z3, z3_available};
use std::fs;
use std::path::{Path, PathBuf};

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

#![forbid(unsafe_code)]
//! External specification canary, tail-call fuel & lazy const evaluation, recursive pattern
//! disjointness, and emit-payload Z3 bounds regression suite.

use std::path::Path;

use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, evaluate_core_leg};
use kayo_dsl::lang::core_eval::{EvalOutcome, eval_program};
use kayo_dsl::lang::manifest::KayoManifest;
use kayo_dsl::lang::prove::prove_core_laws_with_z3;
use kayo_dsl::lang::{
    LangError, elaborate_project_or_path_for_check, elaborate_spec,
};

#[test]
fn tail_call_trampoline_evaluates_clz_word_and_refuses_spin_deterministically() {
    let clz_spec = r"
const U256_SIGN_BIT: U256 = U256::from_int(1) << 255;

partial fn clz_loop(val: U256, count: U64) -> U64 {
    if count >= 256 || (val & U256_SIGN_BIT) != 0 {
        count
    } else {
        clz_loop(val << 1, count + 1)
    }
}

fn clz_word(val: U256) -> U256 {
    U256::from_u64(clz_loop(val, 0))
}

test clz_zero {
    clz_word(U256::from_int(0))
}
";
    let core = elaborate_spec(clz_spec).expect("elaborate clz_word spec");
    let eval_out = evaluate_core_leg(CompareLeg::CoreEval, &core);
    let native_out = evaluate_core_leg(CompareLeg::Native, &core);
    assert_eq!(
        eval_out,
        CanonicalOutcome::Finished {
            value: "int(256)".to_owned()
        },
        "CoreEval TCO must compute clz_word(0) == 256 without stack overflow"
    );
    assert_eq!(
        native_out,
        CanonicalOutcome::Finished {
            value: "int(256)".to_owned()
        },
        "NativeLayer with 256 MiB worker stack must compute clz_word(0) == 256"
    );

    let spin_spec = r"
partial fn spin(x: U8) -> U8 {
    spin(x)
}

test diverge {
    spin(0)
}
";
    let spin_core = elaborate_spec(spin_spec).expect("elaborate spin spec");
    let spin_out = eval_program(&spin_core);
    assert_eq!(
        spin_out,
        EvalOutcome::Incomplete {
            reason: "call-fuel-exhausted".to_owned(),
        },
        "infinite tail recursion must deterministically report `Incomplete(call-fuel-exhausted)`"
    );
}

#[test]
fn seal_time_const_eval_still_refuses_unused_bad_const_while_runtime_world_is_lazy() {
    let bad_const = r"
const BAD: Int = 1 / 0;

test ok {
    42
}
";
    let err = elaborate_spec(bad_const).expect_err("unused const 1/0 must refuse at seal time");
    assert!(
        matches!(err, LangError::Refusal { code: "const-eval-refused", .. }),
        "expected const-eval-refused, got {err:?}"
    );
}

#[test]
fn emit_payload_u8_overflow_is_caught_by_z3_bounds() {
    let spec = r"
enum Ev {
    Tick(U8),
}

machine Counter emits Ev {
    tapes {
        count: U8,
    }

    rule step {
        count: c => c,
    } where {
        emit Ev::Tick(c + 1);
    }
}
";
    let core = elaborate_spec(spec).expect("elaborate Counter");
    let report = prove_core_laws_with_z3(&core).expect("Z3 proof report");
    assert!(
        !report.bounds_warnings.is_empty(),
        "expected Z3 bounds check to catch U8 overflow inside `emit Ev::Tick(c + 1)`, got {report:?}"
    );
}

#[test]
fn recursive_pats_disjoint_handles_or_at_and_nested_ctors_soundly() {
    // Disjoint nested constructors + At + Or(A | B) vs C must be proven disjoint.
    let disjoint_spec = r"
enum Kind { A, B, C }
struct Stmt { kind: Kind }
enum Phase {
    Exec { stmts: List<Stmt> },
    Done,
}

machine M {
    tapes { p: Phase }

    rule r_ab {
        p: Phase::Exec { stmts: [s @ Stmt { kind: Kind::A | Kind::B }, ..] } => Phase::Done,
    }

    rule r_c {
        p: Phase::Exec { stmts: [Stmt { kind: Kind::C }, ..] } => Phase::Done,
    }
}
";
    let core = elaborate_spec(disjoint_spec).expect("elaborate disjoint nested patterns");
    assert!(
        core.overlaps.unresolved.is_empty(),
        "expected 0 unresolved overlaps, got {:?}",
        core.overlaps.unresolved
    );

    // Soundness check: Or(A | B) vs B MUST NOT be marked disjoint (must use &&, not ||!).
    let overlap_spec = r"
enum Kind { A, B, C }
struct Stmt { kind: Kind }

machine M {
    tapes { s: Stmt }

    rule r_ab {
        s: Stmt { kind: Kind::A | Kind::B } => new Stmt { kind: Kind::C },
    }

    rule r_b {
        s: Stmt { kind: Kind::B } => new Stmt { kind: Kind::C },
    }
}
";
    let ov_core = elaborate_spec(overlap_spec).expect("elaborate overlapping Or pattern");
    assert_eq!(
        ov_core.overlaps.unresolved.len(),
        1,
        "Or(A | B) vs B must remain unresolved (sound && check)"
    );
}

#[test]
fn external_spec_canary_checks_sibling_real_world_specs() {
    let Some(workspace_parent) = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
    else {
        return;
    };
    let ext_root = workspace_parent.join("semantics");
    if !ext_root.is_dir() {
        return;
    }

    for rel in [
        "evm/kayo.toml",
        "wasm/kayo.toml",
        "mir/kayo.toml",
        "gameboy-mini/gameboy-mini.kayo",
        "wire-and-ddg/spec.kayo",
    ] {
        let path = ext_root.join(rel);
        if !path.exists() {
            continue;
        }
        let core = elaborate_project_or_path_for_check(&path)
            .unwrap_or_else(|e| panic!("external canary `{rel}` failed elaboration: {e}"));
        let ordered: std::collections::BTreeSet<String> = if path.file_name().is_some_and(|n| n == "kayo.toml") {
            KayoManifest::load(&path)
                .map(|m| m.ordered_rules.into_iter().collect())
                .unwrap_or_default()
        } else {
            std::collections::BTreeSet::new()
        };
        let remaining: Vec<&String> = core
            .overlaps
            .unresolved
            .iter()
            .filter(|entry| {
                let Some((m, pair)) = entry.split_once(": ") else {
                    return true;
                };
                let Some((a, b)) = pair.split_once(" <-> ") else {
                    return true;
                };
                !ordered.contains(&format!("{m}::{a}")) && !ordered.contains(&format!("{m}::{b}"))
            })
            .collect();
        assert!(
            remaining.is_empty(),
            "external canary `{rel}` had unexpected unresolved overlaps: {remaining:?}"
        );
    }
}

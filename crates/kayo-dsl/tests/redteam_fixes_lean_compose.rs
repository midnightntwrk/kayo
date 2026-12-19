//! Lean meta-theorem predicates for checked arithmetic.
#![forbid(unsafe_code)]
use kayo_dsl::lang::{
    backend::{
        Backend,
        lean::{LeanBackend, MetaConfig, MetaKind, emit_meta},
    },
    elaborate_spec,
};
use std::{
    io::Write as _,
    path::Path,
    process::{Command, Stdio},
};

#[test]
fn checked_predicates() {
    let core =
        elaborate_spec("machine Byte { tapes { x: U8, } rule stay { x: v => v, } }").expect("byte");
    let cfg = MetaConfig {
        invariant: Some("x + 1 == 0".into()),
        final_predicate: Some("x + 1 == 0".into()),
        ..MetaConfig::default()
    };
    let meta = emit_meta(&core, "Byte", MetaKind::InvariantProgress, &cfg).expect("predicate");
    check_meta(
        &core,
        &meta,
        "example : ¬ I ⟨⟨255⟩, ()⟩ := by unfold I; decide
example : ¬ Final __KayoHooks.empty ⟨⟨255⟩, ()⟩ := by unfold Final; decide",
    );
}

#[test]
fn round2_int_predicates() {
    let core = elaborate_spec("machine Byte { tapes { x: Int } rule stay { x: v => v } }")
        .expect("integer");
    let cfg = MetaConfig {
        invariant: Some(format!("x + 1 <= {}", i128::MAX)),
        final_predicate: Some(format!("-x <= {}", i128::MAX)),
        ..MetaConfig::default()
    };
    let meta = emit_meta(&core, "Byte", MetaKind::InvariantProgress, &cfg).expect("predicate");
    check_meta(
        &core,
        &meta,
        &format!(
            "example : ¬ I ⟨⟨{}⟩, ()⟩ := by unfold I; decide
example : ¬ Final __KayoHooks.empty ⟨⟨{}⟩, ()⟩ := by unfold Final; decide
example : I ⟨⟨1⟩, ()⟩ := by unfold I; decide",
            i128::MAX,
            i128::MIN
        ),
    );
}

fn check_meta(core: &kayo_dsl::lang::core_ir::CoreProgram, meta: &str, examples: &str) {
    let output = LeanBackend.emit(core).expect("spec");
    let spec = &output
        .files
        .iter()
        .find(|f| f.path == "Spec.lean")
        .expect("Lean")
        .contents;
    let mut child = Command::new("lean")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude"))
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Lean");
    writeln!(
        child.stdin.take().expect("stdin"),
        "{spec}\n{}\nopen ByteMetaInvariantProgress
{examples}",
        meta.lines().skip(2).collect::<Vec<_>>().join("\n")
    )
    .expect("write");
    let result = child.wait_with_output().expect("check");
    assert!(
        result.status.success(),
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}

//! End-to-end verification of all 4 sibling backends (`A2` `SymbolicLayer`, `A3` `NativeLayer`,
//! `A4` `LeanLayer`, `A5` `ToolingLayer`) across the entire valid `kayo-lang` corpus!

use kayo_dsl::lang::backend::BackendOutput;
use kayo_dsl::lang::compare::canonicalize_val;
use kayo_dsl::lang::core_eval::EvalOutcome;
use kayo_dsl::lang::compile_spec;
use std::fs;
use std::path::{Path, PathBuf};
use kayo_process::ProcessSpec;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn all_valid_specs() -> Vec<(String, PathBuf)> {
    let root = repo_root();
    let mut specs = Vec::new();
    let corpus_dir = root.join("semantics/kayo-lang/corpus");
    let mut entries: Vec<PathBuf> = fs::read_dir(&corpus_dir)
        .expect("read corpus dir")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    entries.sort();
    for p in entries {
        let name = p
            .file_stem()
            .and_then(|s| s.to_str())
            .expect("stem")
            .to_owned();
        // Skip static/runtime refusal fixtures for positive compilation checks
        if name.contains("-refuse-") {
            continue;
        }
        specs.push((name, p));
    }
    specs.push((
        "stage1-k-in-kayo".to_owned(),
        root.join("semantics/k-in-kayo/k-in-kayo.kayo"),
    ));
    specs
}

#[test]
fn all_valid_specs_compile_across_all_4_backends() {
    let specs = all_valid_specs();
    assert!(specs.len() >= 27, "expected >= 27 valid specs");

    for (name, path) in &specs {
        let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {name}: {e}"));
        let compiled =
            compile_spec(&src).unwrap_or_else(|e| panic!("compile_spec({name}) failed: {e}"));

        // A2 SymbolicLayer: already parsed & validated via `kayo_kore` inside `SymbolicBackend::emit`!
        let kore_file = compiled
            .symbolic
            .files
            .iter()
            .find(|f| f.path == "definition.kore")
            .expect("definition.kore");
        assert!(kore_file.contents.contains("module KAYO-SPEC"));
        assert!(
            !kore_file.contents.contains("kayoDigest"),
            "{name}: definition.kore must keep digests in sidecar manifest.json"
        );
        let sym_manifest = compiled
            .symbolic
            .files
            .iter()
            .find(|f| f.path == "manifest.json")
            .expect("symbolic manifest.json");
        assert!(sym_manifest.contents.contains(&compiled.core.semantic_digest));

        // A3 NativeLayer: `#![no_std]` + sidecar `manifest.json`
        let lib_rs = compiled
            .native
            .files
            .iter()
            .find(|f| f.path == "src/lib.rs")
            .expect("src/lib.rs");
        assert!(lib_rs.contents.contains("#![no_std]"));
        assert!(
            lib_rs.contents.contains(&format!(
                "pub const SEMANTIC_DIGEST: &str = \"{}\";",
                compiled.core.semantic_digest
            )),
            "{name}: src/lib.rs must identify the source program"
        );
        let manifest_identity = |output: &BackendOutput| {
            let manifest = output
                .files
                .iter()
                .find(|f| f.path == "manifest.json")
                .expect("manifest.json");
            let manifest: serde_json::Value =
                serde_json::from_str(&manifest.contents).expect("manifest JSON");
            (
                manifest["semantic_digest"].clone(),
                manifest["def_digests"].clone(),
            )
        };
        let identity = manifest_identity(&compiled.symbolic);
        assert_eq!(identity.0, compiled.core.semantic_digest.as_str(), "{name}");
        assert_eq!(manifest_identity(&compiled.native), identity, "{name}: native");
        assert_eq!(manifest_identity(&compiled.lean), identity, "{name}: lean");
        let native_cargo = compiled
            .native
            .files
            .iter()
            .find(|f| f.path == "Cargo.toml")
            .expect("Cargo.toml");
        assert!(
            !native_cargo.contents.contains("Semantic digest:"),
            "{name}: Cargo.toml must not embed global semantic digest"
        );

        // A4 LeanLayer: `set_option autoImplicit false`, zero `sorry`, clean `lakefile.lean`
        let spec_lean = compiled
            .lean
            .files
            .iter()
            .find(|f| f.path == "Spec.lean")
            .expect("Spec.lean");
        assert!(spec_lean.contents.contains("set_option autoImplicit false"));
        assert!(
            !spec_lean.contents.contains("sorry"),
            "{name}: Spec.lean must have zero `sorry`"
        );
        let lakefile = compiled
            .lean
            .files
            .iter()
            .find(|f| f.path == "lakefile.lean")
            .expect("lakefile.lean");
        assert!(
            !lakefile.contents.contains("Semantic digest:"),
            "{name}: lakefile.lean must not embed global semantic digest"
        );
    }
}

#[test]
fn native_cargo_builds_exact_integer_library_offline() {
    let src = include_str!("../../../../semantics/kayo-lang/corpus/128-exact-integers.kayo");
    let compiled = compile_spec(src).expect("compile unbounded arithmetic");
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir(dir.path().join("src")).expect("create src");
    for file in compiled.native.files {
        fs::write(dir.path().join(file.path), file.contents).expect("write emitted crate");
    }
    let result = kayo_process::run(
        &ProcessSpec::new("cargo")
            .args(["build", "--offline"])
            .current_dir(dir.path()),
    )
    .expect("cargo build");
    assert!(result.success(), "{}", result.stderr_lossy());
}

#[test]
fn a3_native_generated_rust_compiles_with_rustc() {
    let root = repo_root();
    let targets = [
        "semantics/kayo-lang/corpus/01-wrapping-arith.kayo",
        "semantics/kayo-lang/corpus/03-adt-and-struct-update.kayo",
        "semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo",
        "semantics/kayo-lang/corpus/11-tapes-atomic-swap.kayo",
        "semantics/kayo-lang/corpus/14-input-driven-rules.kayo",
        "semantics/kayo-lang/corpus/16-extern-hook-and-law.kayo",
        "semantics/kayo-lang/corpus/33-flagship-mini-sm83.kayo",
        "semantics/kayo-lang/corpus/35-flagship-mini-battle.kayo",
        "semantics/kayo-lang/corpus/38-machine-states-typestate.kayo",
        "semantics/kayo-lang/corpus/41-u256-arith-and-bytes.kayo",
        "semantics/kayo-lang/corpus/42-i64-and-width-casts.kayo",
        "semantics/kayo-lang/corpus/43-collections-extended-and-patterns.kayo",
        "semantics/kayo-lang/corpus/44-multi-arg-extern-hook.kayo",
        "semantics/kayo-lang/corpus/45-fn-requires-and-checked-widths.kayo",
        "semantics/kayo-lang/corpus/46-multi-machine-coroutine-composition.kayo",
        "semantics/kayo-lang/corpus/47-z3-disjoint-guards-and-law.kayo",
        "semantics/k-in-kayo/k-in-kayo.kayo",
    ];

    let tmp_dir = std::env::temp_dir().join(format!("kayo-native-rustc-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create tmp dir");

    for (idx, rel) in targets.iter().enumerate() {
        let src = fs::read_to_string(root.join(rel)).expect("read spec");
        let compiled = compile_spec(&src).unwrap_or_else(|e| panic!("compile {rel}: {e}"));
        let lib_rs = compiled
            .native
            .files
            .iter()
            .find(|f| f.path == "src/lib.rs")
            .expect("src/lib.rs");

        // Verify session-typed coroutine handles on `38-machine-states-typestate`
        if rel.ends_with("38-machine-states-typestate.kayo") {
            assert!(lib_rs.contents.contains("pub struct Sm83CoroutineRunning"));
            assert!(lib_rs.contents.contains("pub struct Sm83CoroutineWaitingJoypad"));
            assert!(lib_rs.contents.contains("pub struct Sm83CoroutineHalted"));
            assert!(lib_rs.contents.contains("pub enum Sm83CoroutineYield"));
            assert!(lib_rs.contents.contains("pub fn recv_joypad(self, buttons: u8) -> Sm83CoroutineRunning"));
        }

        let rs_path = tmp_dir.join(format!("spec_{idx}.rs"));
        let rlib_path = tmp_dir.join(format!("libspec_{idx}.rlib"));
        fs::write(&rs_path, &lib_rs.contents).expect("write rs");

        let out = kayo_dsl::lang::compare::native_rustc(&tmp_dir)
            .expect("runtime")
            .args([
                "--edition=2024",
                "--crate-type=lib",
                &format!("--crate-name=spec_{idx}"),
                "-o",
            ])
            .arg(&rlib_path)
            .arg(&rs_path)
            .run()
            .expect("invoke rustc");

        assert!(
            out.success(),
            "rustc failed on generated NativeLayer code for {rel}:\n{}\n--- SOURCE ---\n{}",
            out.stderr_lossy(),
            lib_rs.contents
        );
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn a4_lean_lenses_roundtrip_and_step_sound() {
    let root = repo_root();

    // 08: exact unit mapping emits constructive zero-sorry `by cases x <;> rfl` roundtrip theorem!
    let src08 = fs::read_to_string(root.join("semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo"))
        .expect("read 08");
    let c08 = compile_spec(&src08).expect("compile 08");
    let lean08 = &c08.lean.files.iter().find(|f| f.path == "Spec.lean").expect("lean").contents;
    assert!(lean08.contains("theorem opcode_roundtrip"));
    assert!(lean08.contains("cases x <;> rfl"));

    // 33: tape group lens `HasSm83Regs` + machine `Sm83Step` + real per-rule defs + `Sm83_step_sound`!
    let src33 = fs::read_to_string(root.join("semantics/kayo-lang/corpus/33-flagship-mini-sm83.kayo"))
        .expect("read 33");
    let c33 = compile_spec(&src33).expect("compile 33");
    let lean33 = &c33.lean.files.iter().find(|f| f.path == "Spec.lean").expect("lean").contents;
    assert!(lean33.contains("class HasSm83Regs"));
    assert!(lean33.contains("instance : HasSm83Regs Sm83Tapes"));
    assert!(lean33.contains("def Sm83_rule_"));
    assert!(lean33.contains("theorem Sm83_step_sound"));
    assert!(lean33.contains("def __kayo_test_main"));
    assert!(!lean33.contains(": Prop := True"));
}

#[test]
fn a5_tooling_generates_textmate_treesitter_and_unparse_for_kayo_itself() {
    use kayo_dsl::lang::backend::Backend as _;
    use kayo_dsl::lang::backend::tooling::ToolingBackend;
    use kayo_dsl::lang::core_eval::eval_program;
    use kayo_dsl::lang::elaborate_project_or_path;

    let root = repo_root();
    let core = elaborate_project_or_path(&root.join("semantics/kayo-lang/spec/kayo.toml"))
        .expect("elaborate self-hosted spec/kayo.toml");
    let tooling = ToolingBackend.emit(&core).expect("emit ToolingLayer for KayoLang");

    let tm = tooling
        .files
        .iter()
        .find(|f| f.path == "kayolang.tmLanguage.json")
        .expect("TextMate grammar");
    let tm_val: serde_json::Value =
        serde_json::from_str(&tm.contents).expect("valid TextMate JSON");
    assert_eq!(tm_val["scopeName"], "source.kayolang");
    assert!(tm.contents.contains("constant.numeric.hex.kayolang"));

    let ts = tooling
        .files
        .iter()
        .find(|f| f.path == "kayolang/grammar.js")
        .expect("Tree-sitter grammar.js");
    assert!(ts.contents.contains("prec.left("));
    assert!(ts.contents.contains("prec.right("));
    assert!(ts.contents.contains("extras:"));
    assert!(ts.contents.contains("kprogram: $ =>"));
    assert!(ts.contents.contains("kexpr: $ =>"));

    let hl = tooling
        .files
        .iter()
        .find(|f| f.path == "kayolang/queries/highlights.scm")
        .expect("Tree-sitter highlights.scm");
    assert!(hl.contents.contains("@keyword"));
    assert!(hl.contents.contains("@hex"));
    assert!(hl.contents.contains("@comment"));

    let unp = tooling
        .files
        .iter()
        .find(|f| f.path == "kayolang.unparse.txt")
        .expect("unparse table");
    assert!(unp.contents.contains("KExpr::Mul"));

    let outcome = eval_program(&core);
    let EvalOutcome::Finished(val) = &outcome else {
        panic!("expected Finished(_) from self-hosted spec/kayo.toml, got {outcome:?}");
    };
    assert_eq!(
        canonicalize_val(val),
        "tuple(ok(str(\"int(42)\")), tuple(err(str(\"non-exhaustive-match\")), ok(str(\"some(int(3))\"))))"
    );
}

#[test]
fn a3_native_generated_rust_executes_with_runtime_parity() {
    let root = repo_root();
    let tmp_dir = std::env::temp_dir().join(format!("kayo-native-exec-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create tmp dir");

    let specs = [
        ("arith", "semantics/kayo-lang/corpus/01-wrapping-arith.kayo"),
        ("codec", "semantics/kayo-lang/corpus/08-mapping-exact-roundtrip.kayo"),
        ("sm83", "semantics/kayo-lang/corpus/38-machine-states-typestate.kayo"),
    ];
    let mut extern_args: Vec<String> = Vec::new();
    for (crate_name, rel) in specs {
        let src = fs::read_to_string(root.join(rel)).expect("read spec");
        let compiled = compile_spec(&src).expect("compile spec");
        let lib_rs = compiled
            .native
            .files
            .iter()
            .find(|f| f.path == "src/lib.rs")
            .expect("src/lib.rs");
        let rs_path = tmp_dir.join(format!("{crate_name}.rs"));
        let rlib_path = tmp_dir.join(format!("lib{crate_name}.rlib"));
        fs::write(&rs_path, &lib_rs.contents).expect("write generated rs");
        let out = kayo_dsl::lang::compare::native_rustc(&tmp_dir)
            .expect("runtime")
            .args([
                "--edition=2024",
                "--crate-type=lib",
                &format!("--crate-name={crate_name}"),
                "-o",
            ])
            .arg(&rlib_path)
            .arg(&rs_path)
            .run()
            .expect("rustc lib");
        assert!(
            out.success(),
            "rustc failed for {crate_name}: {}",
            out.stderr_lossy()
        );
        extern_args.push("--extern".to_owned());
        extern_args.push(format!("{crate_name}={}", rlib_path.display()));
    }

    let driver_rs = tmp_dir.join("driver.rs");
    let driver_bin = tmp_dir.join("driver");
    fs::write(
        &driver_rs,
        r"
fn main() {
    // 01-wrapping-arith runtime parity with core_eval
    assert_eq!(arith::checked_in_bounds(10, 5), 13);
    assert_eq!(arith::wrap_add_u8(arith::WRAP_BASE, 10), 4);
    assert_eq!(arith::wrap_sub_u8(3, 5), 254);
    assert_eq!(arith::wrap_mul_u8(20, 20), 144);

    // 08-mapping-exact-roundtrip runtime parity
    assert_eq!(codec::opcode_decode(1), Some(codec::Op::Add));
    assert_eq!(codec::opcode_decode(99), None);
    assert_eq!(codec::opcode_encode(codec::Op::Mul), 2);
    assert_eq!(codec::opcode_decode(codec::opcode_encode(codec::Op::Add)), Some(codec::Op::Add));

    // 38-machine-states-typestate session-typed coroutine API
    let running = sm83::Sm83CoroutineRunning::init(sm83::Sm83CoroutineTapes {
        ops: Vec::new().into(),
        a: 0.into(),
        b: 0.into(),
    });
    match running.resume() {
        sm83::Sm83CoroutineYield::Running(r) => assert_eq!(*r.tapes.a, 0),
        _ => panic!(),
    }
    let waiting = sm83::Sm83CoroutineWaitingJoypad {
        tapes: sm83::Sm83CoroutineTapes { ops: Vec::new().into(), a: 7.into(), b: 2.into() },
        dst_reg: sm83::Reg::A,
    };
    let resumed: sm83::Sm83CoroutineRunning = waiting.recv_joypad(40);
    assert_eq!(*resumed.tapes.a, 40);
    assert_eq!(*resumed.tapes.b, 2);
}
",
    )
    .expect("write driver.rs");

    let build = kayo_dsl::lang::compare::native_rustc(&tmp_dir)
        .expect("runtime")
        .args(["--edition=2024", "-o"])
        .arg(&driver_bin)
        .args(&extern_args)
        .arg(&driver_rs)
        .run()
        .expect("rustc driver");
    assert!(
        build.success(),
        "rustc driver failed:\n{}",
        build.stderr_lossy()
    );

    let run = kayo_process::ProcessSpec::new(&driver_bin)
        .run()
        .expect("run driver");
    assert!(
        run.success(),
        "generated NativeLayer driver failed:\n{}",
        run.stderr_lossy()
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn typed_let_and_result_branch_inference_agree_across_all_four_backends() {
    use kayo_dsl::lang::compare::{CompareLeg, compare_cases};

    let src = r#"
enum ErrCode { Bad(Int) }

fn classify_if(flag: Bool) -> Result<Int, ErrCode> {
    let res = if flag {
        Result::Err(ErrCode::Bad(7))
    } else {
        Result::Ok(42)
    };
    res
}

fn classify_match(n: Int) -> Result<Int, ErrCode> {
    let res = match n {
        0 => Result::Err(ErrCode::Bad(0)),
        _ => Result::Ok(n + 1),
    };
    res
}

test typed_let_and_result_unification {
    let big: U64 = 9000000000;
    let neg: I64 = -42;
    let empty_m: Map<Str, Int> = Map::empty();
    let m2 = Map::insert(empty_m, "k", 1);
    (
        big + 1,
        (
            neg - 1,
            (
                m2,
                (
                    (classify_if(true), classify_if(false)),
                    (classify_match(0), classify_match(9)),
                ),
            ),
        ),
    )
}
"#;
    let cases = vec![(
        "typed-let-and-result".to_owned(),
        PathBuf::from("typed-let-and-result.kayo"),
        src.to_owned(),
    )];
    let legs = [
        CompareLeg::CoreEval,
        CompareLeg::Native,
        CompareLeg::Symbolic,
        CompareLeg::Lean,
    ];
    let report = compare_cases(&cases, &legs);
    assert!(
        report.is_consistent(),
        "typed-let / Result unification disagreed:\n{}",
        report.render_text()
    );
    for leg in ["core-eval", "native", "symbolic", "lean"] {
        let s = &report.summaries[leg];
        if leg == "lean" && !kayo_dsl::lang::compare::lean_toolchain_available() {
            assert_eq!(s.not_run, 1);
            assert_eq!(s.incomplete, 0);
        } else {
            assert_eq!(s.runtime_agree, 1, "leg {leg} did not agree");
        }
        assert_eq!(s.disagree, 0);
        assert_eq!(s.error, 0);
    }
}

#![forbid(unsafe_code)]
//! Non-ignored KORE parser parity, mutation patch-vs-fresh-compile parity, and Reference-K
//! `kompile` smoke tests.

use std::fs;
use std::path::{Path, PathBuf};

use kayo_bundle::NullTelemetrySink;
use kayo_check::{
    MutationCatalog, parse_kore_via_earley_to_kast, verify_mutation_patch_parity,
};
use kayo_k_frontend::{CompileOptions, CompiledWorkspace, Grammar, Lexer};
use kayo_kore::{KastBridgeError, parse_definition_to_kast, parse_pattern_to_kast};

fn kore_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore")
}

/// Every KORE definition and pattern accepted by the fast-path parser across `controls/`,
/// `malformed/`, and `texts/` must produce the exact same KAST as the Earley fallback parser.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "samples controls, malformed, and texts to verify fast-path vs Earley KAST parity"
)]
fn fast_path_and_earley_fallback_kore_parser_parity() {
    let root = kore_dir();
    let kore_entry = root.join("kore.k");
    assert!(
        kore_entry.is_file(),
        "missing KORE spec at {}",
        kore_entry.display()
    );

    let opts = CompileOptions {
        main_file: kore_entry,
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
        include_dirs: vec![root.clone()],
        emit_standard_kore: false,
    };
    let workspace =
        CompiledWorkspace::compile_from_disk(&opts, &NullTelemetrySink).expect("compile kore.k");
    let grammar = Grammar::from_outer_modules(workspace.outer_modules(), "KORE-NATIVE-SYNTAX")
        .expect("build KORE-NATIVE-SYNTAX grammar");
    let lexer = Lexer::from_grammar(&grammar).expect("build KORE-NATIVE-SYNTAX lexer");

    // Collect deterministic representative sample covering controls/, malformed/, and texts/.
    let mut files: Vec<(PathBuf, bool)> = Vec::new();
    for (subdir, limit) in [("malformed", usize::MAX), ("texts", 80), ("controls", 80)] {
        let dir = root.join(subdir);
        let mut entries: Vec<PathBuf> = fs::read_dir(&dir)
            .expect("read subdir")
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        entries.sort();
        for case_dir in entries.into_iter().take(limit) {
            let mut inner: Vec<PathBuf> = fs::read_dir(&case_dir)
                .expect("read case dir")
                .filter_map(Result::ok)
                .map(|e| e.path())
                .collect();
            inner.sort();
            for path in inner {
                let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                    continue;
                };
                if name == "start.kore" {
                    files.push((path, false));
                } else if path
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("kore"))
                    || name == "kore.txt"
                {
                    files.push((path, true));
                }
            }
        }
    }
    assert!(
        files.len() >= 100,
        "expected >= 100 KORE files across controls/malformed/texts, got {}",
        files.len()
    );

    let mut checked_agree = 0usize;
    let mut fallback_only = 0usize;
    let mut both_rejected = 0usize;
    let mut divergences = Vec::new();

    for (path, is_definition) in &files {
        let Ok(source) = fs::read_to_string(path) else {
            continue;
        };
        let fast = if *is_definition {
            parse_definition_to_kast(&source)
        } else {
            parse_pattern_to_kast(&source)
        };
        let earley = parse_kore_via_earley_to_kast(&source, *is_definition, &grammar, &lexer);

        match (fast, earley) {
            (Ok(fast_kast), Ok(earley_kast)) => {
                if fast_kast == earley_kast {
                    checked_agree += 1;
                } else {
                    divergences.push(format!(
                        "{}: KAST mismatch between fast-path and Earley",
                        path.display()
                    ));
                }
            }
            (Err(KastBridgeError::RequiresFallbackParser(_)), Ok(_)) => {
                fallback_only += 1;
            }
            (Err(_), Err(_)) => {
                both_rejected += 1;
            }
            (Ok(_), Err(err)) => {
                divergences.push(format!(
                    "{}: fast-path accepted but Earley rejected ({err})",
                    path.display()
                ));
            }
            (Err(fast_err), Ok(_)) => {
                divergences.push(format!(
                    "{}: fast-path rejected ({fast_err}) without RequiresFallbackParser, but Earley accepted",
                    path.display()
                ));
            }
        }
    }

    assert!(
        divergences.is_empty(),
        "fast-path vs Earley KORE parser parity failures ({}):\n{}",
        divergences.len(),
        divergences.join("\n")
    );
    assert!(
        checked_agree >= 100,
        "expected >= 100 fast-path == Earley agreements, got {checked_agree} (fallback_only={fallback_only}, both_rejected={both_rejected})"
    );
}

/// Applying a rule-patch mutation incrementally via `patch_rules_to_workspace` must produce the
/// exact same KORE `Definition` and `definition_digest()` as a fresh `compile_from_sources`
/// build from the patched `.k` files.
#[test]
fn mutation_patch_matches_fresh_compile_digest_parity() {
    let root = kore_dir();
    let mutations_path = root.join("MUTATIONS.toml");
    let catalog = MutationCatalog::load(&mutations_path).expect("load MUTATIONS.toml");

    let opts = CompileOptions {
        main_file: root.join("kore.k"),
        main_module: "KORE-NATIVE".to_owned(),
        syntax_module: Some("KORE-NATIVE-SYNTAX".to_owned()),
        include_dirs: vec![root],
        emit_standard_kore: false,
    };
    let base_ws =
        CompiledWorkspace::compile_from_disk(&opts, &NullTelemetrySink).expect("compile kore.k");
    assert!(
        !catalog.mutation.is_empty(),
        "expected mutations in MUTATIONS.toml"
    );

    let default_entry = Path::new("kore.k");
    let mut incremental_verified = 0usize;
    for spec in catalog.mutation.iter().take(20) {
        let was_incremental = verify_mutation_patch_parity(&opts, default_entry, spec, &base_ws)
            .unwrap_or_else(|e| panic!("patch-vs-fresh parity failed for `{}`: {e}", spec.id));
        if was_incremental {
            incremental_verified += 1;
        }
        if incremental_verified >= 5 {
            break;
        }
    }
    assert!(
        incremental_verified >= 5,
        "expected >= 5 incremental rule patches verified against fresh compile, got {incremental_verified}"
    );
}

/// Regression for AST-span rule patch extraction: a rule whose `requires` side condition begins
/// with a string literal (`requires "ok" ==String X`) must NOT be truncated as a top-level
/// `requires "..."` file import, and its incremental patch must match fresh compile bit-for-bit.
#[test]
fn ast_span_patch_preserves_string_literal_requires_side_condition() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let k_path = tmp.path().join("req_str.k");
    let src = r#"
module REQ-STR
  syntax Bool ::= "true" [token] | "false" [token]
  syntax Bool [hook(BOOL.Bool)]
  syntax String ::= r"\"[^\"]*\"" [token]
  syntax String [hook(STRING.String)]
  syntax Bool ::= String "==String" String [function, hook(STRING.eq)]
  syntax String ::= check(String) [function, klabel(check)]

  rule [check-ok]: check(X:String) => "yes"
    requires "ok" ==String X
  rule [check-other]: check(_:String) => "no" [owise]
endmodule
"#;
    fs::write(&k_path, src).expect("write req_str.k");
    let opts = CompileOptions {
        main_file: k_path.clone(),
        main_module: "REQ-STR".to_owned(),
        syntax_module: None,
        include_dirs: vec![tmp.path().to_path_buf()],
        emit_standard_kore: false,
    };
    let base_ws =
        CompiledWorkspace::compile_from_disk(&opts, &NullTelemetrySink).expect("compile base");
    let catalog = MutationCatalog::from_toml_str(
        r#"
[[mutation]]
id = "mut-req-str"
misunderstanding = "changes string-literal requires operand"
  [[mutation.edit]]
  file = "req_str.k"
  rule = "check-ok"
  find = "\"ok\""
  replace = "\"nope\""
"#,
    )
    .expect("parse mutation catalog");
    let spec = catalog.get("mut-req-str").expect("mutation exists");
    let used_incremental = verify_mutation_patch_parity(&opts, Path::new("req_str.k"), spec, &base_ws)
        .expect("AST-span patch parity must pass");
    assert!(
        used_incremental,
        "AST-span rule extractor must patch rule with `requires \"...\"` incrementally"
    );
}

/// Reference-K 7.1.337 `kompile` smoke test: when `kompile` is installed on `PATH`, verify that
/// `semantics/kore/kore.k` compiles cleanly under Reference-K without parse/ambiguity errors.
#[test]
fn reference_k_kompile_smoke_when_installed() {
    let probe = kayo_process::ProcessSpec::new("kompile")
        .arg("--version")
        .timeout(std::time::Duration::from_secs(15))
        .run();
    let Ok(out) = probe else {
        // Reference-K `kompile` is not installed on this host; skip smoke check cleanly.
        return;
    };
    if !out.success() {
        return;
    }
    let root = kore_dir();
    let tmp = tempfile::tempdir().expect("tempdir for kompile");
    let res = kayo_process::ProcessSpec::new("kompile")
        .arg(root.join("kore.k"))
        .arg("--main-module")
        .arg("KORE-NATIVE")
        .arg("--syntax-module")
        .arg("KORE-NATIVE-SYNTAX")
        .arg("-I")
        .arg(&root)
        .arg("--backend")
        .arg("llvm")
        .arg("-o")
        .arg(tmp.path().join("kore-kompiled"))
        .timeout(std::time::Duration::from_secs(300))
        .run()
        .expect("run kompile");
    assert!(
        res.success(),
        "Reference-K kompile failed on semantics/kore/kore.k:\nstdout:\n{}\nstderr:\n{}",
        res.stdout_lossy(),
        res.stderr_lossy()
    );
}
